/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Woodall's Hopping Lemma (1973) and Toughness / Independence Corollaries

This file formalizes **Woodall's Hopping Lemma** (D. R. Woodall, *J. Combin. Theory Ser. B* 15,
1973) via a completely self-contained Pósa-rotation induction (`hopping_path_closure`), together
with its strongest independent-set and `1`-toughness corollaries:

1. **`woodall_hopping_lemma`**: Let `C` be a longest simple cycle of a finite graph `G` chosen to
   minimize `c(G - V(C))`, and let `v ∉ V(C)` be an isolated vertex of `G - V(C)` (i.e. all
   neighbors of `v` lie on `C`). Define inductively `Y₀ = ∅`, `X_{k+1} = N_G(Y_k ∪ {v})`, and
   `Y_{k+1} = {u ∈ V(C) : u⁻, u⁺ ∈ X_{k+1}}`, with stabilization sets `Y = Y_{|C|}` and
   `X = X_{|C|+1}`. Then:
   - `X ⊆ V(C)` and `N_G(Y ∪ {v}) = X`,
   - `X` contains no two consecutive vertices of `C` (hence `Disjoint X Y`),
   - `Y ∪ {v}` is an independent set,
   - `X⁺ ∪ {v}` and `X⁻ ∪ {v}` are both independent sets of size `|X| + 1`.
2. **`woodall_hopping_one_tough`**: Under the same hypotheses (with `X.Nonempty`), if `G` is
   `1`-tough (`c(G - S) ≤ |S|` for every nonempty `S`), then `|Y| + 2 ≤ |X|` (in particular,
   `V(C) ≠ X ∪ Y`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### List-Based Simple Cycles, Cyclic Neighbors, and Path Intactness -/

/-- A simple cycle in `G` represented as a `Nodup` list of length `≥ 3` forming an adjacency chain
whose last vertex is adjacent to its head. -/
def IsSimpleCycle {α : Type*} (G : SimpleGraph α) (C : List α) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
    ∀ h : C ≠ [], G.Adj (C.getLast h) (C.head h)

/-- Cyclic successor of `u` along a list `C`. -/
noncomputable def cycSucc {α : Type*} [DecidableEq α] (C : List α) (u : α) : α :=
  if h : 0 < C.length then C[(C.idxOf u + 1) % C.length]'(Nat.mod_lt _ h) else u

/-- Cyclic predecessor of `u` along a list `C`. -/
noncomputable def cycPred {α : Type*} [DecidableEq α] (C : List α) (u : α) : α :=
  if h : 0 < C.length then C[(C.idxOf u + C.length - 1) % C.length]'(Nat.mod_lt _ h) else u

private lemma isChain_append_of_adj' {α : Type*} {G : SimpleGraph α}
    {L₁ L₂ : List α} (h₁ : L₁.IsChain G.Adj) (h₂ : L₂.IsChain G.Adj)
    (hlink : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []), G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  induction L₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact List.isChain_singleton a
      | cons b s =>
        exact List.isChain_cons_cons.mpr ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h₂⟩
    | cons b t' =>
      rw [List.cons_append]
      have ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h₁
      refine List.isChain_cons_cons.mpr ⟨hab, ih hbt ?_⟩
      intro _ hne₂
      simpa using hlink (List.cons_ne_nil _ _) hne₂

private lemma isChain_of_append_left' {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₁.IsChain R := by
  induction L₁ with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      rw [List.cons_append, List.cons_append] at h
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

private lemma isChain_of_append_right' {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₂.IsChain R := by
  induction L₁ with
  | nil => simpa using h
  | cons a t ih =>
    rw [List.cons_append] at h
    cases h' : t ++ L₂ with
    | nil =>
      have : L₂ = [] := (List.append_eq_nil_iff.mp h').2
      subst this; exact List.isChain_nil
    | cons b s =>
      rw [h'] at h
      have hrest := (List.isChain_cons_cons.mp h).2
      rw [← h'] at hrest
      exact ih hrest

private lemma isChain_reverse' {α : Type*} {G : SimpleGraph α}
    {L : List α} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => simp
    | cons b t' =>
      have ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h
      refine isChain_append_of_adj' (ih hbt) (List.isChain_singleton a) ?_
      intro hne₁ _
      have hlast : (b :: t').reverse.getLast hne₁ = b := by simp [List.reverse_cons]
      rw [hlast]; exact hab.symm

lemma cycSucc_mem {α : Type*} [DecidableEq α] {C : List α} (hC : 0 < C.length) (u : α) :
    cycSucc C u ∈ C := by
  simp only [cycSucc, hC, ↓reduceDIte]
  exact List.getElem_mem _

lemma cycPred_mem {α : Type*} [DecidableEq α] {C : List α} (hC : 0 < C.length) (u : α) :
    cycPred C u ∈ C := by
  simp only [cycPred, hC, ↓reduceDIte]
  exact List.getElem_mem _

lemma cycSucc_idx {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup) (hC : 0 < C.length)
    {i : ℕ} (hi : i < C.length) :
    cycSucc C C[i] = C[(i + 1) % C.length]'(Nat.mod_lt _ hC) := by
  simp only [cycSucc, hC, ↓reduceDIte, List.Nodup.idxOf_getElem hnd i hi]

lemma cycPred_idx {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup) (hC : 0 < C.length)
    {i : ℕ} (hi : i < C.length) :
    cycPred C C[i] = C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ hC) := by
  simp only [cycPred, hC, ↓reduceDIte, List.Nodup.idxOf_getElem hnd i hi]

lemma cycPred_cycSucc {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup) (hC : 0 < C.length)
    {u : α} (hu : u ∈ C) : cycPred C (cycSucc C u) = u := by
  have hi : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
  have hu_eq : C[C.idxOf u]'hi = u := List.getElem_idxOf hi
  conv_lhs => rw [← hu_eq]
  rw [cycSucc_idx hnd hC hi, cycPred_idx hnd hC (Nat.mod_lt _ hC)]
  have hmod : ((C.idxOf u + 1) % C.length + C.length - 1) % C.length = C.idxOf u := by
    by_cases h1 : C.idxOf u + 1 < C.length
    · rw [Nat.mod_eq_of_lt h1, show C.idxOf u + 1 + C.length - 1 = C.idxOf u + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : C.idxOf u + 1 = C.length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [hmod, hu_eq]

lemma cycSucc_cycPred {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup) (hC : 0 < C.length)
    {u : α} (hu : u ∈ C) : cycSucc C (cycPred C u) = u := by
  have hi : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
  have hu_eq : C[C.idxOf u]'hi = u := List.getElem_idxOf hi
  conv_lhs => rw [← hu_eq]
  rw [cycPred_idx hnd hC hi, cycSucc_idx hnd hC (Nat.mod_lt _ hC)]
  have hmod : ((C.idxOf u + C.length - 1) % C.length + 1) % C.length = C.idxOf u := by
    rw [Nat.mod_add_mod, show C.idxOf u + C.length - 1 + 1 = C.idxOf u + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simp only [hmod, hu_eq]

lemma cycSucc_ne_self {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup)
    (hC2 : 2 ≤ C.length) {u : α} (hu : u ∈ C) : cycSucc C u ≠ u := by
  have hi : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
  have hu_eq : C[C.idxOf u]'hi = u := List.getElem_idxOf hi
  intro heq
  rw [← hu_eq, cycSucc_idx hnd (by omega) hi] at heq
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  by_cases h1 : C.idxOf u + 1 < C.length
  · rw [Nat.mod_eq_of_lt h1] at hidx; omega
  · rw [show C.idxOf u + 1 = C.length by omega, Nat.mod_self] at hidx; omega

lemma cycPred_ne_self {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup)
    (hC2 : 2 ≤ C.length) {u : α} (hu : u ∈ C) : cycPred C u ≠ u := by
  intro heq
  have h := congrArg (cycSucc C) heq
  rw [cycSucc_cycPred hnd (by omega) hu] at h
  exact cycSucc_ne_self hnd hC2 hu h.symm

lemma cycPred_ne_cycSucc {α : Type*} [DecidableEq α] {C : List α} (hnd : C.Nodup)
    (hC3 : 3 ≤ C.length) {u : α} (hu : u ∈ C) : cycPred C u ≠ cycSucc C u := by
  have hi : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
  have hu_eq : C[C.idxOf u]'hi = u := List.getElem_idxOf hi
  intro heq
  rw [← hu_eq, cycPred_idx hnd (by omega) hi, cycSucc_idx hnd (by omega) hi] at heq
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  by_cases h0 : C.idxOf u = 0
  · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hidx
    omega
  · by_cases h1 : C.idxOf u + 1 < C.length
    · rw [show C.idxOf u + C.length - 1 = (C.idxOf u - 1) + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1] at hidx
      omega
    · rw [show C.idxOf u + C.length - 1 = (C.idxOf u - 1) + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        show C.idxOf u + 1 = C.length by omega, Nat.mod_self] at hidx
      omega

lemma cycSucc_adj {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {u : α} (hu : u ∈ C) : G.Adj u (cycSucc C u) := by
  obtain ⟨hC3, hnd, hch, hcl⟩ := hC
  have hi : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
  have hu_eq : C[C.idxOf u]'hi = u := List.getElem_idxOf hi
  have hs_eq : cycSucc C u = C[(C.idxOf u + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [cycSucc, show 0 < C.length by omega, ↓reduceDIte]
  rw [hs_eq]
  have hgoal : G.Adj (C[C.idxOf u]'hi) (C[(C.idxOf u + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    by_cases h1 : C.idxOf u + 1 < C.length
    · simp only [Nat.mod_eq_of_lt h1]
      exact List.isChain_iff_getElem.mp hch (C.idxOf u) h1
    · have heq : C.idxOf u = C.length - 1 := by omega
      have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hmod : (C.idxOf u + 1) % C.length = 0 := by
        rw [show C.idxOf u + 1 = C.length by omega, Nat.mod_self]
      simp only [hmod]
      have hlast : C[C.idxOf u]'hi = C.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      have hhead : C[0]'(by omega) = C.head hne := (List.head_eq_getElem_zero hne).symm
      rw [hlast, hhead]
      exact hcl hne
  rwa [hu_eq] at hgoal

lemma cycPred_adj {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {u : α} (hu : u ∈ C) : G.Adj (cycPred C u) u := by
  have hC3 := hC.1
  have h := cycSucc_adj hC (cycPred_mem (by omega : 0 < C.length) u)
  rwa [cycSucc_cycPred hC.2.1 (by omega) hu] at h

/-- If `C = L ++ u :: R` is a `Nodup` list of length `≥ 2`, characterize `cycPred C u` and `cycSucc C u`
directly from `L` and `R`. -/
private lemma cycPred_cycSucc_of_split {α : Type*} [DecidableEq α] {C L R : List α} {u : α}
    (hnd : C.Nodup) (hC2 : 2 ≤ C.length) (hsplit : C = L ++ u :: R) :
    (∀ hL : L ≠ [], L.getLast hL = cycPred C u) ∧
    (∀ hR : R ≠ [], R.head hR = cycSucc C u) ∧
    (L = [] → ∀ hR : R ≠ [], R.getLast hR = cycPred C u) ∧
    (R = [] → ∀ hL : L ≠ [], L.head hL = cycSucc C u) := by
  have hlen : C.length = L.length + 1 + R.length := by rw [hsplit]; simp; omega
  have hidx : C.idxOf u = L.length := by
    have huL : u ∉ L := by
      rw [hsplit, List.nodup_append] at hnd
      exact fun h => hnd.2.2 u h u (List.mem_cons_self) rfl
    rw [hsplit, List.idxOf_append_of_notMem huL, List.idxOf_cons_self, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hL
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
    simp only [cycPred, show 0 < C.length by omega, ↓reduceDIte, hidx]
    have hmod : (L.length + C.length - 1) % C.length = L.length - 1 := by
      rw [show L.length + C.length - 1 = (L.length - 1) + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    rw [List.getLast_eq_getElem]
    have : C[L.length - 1]'(by omega) = (L ++ u :: R)[L.length - 1]'(by rw [← hsplit]; omega) := by
      congr 1
    rw [this, List.getElem_append_left (by omega)]
  · intro hR
    have hRpos : 0 < R.length := List.length_pos_of_ne_nil hR
    simp only [cycSucc, show 0 < C.length by omega, ↓reduceDIte, hidx]
    have hmod : (L.length + 1) % C.length = L.length + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    rw [List.head_eq_getElem_zero]
    have : C[L.length + 1]'(by omega) = (L ++ u :: R)[L.length + 1]'(by rw [← hsplit]; omega) := by
      congr 1
    rw [this, List.getElem_append_right (by omega)]
    simp
  · intro hL0 hR
    subst hL0
    have hRpos : 0 < R.length := List.length_pos_of_ne_nil hR
    simp only [List.length_nil] at hidx hlen
    simp only [cycPred, show 0 < C.length by omega, ↓reduceDIte, hidx, Nat.zero_add]
    have hmod : (C.length - 1) % C.length = C.length - 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    rw [List.getLast_eq_getElem]
    have hCeq : C = u :: R := by simpa using hsplit
    have hget : C[C.length - 1]'(by omega) = R[R.length - 1]'(by omega) := by
      subst hCeq
      have hlen1 : (u :: R).length - 1 = (R.length - 1) + 1 := by simp; omega
      simp only [hlen1, List.getElem_cons_succ]
    rw [hget]
  · intro hR0 hL
    subst hR0
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
    simp only [List.length_nil] at hlen
    simp only [cycSucc, show 0 < C.length by omega, ↓reduceDIte, hidx]
    have hmod : (L.length + 1) % C.length = 0 := by
      rw [show L.length + 1 = C.length by omega, Nat.mod_self]
    simp only [hmod]
    rw [List.head_eq_getElem_zero]
    have : C[0]'(by omega) = (L ++ [u])[0]'(by rw [← hsplit]; omega) := by congr 1
    rw [this, List.getElem_append_left (by omega)]

/-- Rotating a cycle `C = L ++ a :: R` to `C' = a :: (R ++ L)` yields a simple cycle with the same
length, vertex set, and cyclic successor/predecessor functions. -/
private lemma rotate_cycle_at {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {a : α} (ha : a ∈ C) :
    ∃ R : List α, IsSimpleCycle G (a :: R) ∧
      (a :: R).length = C.length ∧
      (∀ x, x ∈ a :: R ↔ x ∈ C) ∧
      (∀ u ∈ C, cycSucc (a :: R) u = cycSucc C u ∧ cycPred (a :: R) u = cycPred C u) := by
  obtain ⟨hC3, hnd, hch, hcl⟩ := hC
  obtain ⟨L, R₀, hsplit⟩ := List.append_of_mem ha
  refine ⟨R₀ ++ L, ?_, ?_, ?_, ?_⟩
  · have hlen' : (a :: (R₀ ++ L)).length = C.length := by rw [hsplit]; simp; omega
    have hnd' : (a :: (R₀ ++ L)).Nodup := by
      rw [hsplit, List.nodup_append] at hnd
      obtain ⟨hLnd, haRnd, hdisj⟩ := hnd
      rw [List.nodup_cons] at haRnd ⊢
      refine ⟨?_, List.nodup_append.mpr ⟨haRnd.2, hLnd, fun x hx y hy hxy =>
        hdisj y hy x (List.mem_cons_of_mem a hx) hxy.symm⟩⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact haRnd.1 h1
      · exact hdisj a h2 a List.mem_cons_self rfl
    have hch' : (a :: (R₀ ++ L)).IsChain G.Adj := by
      have haR_ch : (a :: R₀).IsChain G.Adj := isChain_of_append_right' (hsplit ▸ hch)
      have hL_ch : L.IsChain G.Adj := isChain_of_append_left' (hsplit ▸ hch)
      have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [show a :: (R₀ ++ L) = (a :: R₀) ++ L from rfl]
      refine isChain_append_of_adj' haR_ch hL_ch ?_
      intro _ hLne
      have hlast : (a :: R₀).getLast (List.cons_ne_nil a R₀) = C.getLast hCne := by
        simp only [hsplit, List.getLast_append_of_ne_nil _ (List.cons_ne_nil a R₀)]
      have hhead : L.head hLne = C.head hCne := by
        simp only [hsplit, List.head_append_of_ne_nil hLne]
      rw [hlast, hhead]
      exact hcl hCne
    have hcl' : ∀ h : a :: (R₀ ++ L) ≠ [], G.Adj ((a :: (R₀ ++ L)).getLast h) ((a :: (R₀ ++ L)).head h) := by
      intro _
      simp only [List.head_cons]
      by_cases hL : L = []
      · subst hL
        simp only [List.append_nil]
        have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h1 : (a :: R₀).getLast (List.cons_ne_nil a R₀) = C.getLast hCne := by simp [hsplit]
        have h2 : a = C.head hCne := by simp [hsplit]
        rw [h1, h2]; exact hcl hCne
      · have hlast : (a :: (R₀ ++ L)).getLast (List.cons_ne_nil _ _) = L.getLast hL := by
          change ((a :: R₀) ++ L).getLast (List.append_ne_nil_of_right_ne_nil _ hL) = L.getLast hL
          exact List.getLast_append_of_ne_nil _ hL
        rw [hlast]
        have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
        have hget : L.getLast hL = C[L.length - 1]'(by rw [hsplit]; simp; omega) := by
          rw [List.getLast_eq_getElem]
          have : C[L.length - 1]'(by rw [hsplit]; simp; omega) =
              (L ++ a :: R₀)[L.length - 1]'(by simp; omega) := by congr 1
          rw [this, List.getElem_append_left (by omega)]
        have ha_get : a = C[L.length]'(by rw [hsplit]; simp) := by
          have : C[L.length]'(by rw [hsplit]; simp) = (L ++ a :: R₀)[L.length]'(by simp) := by congr 1
          rw [this, List.getElem_append_right le_rfl]; simp
        have hstep := List.isChain_iff_getElem.mp hch (L.length - 1) (by rw [hsplit]; simp; omega)
        have hstep' : G.Adj (C[L.length - 1]'(by rw [hsplit]; simp; omega))
            (C[L.length]'(by rw [hsplit]; simp)) := by
          simpa [show L.length - 1 + 1 = L.length by omega] using hstep
        rwa [← hget, ← ha_get] at hstep'
    exact ⟨by omega, hnd', hch', hcl'⟩
  · rw [hsplit]; simp; omega
  · intro x; rw [hsplit]; simp [or_comm, or_left_comm]
  · -- Cyclic neighbors are preserved under rotation `C = L ++ a :: R₀ → C' = a :: (R₀ ++ L)`.
    intro u hu
    let C' := a :: (R₀ ++ L)
    have hlen' : C'.length = C.length := by rw [hsplit]; simp [C']; omega
    have hnd' : C'.Nodup := by
      rw [hsplit, List.nodup_append] at hnd
      obtain ⟨hLnd, haRnd, hdisj⟩ := hnd
      rw [List.nodup_cons] at haRnd ⊢
      refine ⟨?_, List.nodup_append.mpr ⟨haRnd.2, hLnd, fun x hx y hy hxy =>
        hdisj y hy x (List.mem_cons_of_mem a hx) hxy.symm⟩⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact haRnd.1 h1
      · exact hdisj a h2 a List.mem_cons_self rfl
    -- Show `C'[k] = C[(k + L.length) % C.length]` for every `k < C'.length`.
    have hrot_get : ∀ (k : ℕ) (hk : k < C'.length),
        C'[k]'hk = C[(k + L.length) % C.length]'(Nat.mod_lt _ (by omega)) := by
      intro k hk
      have hkC : k < C.length := hlen' ▸ hk
      have hlenL : C.length = L.length + (a :: R₀).length := by rw [hsplit, List.length_append]
      have hC'_eq : C' = (a :: R₀) ++ L := rfl
      by_cases hka : k < (a :: R₀).length
      · have h1 : C'[k]'hk = (a :: R₀)[k]'hka := by
          simp only [hC'_eq]; exact List.getElem_append_left hka
        have hmod : (k + L.length) % C.length = L.length + k := by
          rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
        have h2 : C[(k + L.length) % C.length]'(Nat.mod_lt _ (by omega)) =
            (L ++ a :: R₀)[L.length + k]'(by rw [← hsplit]; omega) := by
          simp only [hmod]; congr 1
        rw [h1, h2, List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      · have h1 : C'[k]'hk = L[k - (a :: R₀).length]'(by simp [C'] at hk; simp at hka ⊢; omega) := by
          simp only [hC'_eq]; exact List.getElem_append_right (Nat.le_of_not_lt hka)
        have hmod : (k + L.length) % C.length = k - (a :: R₀).length := by
          have : k + L.length = (k - (a :: R₀).length) + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : C[(k + L.length) % C.length]'(Nat.mod_lt _ (by omega)) =
            (L ++ a :: R₀)[k - (a :: R₀).length]'(by rw [← hsplit]; omega) := by
          simp only [hmod]; congr 1
        rw [h1, h2, List.getElem_append_left (by simp [C'] at hk; simp at hka ⊢; omega)]
    have hu' : u ∈ C' := by rw [hsplit] at hu; simp [C'] at hu ⊢; tauto
    set k := C'.idxOf u
    have hk : k < C'.length := List.idxOf_lt_length_of_mem hu'
    have hu_eq : C'[k]'hk = u := List.getElem_idxOf hk
    have hidx_u : C.idxOf u = (k + L.length) % C.length := by
      have h1 := hrot_get k hk
      rw [hu_eq] at h1
      rw [h1, List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ (by omega))]
    constructor
    · have hpos' : 0 < C'.length := by omega
      have hpos : 0 < C.length := by omega
      unfold cycSucc
      rw [dite_eq_left hpos', dite_eq_left hpos]
      change C'[(k + 1) % C'.length]'(Nat.mod_lt _ hpos') =
        C[(C.idxOf u + 1) % C.length]'(Nat.mod_lt _ hpos)
      rw [hrot_get _ (Nat.mod_lt _ hpos'), hidx_u]
      congr 1
      rw [hlen', Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    · have hpos' : 0 < C'.length := by omega
      have hpos : 0 < C.length := by omega
      unfold cycPred
      rw [dite_eq_left hpos', dite_eq_left hpos]
      change C'[(k + C'.length - 1) % C'.length]'(Nat.mod_lt _ hpos') =
        C[(C.idxOf u + C.length - 1) % C.length]'(Nat.mod_lt _ hpos)
      rw [hrot_get _ (Nat.mod_lt _ hpos'), hidx_u]
      congr 1
      rw [hlen']
      have h1 : ((k + C.length - 1) % C.length + L.length) % C.length =
          (k + L.length + C.length - 1) % C.length := by
        rw [Nat.mod_add_mod]
        congr 1; omega
      have h2 : ((k + L.length) % C.length + C.length - 1) % C.length =
          (k + L.length + C.length - 1) % C.length := by
        have hlt : (k + L.length) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hpos : 0 < C.length := by omega
        set r := (k + L.length) % C.length
        set q := (k + L.length) / C.length
        have hdiv : k + L.length = r + C.length * q := by
          have := Nat.div_add_mod (k + L.length) C.length
          dsimp only [r, q] at *
          omega
        rw [hdiv, show r + C.length * q + C.length - 1 = (r + C.length - 1) + C.length * q by omega,
          Nat.add_mul_mod_self_left]
      rw [h1, h2]

/-- A vertex `u` is **intact** on a path `P` (relative to a cycle `C`) if `u` is an interior vertex
of `P` whose two immediate neighbors along `P` are `{cycPred C u, cycSucc C u}`. -/
def IsIntact {α : Type*} [DecidableEq α] (C P : List α) (u : α) : Prop :=
  ∃ (L R : List α) (hL : L ≠ []) (hR : R ≠ []),
    P = L ++ u :: R ∧
    ((L.getLast hL = cycPred C u ∧ R.head hR = cycSucc C u) ∨
     (L.getLast hL = cycSucc C u ∧ R.head hR = cycPred C u))

private lemma isIntact_reverse {α : Type*} [DecidableEq α] {C P : List α} {u : α}
    (h : IsIntact C P u) : IsIntact C P.reverse u := by
  obtain ⟨L, R, hL, hR, rfl, hnb⟩ := h
  refine ⟨R.reverse, L.reverse, List.reverse_ne_nil_iff.mpr hR, List.reverse_ne_nil_iff.mpr hL,
    by simp [List.reverse_append], ?_⟩
  rw [List.getLast_reverse, List.head_reverse]
  rcases hnb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-- Reversing `L` in `P = L ++ u :: R` preserves intactness of every `w` intact on `P` except `u`
and `L.getLast hL`. -/
private lemma isIntact_of_rotLeft {α : Type*} [DecidableEq α] {C L R : List α} {u w : α}
    (hnd : (L ++ u :: R).Nodup) (hL : L ≠ [])
    (hw : IsIntact C (L ++ u :: R) w) (hwu : w ≠ u) (hwL : w ≠ L.getLast hL) :
    IsIntact C (L.reverse ++ u :: R) w := by
  obtain ⟨L₁, R₁, hL₁, hR₁, hsplit, hnb⟩ := hw
  have hnd' := hnd
  rw [List.nodup_append] at hnd'
  have hwmem : w ∈ L ++ u :: R := by rw [hsplit]; simp
  rcases List.mem_append.mp hwmem with hwLmem | hwuR
  · -- `w ∈ L`: split `L = A ++ w :: B`, necessarily `A = L₁` and `R₁ = B ++ u :: R`.
    obtain ⟨A, B, hLsplit⟩ := List.append_of_mem hwLmem
    have hmatch : A ++ w :: (B ++ u :: R) = L₁ ++ w :: R₁ := by
      simpa [hLsplit, List.append_assoc] using hsplit
    have hAL : A = L₁ ∧ B ++ u :: R = R₁ := by
      have hndw : (A ++ w :: (B ++ u :: R)).Nodup := by rw [hmatch, ← hsplit]; exact hnd
      have hwA : w ∉ A := by
        rw [List.nodup_append] at hndw
        exact fun h => hndw.2.2 w h w List.mem_cons_self rfl
      have hwL1 : w ∉ L₁ := by
        rw [hsplit, List.nodup_append] at hnd
        exact fun h => hnd.2.2 w h w List.mem_cons_self rfl
      have hlenA : A.length = L₁.length := by
        have h1 := congrArg (List.idxOf w) hmatch
        rw [List.idxOf_append_of_notMem hwA, List.idxOf_cons_self,
          List.idxOf_append_of_notMem hwL1, List.idxOf_cons_self] at h1
        omega
      have hpre := List.append_inj hmatch hlenA
      exact ⟨hpre.1, List.cons.inj hpre.2 |>.2⟩
    obtain ⟨rfl, rfl⟩ := hAL
    have hBne : B ≠ [] := by
      intro hB0; subst hB0
      have : L.getLast hL = w := by simp [hLsplit]
      exact hwL this.symm
    refine ⟨B.reverse, A.reverse ++ u :: R, List.reverse_ne_nil_iff.mpr hBne,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u R), ?_, ?_⟩
    · simp [hLsplit, List.reverse_append, List.append_assoc]
    · rw [List.getLast_reverse, List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL₁),
        List.head_reverse]
      have hR1head : (B ++ u :: R).head hR₁ = B.head hBne := List.head_append_of_ne_nil hBne
      rw [hR1head] at hnb
      rcases hnb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  · -- `w ∈ R` (since `w ≠ u`): split `R = B ++ w :: D`, necessarily `L₁ = L ++ u :: B` and `D = R₁`.
    have hwRmem : w ∈ R := (List.mem_cons.mp hwuR).resolve_left hwu
    obtain ⟨B, D, hRsplit⟩ := List.append_of_mem hwRmem
    have hmatch : (L ++ u :: B) ++ w :: D = L₁ ++ w :: R₁ := by
      simpa [hRsplit, List.append_assoc] using hsplit
    have hmatch' : L ++ u :: B = L₁ ∧ D = R₁ := by
      have hndw : ((L ++ u :: B) ++ w :: D).Nodup := by rw [hmatch, ← hsplit]; exact hnd
      have hw1 : w ∉ L ++ u :: B := by
        rw [List.nodup_append] at hndw
        exact fun h => hndw.2.2 w h w List.mem_cons_self rfl
      have hwL1 : w ∉ L₁ := by
        rw [hsplit, List.nodup_append] at hnd
        exact fun h => hnd.2.2 w h w List.mem_cons_self rfl
      have hlen1 : (L ++ u :: B).length = L₁.length := by
        have h1 := congrArg (List.idxOf w) hmatch
        rw [List.idxOf_append_of_notMem hw1, List.idxOf_cons_self,
          List.idxOf_append_of_notMem hwL1, List.idxOf_cons_self] at h1
        omega
      have hpre := List.append_inj hmatch hlen1
      exact ⟨hpre.1, List.cons.inj hpre.2 |>.2⟩
    obtain ⟨rfl, rfl⟩ := hmatch'
    refine ⟨L.reverse ++ u :: B, D,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u B), hR₁, ?_, ?_⟩
    · simp [hRsplit, List.append_assoc]
    · have hlast_eq : (L.reverse ++ u :: B).getLast
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u B)) =
          (L ++ u :: B).getLast hL₁ := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil u B),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil u B)]
      rw [hlast_eq]
      exact hnb

/-- Reversing BOTH `L` and `R` in `P = L ++ u :: R` preserves intactness of every `w` intact on `P`
except `u`, `L.getLast hL`, and `R.head hR`. -/
private lemma isIntact_of_rotBoth {α : Type*} [DecidableEq α] {C L R : List α} {u w : α}
    (hnd : (L ++ u :: R).Nodup) (hL : L ≠ []) (hR : R ≠ [])
    (hw : IsIntact C (L ++ u :: R) w) (hwu : w ≠ u)
    (hwL : w ≠ L.getLast hL) (hwR : w ≠ R.head hR) :
    IsIntact C (L.reverse ++ u :: R.reverse) w := by
  have h1 : IsIntact C (L.reverse ++ u :: R) w := isIntact_of_rotLeft hnd hL hw hwu hwL
  have hnd1 : (L.reverse ++ u :: R).Nodup := by
    rw [List.nodup_append] at hnd ⊢
    refine ⟨List.nodup_reverse.mpr hnd.1, hnd.2.1, fun x hx y hy =>
      hnd.2.2 x (List.mem_reverse.mp hx) y hy⟩
  have hrev1 : IsIntact C (R.reverse ++ u :: L) w := by
    have := isIntact_reverse h1
    simpa [List.reverse_append] using this
  have hnd2 : (R.reverse ++ u :: L).Nodup := by
    have := List.nodup_reverse.mpr hnd1
    simpa [List.reverse_append] using this
  have h2 := isIntact_of_rotLeft hnd2 (List.reverse_ne_nil_iff.mpr hR) hrev1 hwu
    (by rwa [List.getLast_reverse])
  have hrev2 := isIntact_reverse h2
  simpa [List.reverse_append] using hrev2

/-! ### Woodall's Iterative Hopping Sets `X_k` and `Y_k` -/

/-- Simultaneous definition of Woodall's iterative hopping pairs `(X_k, Y_k)`. -/
noncomputable def hopXY {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) : ℕ → Finset α × Finset α
  | 0 => (∅, ∅)
  | k + 1 =>
    open scoped Classical in
    let prevY := (hopXY G C v k).2
    let Xk := Finset.univ.filter (fun w => ∃ z ∈ insert v prevY, G.Adj z w)
    let Yk := C.toFinset.filter (fun u => cycPred C u ∈ Xk ∧ cycSucc C u ∈ Xk)
    (Xk, Yk)

/-- Woodall's `X_k` set (`X_0 = ∅`, `X_{k+1} = N_G(Y_k ∪ {v})`). -/
noncomputable def hopX {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) (k : ℕ) : Finset α :=
  (hopXY G C v k).1

/-- Woodall's `Y_k` set (`Y_0 = ∅`, `Y_{k+1} = {u ∈ C : cycPred C u ∈ X_{k+1} ∧ cycSucc C u ∈ X_{k+1}}`). -/
noncomputable def hopY {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) (k : ℕ) : Finset α :=
  (hopXY G C v k).2

lemma mem_hopX_succ {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List α} {v : α} {k : ℕ} {w : α} :
    w ∈ hopX G C v (k + 1) ↔ ∃ z ∈ insert v (hopY G C v k), G.Adj z w := by
  classical
  simp [hopX, hopY, hopXY]

lemma mem_hopY_succ {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List α} {v : α} {k : ℕ} {u : α} :
    u ∈ hopY G C v (k + 1) ↔
      u ∈ C ∧ cycPred C u ∈ hopX G C v (k + 1) ∧ cycSucc C u ∈ hopX G C v (k + 1) := by
  classical
  simp [hopX, hopY, hopXY]

lemma hopY_subset_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) (k : ℕ) :
    hopY G C v k ⊆ C.toFinset := by
  cases k with
  | zero => exact Finset.empty_subset _
  | succ k =>
    intro u hu
    exact List.mem_toFinset.mpr (mem_hopY_succ.mp hu).1

lemma hopX_mono_step {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) :
    ∀ k : ℕ, hopX G C v k ⊆ hopX G C v (k + 1) ∧ hopY G C v k ⊆ hopY G C v (k + 1) := by
  intro k
  induction k with
  | zero =>
    exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | succ k ih =>
    have hX : hopX G C v (k + 1) ⊆ hopX G C v (k + 2) := by
      intro w hw
      obtain ⟨z, hz, hzw⟩ := mem_hopX_succ.mp hw
      refine mem_hopX_succ.mpr ⟨z, ?_, hzw⟩
      rcases Finset.mem_insert.mp hz with hzv | hzY
      · rw [hzv]; exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (ih.2 hzY)
    refine ⟨hX, fun u hu => ?_⟩
    obtain ⟨huC, hp, hs⟩ := mem_hopY_succ.mp hu
    exact mem_hopY_succ.mpr ⟨huC, hX hp, hX hs⟩

lemma hopX_mono {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) {a b : ℕ} (hab : a ≤ b) :
    hopX G C v a ⊆ hopX G C v b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (hopX_mono_step G C v _).1

lemma hopY_mono {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) {a b : ℕ} (hab : a ≤ b) :
    hopY G C v a ⊆ hopY G C v b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (hopX_mono_step G C v _).2

/-- If `X_M` contains no two consecutive vertices of `C`, then `hopX r` and `hopY r` are disjoint
for all `r ≤ M`. -/
private lemma not_mem_hopY_of_mem_hopX {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List α} {v : α} {M : ℕ}
    (hnoConsec : ∀ u ∈ hopX G C v M, cycSucc C u ∉ hopX G C v M)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ M) (hr₂ : r₂ ≤ M) {u : α}
    (huX : u ∈ hopX G C v r₁) (huY : u ∈ hopY G C v r₂) : False := by
  cases r₂ with
  | zero => simp [hopY, hopXY] at huY
  | succ r₂ =>
    have hs := (mem_hopY_succ.mp huY).2.2
    exact hnoConsec u (hopX_mono G C v hr₁ huX) (hopX_mono G C v hr₂ hs)

/-! ### Master Pósa-Rotation Path Closure Lemma -/

/-- **Master Hopping Path Closure Lemma**:
Suppose `C` is a simple cycle in `G`, `v ∉ C`, and `hopX G C v M` contains no two consecutive
vertices of `C`. Let `P` be a `Nodup` adjacency chain (`2 ≤ P.length`, `P.toFinset ⊆ C.toFinset`)
whose endpoints `P.head` and `P.getLast` are adjacent to `z₁ ∈ insert v (hopY r₁)` and
`z₂ ∈ insert v (hopY r₂)` respectively (`r₁, r₂ ≤ M`). If every vertex of `hopY (max r₁ r₂ - 1)`
and each of `z₁, z₂` (when `≠ v`) belongs to `P` and is intact on `P`, then there exists a simple
cycle `C'` in `G` with vertex set `insert v P.toFinset` and length `P.length + 1`. -/
private lemma hopping_path_closure {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List α} (_hC : IsSimpleCycle G C)
    {v : α} (hvC : v ∉ C) {M : ℕ}
    (hnoConsec : ∀ u ∈ hopX G C v M, cycSucc C u ∉ hopX G C v M) :
    ∀ (s : ℕ) (r₁ r₂ : ℕ) (_hs : r₁ + r₂ = s) (_hr₁ : r₁ ≤ M) (_hr₂ : r₂ ≤ M)
      (P : List α) (hP2 : 2 ≤ P.length) (hPnd : P.Nodup) (hPch : P.IsChain G.Adj)
      (hPsub : ∀ x ∈ P, x ∈ C)
      (z₁ z₂ : α)
      (_hz₁ : z₁ ∈ insert v (hopY G C v r₁)) (_hz₂ : z₂ ∈ insert v (hopY G C v r₂))
      (_hadj₁ : G.Adj (P.head (List.ne_nil_of_length_pos (by omega))) z₁)
      (_hadj₂ : G.Adj (P.getLast (List.ne_nil_of_length_pos (by omega))) z₂)
      (_hint_below : ∀ w ∈ hopY G C v (max r₁ r₂ - 1), IsIntact C P w)
      (_hint₁ : z₁ ≠ v → IsIntact C P z₁)
      (_hint₂ : z₂ ≠ v → IsIntact C P z₂),
      ∃ C' : List α, IsSimpleCycle G C' ∧ C'.length = P.length + 1 ∧
        ∀ x, x ∈ C' ↔ x = v ∨ x ∈ P := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r₁ r₂ hs hr₁ hr₂ P hP2 hPnd hPch hPsub z₁ z₂ hz₁ hz₂ hadj₁ hadj₂
      hint_below hint₁ hint₂
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    -- Base case: `z₁ = v` and `z₂ = v` closes `P` with `v` into a cycle of length `P.length + 1`!
    by_cases hv12 : z₁ = v ∧ z₂ = v
    · obtain ⟨hz1v, hz2v⟩ := hv12
      rw [hz1v] at hadj₁
      rw [hz2v] at hadj₂
      refine ⟨v :: P, ?_, by simp, fun x => List.mem_cons⟩
      have hvP : v ∉ P := fun h => hvC (hPsub v h)
      refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hvP, hPnd⟩, ?_, ?_⟩
      · cases hPeq : P with
        | nil => exact (hPne hPeq).elim
        | cons a t =>
          have ha : P.head hPne = a := by simp [hPeq]
          exact List.isChain_cons_cons.mpr ⟨ha ▸ hadj₁.symm, hPeq ▸ hPch⟩
      · intro _
        rw [List.getLast_cons hPne, List.head_cons]
        exact hadj₂
    -- Handle symmetric reduction: ensure `r₁ ≥ r₂` by reversing `P` if `r₁ < r₂`.
    suffices hge : ∀ (r₁ r₂ : ℕ) (_hs : r₁ + r₂ = s) (_hr₁ : r₁ ≤ M) (_hr₂ : r₂ ≤ M)
        (_hrge : r₂ ≤ r₁) (Q : List α) (hQ2 : 2 ≤ Q.length) (_hQnd : Q.Nodup)
        (_hQch : Q.IsChain G.Adj) (_hQsub : ∀ x ∈ Q, x ∈ C)
        (w₁ w₂ : α) (_hw₁ : w₁ ∈ insert v (hopY G C v r₁)) (_hw₂ : w₂ ∈ insert v (hopY G C v r₂))
        (_hadj₁ : G.Adj (Q.head (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) hQ2))) w₁)
        (_hadj₂ : G.Adj (Q.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) hQ2))) w₂)
        (_hint_below : ∀ w ∈ hopY G C v (max r₁ r₂ - 1), IsIntact C Q w)
        (_hint₁ : w₁ ≠ v → IsIntact C Q w₁) (_hint₂ : w₂ ≠ v → IsIntact C Q w₂)
        (_hnotboth : ¬(w₁ = v ∧ w₂ = v)),
        ∃ C' : List α, IsSimpleCycle G C' ∧ C'.length = Q.length + 1 ∧
          ∀ x, x ∈ C' ↔ x = v ∨ x ∈ Q by
      by_cases hle : r₂ ≤ r₁
      · exact hge r₁ r₂ hs hr₁ hr₂ hle P hP2 hPnd hPch hPsub z₁ z₂ hz₁ hz₂ hadj₁ hadj₂
          hint_below hint₁ hint₂ hv12
      · have hrev := hge r₂ r₁ (by omega) hr₂ hr₁ (by omega) P.reverse
          (by simpa using hP2) (List.nodup_reverse.mpr hPnd) (isChain_reverse' hPch)
          (fun x hx => hPsub x (List.mem_reverse.mp hx))
          z₂ z₁ hz₂ hz₁
          (by rwa [List.head_reverse]) (by rwa [List.getLast_reverse])
          (fun w hw => isIntact_reverse (hint_below w (by rwa [Nat.max_comm])))
          (fun h => isIntact_reverse (hint₂ h)) (fun h => isIntact_reverse (hint₁ h))
          (fun ⟨h1, h2⟩ => hv12 ⟨h2, h1⟩)
        obtain ⟨C', hC', hlen', hmem'⟩ := hrev
        exact ⟨C', hC', by simpa using hlen', fun x => by simpa [List.mem_reverse] using hmem' x⟩
    intro r₁ r₂ hs hr₁ hr₂ hrge P hP2 hPnd hPch hPsub z₁ z₂ hz₁ hz₂ hadj₁ hadj₂
      hint_below hint₁ hint₂ hnotboth
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    -- If `r₁ = 0`, then `r₂ = 0`, forcing `z₁ = v ∧ z₂ = v`, contradiction.
    by_cases hr10 : r₁ = 0
    · have hr20 : r₂ = 0 := by omega
      subst hr10; subst hr20
      simp only [hopY, hopXY, Finset.mem_insert, Finset.notMem_empty, or_false] at hz₁ hz₂
      exact (hnotboth ⟨hz₁, hz₂⟩).elim
    -- Now `1 ≤ r₁` and `max r₁ r₂ = r₁`.
    have hmax : max r₁ r₂ = r₁ := Nat.max_eq_left hrge
    rw [hmax] at hint_below
    -- If `z₁ ∈ insert v (hopY G C v (r₁ - 1))`, drop `r₁` to `r₁ - 1` immediately!
    by_cases hz1_low : z₁ ∈ insert v (hopY G C v (r₁ - 1))
    · refine ih ((r₁ - 1) + r₂) (by omega) (r₁ - 1) r₂ rfl (by omega) hr₂
        P hP2 hPnd hPch hPsub z₁ z₂ hz1_low hz₂ hadj₁ hadj₂ ?_ hint₁ hint₂
      intro w hw
      exact hint_below w (hopY_mono G C v (by omega) hw)
    -- Otherwise `z₁ ≠ v` and `z₁ ∈ hopY G C v r₁`, `z₁ ∉ hopY G C v (r₁ - 1)`.
    have hz1_nev : z₁ ≠ v := fun h => hz1_low (by rw [h]; exact Finset.mem_insert_self v _)
    have hz1_Y : z₁ ∈ hopY G C v r₁ := (Finset.mem_insert.mp hz₁).resolve_left hz1_nev
    have hz1_notY : z₁ ∉ hopY G C v (r₁ - 1) := fun h => hz1_low (Finset.mem_insert_of_mem h)
    -- Unpack `z₁` intact on `P`: `P = L ++ z₁ :: R`.
    obtain ⟨L, R, hL, hR, hPsplit, hnb⟩ := hint₁ hz1_nev
    have hLch : L.IsChain G.Adj := isChain_of_append_left' (hPsplit ▸ hPch)
    have hRch : R.IsChain G.Adj := (List.isChain_cons.mp (isChain_of_append_right' (hPsplit ▸ hPch))).2
    have hp0_eq : P.head hPne = L.head hL := by simp [hPsplit, List.head_append_of_ne_nil hL]
    have hplast_eq : P.getLast hPne = R.getLast hR := by
      have h1 : P.getLast hPne = (L ++ z₁ :: R).getLast (hPsplit ▸ hPne) := by subst hPsplit; rfl
      rw [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil z₁ R), List.getLast_cons hR]
    -- Both `L.getLast hL` and `R.head hR` belong to `hopX G C v r₁`.
    have hz1_pred_succ : cycPred C z₁ ∈ hopX G C v r₁ ∧ cycSucc C z₁ ∈ hopX G C v r₁ := by
      cases hr1eq : r₁ with
      | zero => omega
      | succ k =>
        rw [hr1eq] at hz1_Y
        exact (mem_hopY_succ.mp hz1_Y).2
    have huL_X : L.getLast hL ∈ hopX G C v r₁ := by
      rcases hnb with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact hz1_pred_succ.1
      · exact hz1_pred_succ.2
    have huR_X : R.head hR ∈ hopX G C v r₁ := by
      rcases hnb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
      · exact hz1_pred_succ.2
      · exact hz1_pred_succ.1
    -- Hence `L.getLast hL` is adjacent to some `z₁' ∈ insert v (hopY (r₁ - 1))`.
    have hz1'_ex : ∃ z₁' ∈ insert v (hopY G C v (r₁ - 1)), G.Adj (L.getLast hL) z₁' := by
      cases hr1eq : r₁ with
      | zero => omega
      | succ k =>
        rw [hr1eq] at huL_X
        obtain ⟨z₁', hz₁', hadj⟩ := mem_hopX_succ.mp huL_X
        exact ⟨z₁', by simpa using hz₁', hadj.symm⟩
    obtain ⟨z₁', hz₁', hadj₁'⟩ := hz1'_ex
    -- Split into Subcase 2a (`z₁ ≠ z₂`) and Subcase 2b (`z₁ = z₂`).
    by_cases h12 : z₁ = z₂
    · -- Subcase 2b: Double Pósa cut `P' = L.reverse ++ z₁ :: R.reverse`!
      subst h12
      have hz2'_ex : ∃ z₂' ∈ insert v (hopY G C v (r₁ - 1)), G.Adj (R.head hR) z₂' := by
        cases hr1eq : r₁ with
        | zero => omega
        | succ k =>
          rw [hr1eq] at huR_X
          obtain ⟨z₂', hz₂', hadj⟩ := mem_hopX_succ.mp huR_X
          exact ⟨z₂', by simpa using hz₂', hadj.symm⟩
      obtain ⟨z₂', hz₂', hadj₂'⟩ := hz2'_ex
      let P' := L.reverse ++ z₁ :: R.reverse
      have hP'len : P'.length = P.length := by rw [hPsplit]; simp [P']
      have hP'ne : P' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP'mem : ∀ x, x ∈ P' ↔ x ∈ P := by
        intro x; rw [hPsplit]; simp [P']
      have hP'nd : P'.Nodup := by
        rw [hPsplit, List.nodup_append] at hPnd
        obtain ⟨hLnd, hR1nd, hdisj⟩ := hPnd
        rw [List.nodup_cons] at hR1nd
        rw [List.nodup_append, List.nodup_cons]
        refine ⟨List.nodup_reverse.mpr hLnd,
          ⟨fun h => hR1nd.1 (List.mem_reverse.mp h), List.nodup_reverse.mpr hR1nd.2⟩, ?_⟩
        intro x hx y hy
        exact hdisj x (List.mem_reverse.mp hx) y (by
          rcases List.mem_cons.mp hy with rfl | hyR
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z₁ (List.mem_reverse.mp hyR))
      have hP'ch : P'.IsChain G.Adj := by
        refine isChain_append_of_adj' (isChain_reverse' hLch) ?_ ?_
        · cases hReq : R.reverse with
          | nil => exact (List.reverse_ne_nil_iff.mpr hR hReq).elim
          | cons b t =>
            have hb : b = R.getLast hR := by
              have h1 : (b :: t).head (List.cons_ne_nil b t) =
                  R.reverse.head (List.reverse_ne_nil_iff.mpr hR) := by simp [hReq]
              rw [← List.head_reverse (List.reverse_ne_nil_iff.mpr hR)]
              exact h1
            refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
            · rw [hb, ← hplast_eq]; exact hadj₂.symm
            · have := isChain_reverse' hRch; rwa [hReq] at this
        · intro hne1 _
          rw [List.getLast_reverse, List.head_cons, ← hp0_eq]
          exact hadj₁
      have hP'head : P'.head hP'ne = L.getLast hL := by
        change (L.reverse ++ z₁ :: R.reverse).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = L.getLast hL
        rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL), List.head_reverse]
      have hP'last : P'.getLast hP'ne = R.head hR := by
        change (L.reverse ++ z₁ :: R.reverse).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = R.head hR
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z₁ R.reverse),
          List.getLast_cons (List.reverse_ne_nil_iff.mpr hR), List.getLast_reverse]
      have hint_P' : ∀ w ∈ hopY G C v (r₁ - 1), IsIntact C P' w := by
        intro w hw
        have hw_ne_z1 : w ≠ z₁ := fun h => hz1_notY (h ▸ hw)
        have hw_ne_uL : w ≠ L.getLast hL := fun h =>
          not_mem_hopY_of_mem_hopX hnoConsec hr₁ (by omega) huL_X (h ▸ hw)
        have hw_ne_uR : w ≠ R.head hR := fun h =>
          not_mem_hopY_of_mem_hopX hnoConsec hr₁ (by omega) huR_X (h ▸ hw)
        exact isIntact_of_rotBoth (hPsplit ▸ hPnd) hL hR (hPsplit ▸ hint_below w hw)
          hw_ne_z1 hw_ne_uL hw_ne_uR
      -- Note: since `z₂ = z₁` and `z₁ ∉ insert v (hopY (r₁ - 1))`, we must have `r₂ = r₁ ≥ 1`!
      have hr2_eq : r₂ = r₁ := by
        by_contra hne
        exact hz1_low (Finset.mem_insert.mp hz₂ |>.elim
          (fun h => by rw [h]; exact Finset.mem_insert_self v _)
          (fun h => Finset.mem_insert_of_mem (hopY_mono G C v (by omega) h)))
      have hres := ih ((r₁ - 1) + (r₁ - 1)) (by omega) (r₁ - 1) (r₁ - 1) rfl
        (by omega) (by omega) P' (by omega) hP'nd hP'ch
        (fun x hx => hPsub x ((hP'mem x).mp hx))
        z₁' z₂' hz₁' hz₂'
        (by rw [hP'head]; exact hadj₁') (by rw [hP'last]; exact hadj₂')
        (fun w hw => hint_P' w (hopY_mono G C v (by omega) hw))
        (fun h => hint_P' z₁' ((Finset.mem_insert.mp hz₁').resolve_left h))
        (fun h => hint_P' z₂' ((Finset.mem_insert.mp hz₂').resolve_left h))
      obtain ⟨C', hC', hlen', hmem'⟩ := hres
      exact ⟨C', hC', by rw [hlen', hP'len], fun x => by rw [hmem', hP'mem]⟩
    · -- Subcase 2a (`z₁ ≠ z₂`): Single Pósa rotation `P' = L.reverse ++ z₁ :: R`!
      let P' := L.reverse ++ z₁ :: R
      have hP'len : P'.length = P.length := by rw [hPsplit]; simp [P']
      have hP'ne : P' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP'mem : ∀ x, x ∈ P' ↔ x ∈ P := by
        intro x; rw [hPsplit]; simp [P']
      have hP'nd : P'.Nodup := by
        rw [hPsplit, List.nodup_append] at hPnd
        refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hPnd.1, hPnd.2.1,
          fun x hx y hy => hPnd.2.2 x (List.mem_reverse.mp hx) y hy⟩
      have hP'ch : P'.IsChain G.Adj := by
        refine isChain_append_of_adj' (isChain_reverse' hLch) (isChain_of_append_right' (hPsplit ▸ hPch)) ?_
        intro _ _
        rw [List.getLast_reverse, List.head_cons, ← hp0_eq]
        exact hadj₁
      have hP'head : P'.head hP'ne = L.getLast hL := by
        change (L.reverse ++ z₁ :: R).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = L.getLast hL
        rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL), List.head_reverse]
      have hP'last : P'.getLast hP'ne = P.getLast hPne := by
        change (L.reverse ++ z₁ :: R).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = P.getLast hPne
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z₁ R), List.getLast_cons hR, ← hplast_eq]
      have hint_P' : ∀ w ∈ hopY G C v (r₁ - 1), IsIntact C P' w := by
        intro w hw
        have hw_ne_z1 : w ≠ z₁ := fun h => hz1_notY (h ▸ hw)
        have hw_ne_uL : w ≠ L.getLast hL := fun h =>
          not_mem_hopY_of_mem_hopX hnoConsec hr₁ (by omega) huL_X (h ▸ hw)
        exact isIntact_of_rotLeft (hPsplit ▸ hPnd) hL (hPsplit ▸ hint_below w hw) hw_ne_z1 hw_ne_uL
      have hint2' : z₂ ≠ v → IsIntact C P' z₂ := by
        intro hz2_nev
        have hz2_Y : z₂ ∈ hopY G C v r₂ := (Finset.mem_insert.mp hz₂).resolve_left hz2_nev
        have hz2_ne_uL : z₂ ≠ L.getLast hL := fun h =>
          not_mem_hopY_of_mem_hopX hnoConsec hr₁ hr₂ huL_X (h ▸ hz2_Y)
        exact isIntact_of_rotLeft (hPsplit ▸ hPnd) hL (hPsplit ▸ hint₂ hz2_nev) (Ne.symm h12) hz2_ne_uL
      have hres := ih ((r₁ - 1) + r₂) (by omega) (r₁ - 1) r₂ rfl (by omega) hr₂
        P' (by omega) hP'nd hP'ch (fun x hx => hPsub x ((hP'mem x).mp hx))
        z₁' z₂ hz₁' hz₂
        (by rw [hP'head]; exact hadj₁') (by rw [hP'last]; exact hadj₂)
        (fun w hw => hint_P' w (hopY_mono G C v (by omega) hw))
        (fun h => hint_P' z₁' ((Finset.mem_insert.mp hz₁').resolve_left h))
        hint2'
      obtain ⟨C', hC', hlen', hmem'⟩ := hres
      exact ⟨C', hC', by rw [hlen', hP'len], fun x => by rw [hmem', hP'mem]⟩

/-! ### Component-Count Reduction Helper for Case E1 -/

/-- Deleting `v` (an isolated vertex of `G - S`) and adding `y ∈ S` adjacent to some
`w ∉ insert v S` strictly decreases the number of connected components of the complement. -/
private lemma card_components_swap_lt {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {S : Finset α} {v y w : α}
    (hvS : v ∉ S) (_hyS : y ∈ S) (hwS : w ∉ S) (hwv : w ≠ v)
    (hvisol : ∀ z, G.Adj v z → z ∈ S) (hyw : G.Adj y w) :
    let S' : Finset α := insert v (S.erase y)
    Nat.card (G.induce ((S' : Set α)ᶜ)).ConnectedComponent <
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
  classical
  intro S'
  have : Finite (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (G.induce ((S : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  let : Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  have : Finite (G.induce ((S' : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (G.induce ((S' : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  let : Fintype (G.induce ((S' : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  -- Surjection `φ : {c : C(G - S) // c ≠ [v]} → C(G - S')`: every `x ∉ S` with `x ≠ v` maps to `[x]` in `G - S'`.
  let vSub : ↥((S : Set α)ᶜ) := ⟨v, by simp [hvS]⟩
  let cv : (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    (G.induce ((S : Set α)ᶜ)).connectedComponentMk vSub
  have hv_only : ∀ a : ↥((S : Set α)ᶜ),
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk a = cv → a.1 = v := by
    intro a ha
    have hr' : (G.induce ((S : Set α)ᶜ)).Reachable vSub a :=
      (SimpleGraph.ConnectedComponent.exact ha).symm
    obtain ⟨p'⟩ := hr'
    cases p' with
    | nil => rfl
    | @cons x' y' z' hxy' _ =>
      exact (y'.2 (hvisol y'.1 hxy')).elim
  have hmemS' : ∀ a : ↥((S : Set α)ᶜ), a.1 ≠ v → a.1 ∉ S' := by
    intro a hav haS'
    rcases Finset.mem_insert.mp haS' with h1 | haE
    · exact hav h1
    · exact a.2 (Finset.mem_erase.mp haE).2
  have hmap_wd : ∀ a b : ↥((S : Set α)ᶜ),
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk a ≠ cv →
      (G.induce ((S : Set α)ᶜ)).Reachable a b →
      ∃ (ha : a.1 ∉ S') (hb : b.1 ∉ S'),
        (G.induce ((S' : Set α)ᶜ)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b hacv hab
    obtain ⟨p⟩ := hab
    induction p with
    | @nil x =>
      have hxv : x.1 ≠ v := fun h => hacv (congrArg _ (Subtype.ext h))
      exact ⟨hmemS' x hxv, hmemS' x hxv, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hxy q ih =>
      have hxv : x.1 ≠ v := fun h => hacv (congrArg _ (Subtype.ext h))
      have hycv : (G.induce ((S : Set α)ᶜ)).connectedComponentMk y ≠ cv := by
        intro hy
        apply hacv
        rw [← hy]
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)
      obtain ⟨hyS', hzS', hq⟩ := ih hycv
      have hxS' := hmemS' x hxv
      have hadj' : (G.induce ((S' : Set α)ᶜ)).Adj ⟨x.1, hxS'⟩ ⟨y.1, hyS'⟩ := hxy
      exact ⟨hxS', hzS', (SimpleGraph.Adj.reachable hadj').trans hq⟩
  let φ : {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent // c ≠ cv} →
      (G.induce ((S' : Set α)ᶜ)).ConnectedComponent := fun c =>
    let a := Quot.out c.1
    have ha_eq : (G.induce ((S : Set α)ᶜ)).connectedComponentMk a = c.1 := Quot.out_eq c.1
    have hav : a.1 ≠ v := fun h => c.2 (ha_eq.symm.trans (congrArg _ (Subtype.ext h)))
    (G.induce ((S' : Set α)ᶜ)).connectedComponentMk ⟨a.1, hmemS' a hav⟩
  have hφ_mk : ∀ (a : ↥((S : Set α)ᶜ)) (ha : (G.induce ((S : Set α)ᶜ)).connectedComponentMk a ≠ cv),
      φ ⟨(G.induce ((S : Set α)ᶜ)).connectedComponentMk a, ha⟩ =
        (G.induce ((S' : Set α)ᶜ)).connectedComponentMk
          ⟨a.1, hmemS' a (fun h => ha (congrArg _ (Subtype.ext h)))⟩ := by
    intro a ha
    dsimp only [φ]
    set a0 := Quot.out ((G.induce ((S : Set α)ᶜ)).connectedComponentMk a)
    have ha0_eq : (G.induce ((S : Set α)ᶜ)).connectedComponentMk a0 =
        (G.induce ((S : Set α)ᶜ)).connectedComponentMk a := Quot.out_eq _
    have hr : (G.induce ((S : Set α)ᶜ)).Reachable a0 a :=
      SimpleGraph.ConnectedComponent.exact ha0_eq
    obtain ⟨_, _, hr'⟩ := hmap_wd a0 a (by rwa [ha0_eq]) hr
    exact SimpleGraph.ConnectedComponent.sound hr'
  have hφ_surj : Function.Surjective φ := by
    intro d
    obtain ⟨x, rfl⟩ := Quot.exists_rep d
    by_cases hxy : x.1 = y
    · -- `x = y`, adjacent in `G - S'` to `w`!
      have hwS' : w ∉ S' := hmemS' ⟨w, by simp [hwS]⟩ hwv
      have hwcv : (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨w, by simp [hwS]⟩ ≠ cv :=
        fun h => hwv (hv_only ⟨w, by simp [hwS]⟩ h)
      refine ⟨⟨(G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨w, by simp [hwS]⟩, hwcv⟩, ?_⟩
      rw [hφ_mk]
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      change G.Adj w x.1
      rw [hxy]; exact hyw.symm
    · have hxS : x.1 ∉ S := fun hx => x.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxy, hx⟩))
      have hxv : x.1 ≠ v := fun h => x.2 (h ▸ Finset.mem_insert_self v _)
      have hxcv : (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨x.1, by simp [hxS]⟩ ≠ cv :=
        fun h => hxv (hv_only ⟨x.1, by simp [hxS]⟩ h)
      refine ⟨⟨(G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨x.1, by simp [hxS]⟩, hxcv⟩, ?_⟩
      rw [hφ_mk]
      rfl
  have hle := Fintype.card_le_of_surjective φ hφ_surj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsub : Fintype.card {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent // c ≠ cv} =
      Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨cv⟩
  omega

/-! ### Cycle-Surgery Path Initializations (`C - y`, `C - e`, `P*`, `P#`) -/

/-- Removing `a` from a simple cycle `C` yields a `Nodup` adjacency chain `P` of length `C.length - 1`
from `cycSucc C a` to `cycPred C a` on which every `w ∈ C` with `w ∉ {a, cycPred C a, cycSucc C a}`
is intact. -/
private lemma path_of_cycle_erase {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {a : α} (ha : a ∈ C) :
    ∃ (P : List α) (hP2 : 2 ≤ P.length),
      P.length = C.length - 1 ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ x, x ∈ P ↔ x ∈ C ∧ x ≠ a) ∧
      P.head (List.ne_nil_of_length_pos (by omega)) = cycSucc C a ∧
      P.getLast (List.ne_nil_of_length_pos (by omega)) = cycPred C a ∧
      (∀ w ∈ C, w ≠ a → w ≠ cycPred C a → w ≠ cycSucc C a → IsIntact C P w) := by
  obtain ⟨R, hRcyc, hRlen, hRmem, hRnb⟩ := rotate_cycle_at hC ha
  obtain ⟨hR3, hRnd, hRch, _⟩ := hRcyc
  have hRlen' : R.length = C.length - 1 := by simp at hRlen; omega
  have hR2 : 2 ≤ R.length := by have := hC.1; omega
  have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsplit_a := cycPred_cycSucc_of_split hRnd (by omega) (show a :: R = [] ++ a :: R from rfl)
  have hhead : R.head hRne = cycSucc C a := by
    rw [hsplit_a.2.1 hRne, (hRnb a ha).1]
  have hlast : R.getLast hRne = cycPred C a := by
    rw [hsplit_a.2.2.1 rfl hRne, (hRnb a ha).2]
  have haR : a ∉ R := (List.nodup_cons.mp hRnd).1
  refine ⟨R, hR2, hRlen', (List.nodup_cons.mp hRnd).2, (List.isChain_cons.mp hRch).2, ?_,
    hhead, hlast, ?_⟩
  · intro x
    constructor
    · intro hx; exact ⟨(hRmem x).mp (List.mem_cons_of_mem a hx), fun h => haR (h ▸ hx)⟩
    · intro ⟨hxC, hxa⟩; exact (List.mem_cons.mp ((hRmem x).mpr hxC)).resolve_left hxa
  · intro w hwC hwa hwpred hwsucc
    have hwR : w ∈ R := (List.mem_cons.mp ((hRmem w).mpr hwC)).resolve_left hwa
    obtain ⟨L₁, R₁, hRsplit⟩ := List.append_of_mem hwR
    have hL₁ne : L₁ ≠ [] := by
      intro h0; subst h0
      have : R.head hRne = w := by simp [hRsplit]
      exact hwsucc (this.symm.trans hhead)
    have hR₁ne : R₁ ≠ [] := by
      intro h0; subst h0
      have : R.getLast hRne = w := by simp [hRsplit]
      exact hwpred (this.symm.trans hlast)
    have hsplit_w := cycPred_cycSucc_of_split hRnd (by omega)
      (show a :: R = (a :: L₁) ++ w :: R₁ by simp [hRsplit])
    refine ⟨L₁, R₁, hL₁ne, hR₁ne, hRsplit, Or.inl ⟨?_, ?_⟩⟩
    · have h1 := hsplit_w.1 (List.cons_ne_nil a L₁)
      rw [List.getLast_cons hL₁ne, (hRnb w hwC).2] at h1
      exact h1
    · have h2 := hsplit_w.2.1 hR₁ne
      rw [(hRnb w hwC).1] at h2
      exact h2

/-- Opening a simple cycle `C` at edge `(a, cycSucc C a)` yields a `Nodup` adjacency chain `P` of
length `C.length` from `cycSucc C a` to `a` on which every `w ∈ C` with `w ∉ {a, cycSucc C a}` is
intact. -/
lemma path_of_cycle_open {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {a : α} (ha : a ∈ C) :
    ∃ (P : List α) (hP2 : 2 ≤ P.length),
      P.length = C.length ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ x, x ∈ P ↔ x ∈ C) ∧
      P.head (List.ne_nil_of_length_pos (by omega)) = cycSucc C a ∧
      P.getLast (List.ne_nil_of_length_pos (by omega)) = a ∧
      (∀ w ∈ C, w ≠ a → w ≠ cycSucc C a → IsIntact C P w) := by
  have ha_succ : cycSucc C a ∈ C := cycSucc_mem (by have := hC.1; omega) a
  obtain ⟨R, hRcyc, hRlen, hRmem, hRnb⟩ := rotate_cycle_at hC ha_succ
  obtain ⟨hR3, hRnd, hRch, _⟩ := hRcyc
  let P := cycSucc C a :: R
  have hP2 : 2 ≤ P.length := by change 2 ≤ (cycSucc C a :: R).length; omega
  have hPne : P ≠ [] := List.cons_ne_nil _ _
  have hRne : R ≠ [] := by
    intro h0; subst h0; simp at hR3
  have hsplit_s := cycPred_cycSucc_of_split hRnd (by omega) (show P = [] ++ cycSucc C a :: R from rfl)
  have hlast : P.getLast hPne = a := by
    rw [show P.getLast hPne = R.getLast hRne from List.getLast_cons hRne,
      hsplit_s.2.2.1 rfl hRne, (hRnb (cycSucc C a) ha_succ).2,
      cycPred_cycSucc hC.2.1 (by have := hC.1; omega) ha]
  refine ⟨P, hP2, hRlen, hRnd, hRch, hRmem, List.head_cons, hlast, ?_⟩
  intro w hwC hwa hws
  have hwP : w ∈ P := (hRmem w).mpr hwC
  obtain ⟨L₁, R₁, hPsplit⟩ := List.append_of_mem hwP
  have hL₁ne : L₁ ≠ [] := by
    intro h0; subst h0
    have : P.head hPne = w := by simp [hPsplit]
    exact hws (this.symm.trans List.head_cons)
  have hR₁ne : R₁ ≠ [] := by
    intro h0; subst h0
    have : P.getLast hPne = w := by simp [hPsplit]
    exact hwa (this.symm.trans hlast)
  have hsplit_w := cycPred_cycSucc_of_split hRnd (by omega) hPsplit
  refine ⟨L₁, R₁, hL₁ne, hR₁ne, hPsplit, Or.inl ⟨?_, ?_⟩⟩
  · rw [hsplit_w.1 hL₁ne, (hRnb w hwC).2]
  · rw [hsplit_w.2.1 hR₁ne, (hRnb w hwC).1]

/-- Given a chord `a ~ b` between two non-consecutive vertices of a simple cycle `C`
(`b ≠ a`, `b ≠ cycSucc C a`, `b ≠ cycPred C a`), breaking `(a⁻, a)` and `(b⁻, b)` and adding
`(a, b)` gives a spanning path `P*` of `C` with endpoints `a⁻` and `b⁻` on which every `w ∈ C`
with `w ∉ {a, b, a⁻, b⁻}` is intact. -/
private lemma path_of_cycle_chord_pred {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {a b : α} (ha : a ∈ C) (hb : b ∈ C)
    (hab_ne : a ≠ b) (hb_ns : b ≠ cycSucc C a) (hb_np : b ≠ cycPred C a) (hab : G.Adj a b) :
    ∃ (P : List α) (hP2 : 2 ≤ P.length),
      P.length = C.length ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ x, x ∈ P ↔ x ∈ C) ∧
      P.head (List.ne_nil_of_length_pos (by omega)) = cycPred C a ∧
      P.getLast (List.ne_nil_of_length_pos (by omega)) = cycPred C b ∧
      (∀ w ∈ C, w ≠ a → w ≠ b → w ≠ cycPred C a → w ≠ cycPred C b → IsIntact C P w) := by
  obtain ⟨R, hRcyc, hRlen, hRmem, hRnb⟩ := rotate_cycle_at hC ha
  obtain ⟨hR3, hRnd, hRch, hRcl⟩ := hRcyc
  have hRne : R ≠ [] := by intro h0; subst h0; simp at hR3
  have hbR : b ∈ R := (List.mem_cons.mp ((hRmem b).mpr hb)).resolve_left hab_ne.symm
  obtain ⟨M₁, M₂, hRsplit⟩ := List.append_of_mem hbR
  have hsplit_a := cycPred_cycSucc_of_split hRnd (by omega) (show a :: R = [] ++ a :: R from rfl)
  have hM₁ne : M₁ ≠ [] := by
    intro h0; subst h0
    have : R.head hRne = b := by simp [hRsplit]
    exact hb_ns (this.symm.trans (hsplit_a.2.1 hRne |>.trans (hRnb a ha).1))
  have hM₂ne : M₂ ≠ [] := by
    intro h0; subst h0
    have : R.getLast hRne = b := by simp [hRsplit]
    exact hb_np (this.symm.trans (hsplit_a.2.2.1 rfl hRne |>.trans (hRnb a ha).2))
  have hCeq : a :: R = (a :: M₁) ++ b :: M₂ := by simp [hRsplit]
  have hsplit_b := cycPred_cycSucc_of_split hRnd (by omega) hCeq
  have ha_pred : M₂.getLast hM₂ne = cycPred C a := by
    have hlastR : R.getLast hRne = M₂.getLast hM₂ne := by
      have h1 : R.getLast hRne = (M₁ ++ b :: M₂).getLast (hRsplit ▸ hRne) := by subst hRsplit; rfl
      rw [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil b M₂), List.getLast_cons hM₂ne]
    rw [← hlastR, hsplit_a.2.2.1 rfl hRne, (hRnb a ha).2]
  have hb_pred : M₁.getLast hM₁ne = cycPred C b := by
    have := hsplit_b.1 (List.cons_ne_nil a M₁)
    rw [List.getLast_cons hM₁ne, (hRnb b hb).2] at this
    exact this
  let P := M₂.reverse ++ b :: a :: M₁
  have hPlen : P.length = C.length := by
    rw [← hRlen, hCeq]; simp [P]; omega
  have hP2 : 2 ≤ P.length := by have := hC.1; omega
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPmem : ∀ x, x ∈ P ↔ x ∈ C := by
    intro x
    rw [← hRmem x, hCeq]
    simp only [P, List.mem_append, List.mem_reverse, List.mem_cons]
    constructor
    · rintro (h | rfl | rfl | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
    · rintro ((rfl | h) | (rfl | h))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
  have hPnd : P.Nodup := by
    rw [hCeq, List.nodup_append, List.nodup_cons, List.nodup_cons] at hRnd
    obtain ⟨⟨haM₁, hM₁nd⟩, ⟨hbM₂, hM₂nd⟩, hdisj⟩ := hRnd
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨List.nodup_reverse.mpr hM₂nd, ?_, ?_⟩
    · refine ⟨?_, haM₁, hM₁nd⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hM1
      · exact hab_ne rfl
      · exact hdisj b (List.mem_cons_of_mem a hM1) b List.mem_cons_self rfl
    · intro x hx y hy hxy
      subst hxy
      have hxM₂ : x ∈ M₂ := List.mem_reverse.mp hx
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hbM₂ hxM₂
      · exact hdisj x hy' x (List.mem_cons_of_mem b hxM₂) rfl
  have hPch : P.IsChain G.Adj := by
    have haM₁_ch : (a :: M₁).IsChain G.Adj := isChain_of_append_left' (hCeq ▸ hRch)
    have hbM₂_ch : (b :: M₂).IsChain G.Adj := isChain_of_append_right' (hCeq ▸ hRch)
    have hM₂_ch : M₂.IsChain G.Adj := (List.isChain_cons.mp hbM₂_ch).2
    have hbaM₁_ch : (b :: a :: M₁).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hab.symm, haM₁_ch⟩
    have hM₂hd : G.Adj b (M₂.head hM₂ne) := by
      have haux : ∀ (x : α) (L : List α) (hL : L ≠ []),
          (x :: L).IsChain G.Adj → G.Adj x (L.head hL) := by
        intro x L hL hc
        cases L with
        | nil => exact (hL rfl).elim
        | cons y ys => exact (List.isChain_cons_cons.mp hc).1
      exact haux b M₂ hM₂ne hbM₂_ch
    refine isChain_append_of_adj' (isChain_reverse' hM₂_ch) hbaM₁_ch ?_
    intro _ _
    rw [List.getLast_reverse, List.head_cons]
    exact hM₂hd.symm
  have hPhead : P.head hPne = cycPred C a := by
    change (M₂.reverse ++ b :: a :: M₁).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = cycPred C a
    rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hM₂ne), List.head_reverse, ha_pred]
  have hPlast : P.getLast hPne = cycPred C b := by
    change (M₂.reverse ++ b :: a :: M₁).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = cycPred C b
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hM₁ne, hb_pred]
  refine ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, ?_⟩
  intro w hwC hwa hwb hwap hwbp
  have hwR : w ∈ M₁ ∨ w ∈ M₂ := by
    have hw := (hRmem w).mpr hwC
    rw [hCeq] at hw; simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with (rfl | h1) | (rfl | h2)
    · exact (hwa rfl).elim
    · exact Or.inl h1
    · exact (hwb rfl).elim
    · exact Or.inr h2
  rcases hwR with hwM₁ | hwM₂
  · obtain ⟨A, B, hM₁split⟩ := List.append_of_mem hwM₁
    have hBne : B ≠ [] := by
      intro h0; subst h0
      have : M₁.getLast hM₁ne = w := by simp [hM₁split]
      exact hwbp (this.symm.trans hb_pred)
    have hsplit_w := cycPred_cycSucc_of_split hRnd (by omega)
      (show a :: R = (a :: A) ++ w :: (B ++ b :: M₂) by rw [hCeq, hM₁split]; simp [List.append_assoc])
    refine ⟨M₂.reverse ++ b :: a :: A, B,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hBne,
      by simp [P, hM₁split, List.append_assoc], Or.inl ⟨?_, ?_⟩⟩
    · have h1 := hsplit_w.1 (List.cons_ne_nil a A)
      rw [(hRnb w hwC).2] at h1
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.cons_ne_nil a A)]
      exact h1
    · have h2 := hsplit_w.2.1 (List.append_ne_nil_of_left_ne_nil hBne _)
      rw [List.head_append_of_ne_nil hBne, (hRnb w hwC).1] at h2
      exact h2
  · obtain ⟨A, B, hM₂split⟩ := List.append_of_mem hwM₂
    have hBne : B ≠ [] := by
      intro h0; subst h0
      have : M₂.getLast hM₂ne = w := by simp [hM₂split]
      exact hwap (this.symm.trans ha_pred)
    have hsplit_w := cycPred_cycSucc_of_split hRnd (by omega)
      (show a :: R = ((a :: M₁) ++ b :: A) ++ w :: B by rw [hCeq, hM₂split]; simp [List.append_assoc])
    refine ⟨B.reverse, A.reverse ++ b :: a :: M₁,
      List.reverse_ne_nil_iff.mpr hBne,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      by simp [P, hM₂split, List.reverse_append, List.append_assoc], Or.inr ⟨?_, ?_⟩⟩
    · rw [List.getLast_reverse]
      have h2 := hsplit_w.2.1 hBne
      rw [(hRnb w hwC).1] at h2
      exact h2
    · have h1 := hsplit_w.1 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b A))
      rw [(hRnb w hwC).2] at h1
      by_cases hA : A = []
      · subst hA
        simp only [List.reverse_nil, List.nil_append, List.head_cons]
        simpa using h1
      · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hA), List.head_reverse]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b A), List.getLast_cons hA] at h1
        exact h1

/-- Given two non-consecutive vertices `a, b` of a simple cycle `C` whose successors are adjacent
(`G.Adj (cycSucc C a) (cycSucc C b)`), breaking `(a, a⁺)` and `(b, b⁺)` and adding `(a⁺, b⁺)`
gives a spanning path `P#` of `C` with endpoints `a` and `b` on which every `w ∈ C` with
`w ∉ {a, b, a⁺, b⁺}` is intact. -/
lemma path_of_cycle_succ_adj {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle G C) {a b : α} (ha : a ∈ C) (hb : b ∈ C)
    (hab_ne : a ≠ b) (hb_ns : b ≠ cycSucc C a) (hb_np : b ≠ cycPred C a)
    (hadj : G.Adj (cycSucc C a) (cycSucc C b)) :
    ∃ (P : List α) (hP2 : 2 ≤ P.length),
      P.length = C.length ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ x, x ∈ P ↔ x ∈ C) ∧
      P.head (List.ne_nil_of_length_pos (by omega)) = a ∧
      P.getLast (List.ne_nil_of_length_pos (by omega)) = b ∧
      (∀ w ∈ C, w ≠ a → w ≠ b → w ≠ cycSucc C a → w ≠ cycSucc C b → IsIntact C P w) := by
  obtain ⟨R, hRcyc, hRlen, hRmem, hRnb⟩ := rotate_cycle_at hC ha
  obtain ⟨hR3, hRnd, hRch, hRcl⟩ := hRcyc
  have hRne : R ≠ [] := by intro h0; subst h0; simp at hR3
  have hbR : b ∈ R := (List.mem_cons.mp ((hRmem b).mpr hb)).resolve_left hab_ne.symm
  obtain ⟨M₁, M₂, hRsplit⟩ := List.append_of_mem hbR
  have hsplit_a := cycPred_cycSucc_of_split hRnd (by omega) (show a :: R = [] ++ a :: R from rfl)
  have hM₁ne : M₁ ≠ [] := by
    intro h0; subst h0
    have : R.head hRne = b := by simp [hRsplit]
    exact hb_ns (this.symm.trans (hsplit_a.2.1 hRne |>.trans (hRnb a ha).1))
  have hM₂ne : M₂ ≠ [] := by
    intro h0; subst h0
    have : R.getLast hRne = b := by simp [hRsplit]
    exact hb_np (this.symm.trans (hsplit_a.2.2.1 rfl hRne |>.trans (hRnb a ha).2))
  have hCeq : a :: R = (a :: M₁) ++ b :: M₂ := by simp [hRsplit]
  have hsplit_b := cycPred_cycSucc_of_split hRnd (by omega) hCeq
  have ha_succ : M₁.head hM₁ne = cycSucc C a := by
    have hheadR : R.head hRne = M₁.head hM₁ne := by
      have h1 : R.head hRne = (M₁ ++ b :: M₂).head (hRsplit ▸ hRne) := by subst hRsplit; rfl
      rw [h1, List.head_append_of_ne_nil hM₁ne]
    rw [← hheadR, hsplit_a.2.1 hRne, (hRnb a ha).1]
  have hb_succ : M₂.head hM₂ne = cycSucc C b := by
    rw [hsplit_b.2.1 hM₂ne, (hRnb b hb).1]
  let P := (a :: M₂.reverse) ++ (M₁ ++ [b])
  have hPlen : P.length = C.length := by rw [← hRlen, hCeq]; simp [P]; omega
  have hP2 : 2 ≤ P.length := by have := hC.1; omega
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPmem : ∀ x, x ∈ P ↔ x ∈ C := by
    intro x
    rw [← hRmem x, hCeq]
    simp only [P, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((rfl | h) | (h | rfl))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl rfl)
    · rintro ((rfl | h) | (rfl | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr h)
  have hPnd : P.Nodup := by
    rw [hCeq, List.nodup_append, List.nodup_cons, List.nodup_cons] at hRnd
    obtain ⟨⟨haM₁, hM₁nd⟩, ⟨hbM₂, hM₂nd⟩, hdisj⟩ := hRnd
    have haM₂ : a ∉ M₂ := fun h => hdisj a List.mem_cons_self a (List.mem_cons_of_mem b h) rfl
    have hbM₁ : b ∉ M₁ := fun h => hdisj b (List.mem_cons_of_mem a h) b List.mem_cons_self rfl
    have hM₂M₁ : ∀ x ∈ M₂.reverse, ∀ y ∈ M₁, x ≠ y := fun x hx y hy =>
      (hdisj y (List.mem_cons_of_mem a hy) x (List.mem_cons_of_mem b (List.mem_reverse.mp hx))).symm
    dsimp only [P]
    rw [List.nodup_append, List.nodup_cons, List.nodup_append]
    refine ⟨⟨by simpa using haM₂, List.nodup_reverse.mpr hM₂nd⟩,
      ⟨hM₁nd, List.nodup_singleton b, fun x hx y hy hxy => by
        subst hxy; exact hbM₁ (List.mem_singleton.mp hy ▸ hx)⟩, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases List.mem_cons.mp hx with rfl | hxM₂
    · rcases List.mem_append.mp hy with hyM₁ | hyb
      · exact haM₁ hyM₁
      · exact hab_ne (List.mem_singleton.mp hyb)
    · rcases List.mem_append.mp hy with hyM₁ | hyb
      · exact hM₂M₁ x hxM₂ x hyM₁ rfl
      · exact hbM₂ (List.mem_singleton.mp hyb ▸ List.mem_reverse.mp hxM₂)
  have hPch : P.IsChain G.Adj := by
    have haM₁_ch : (a :: M₁).IsChain G.Adj := isChain_of_append_left' (hCeq ▸ hRch)
    have hM₁_ch : M₁.IsChain G.Adj := (List.isChain_cons.mp haM₁_ch).2
    have hbM₂_ch : (b :: M₂).IsChain G.Adj := isChain_of_append_right' (hCeq ▸ hRch)
    have hM₂_ch : M₂.IsChain G.Adj := (List.isChain_cons.mp hbM₂_ch).2
    have haM₂last : G.Adj a (M₂.getLast hM₂ne) := by
      have hcl' := hRcl (List.cons_ne_nil a R)
      rw [List.head_cons, List.getLast_cons hRne] at hcl'
      have hlastR : R.getLast hRne = M₂.getLast hM₂ne := by
        have h1 : R.getLast hRne = (M₁ ++ b :: M₂).getLast (hRsplit ▸ hRne) := by subst hRsplit; rfl
        rw [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil b M₂), List.getLast_cons hM₂ne]
      rw [hlastR] at hcl'
      exact hcl'.symm
    have haM₂rev_ch : (a :: M₂.reverse).IsChain G.Adj := by
      cases hM₂req : M₂.reverse with
      | nil => exact (List.reverse_ne_nil_iff.mpr hM₂ne hM₂req).elim
      | cons c t =>
        have hc : c = M₂.getLast hM₂ne := by
          have h1 : (c :: t).head (List.cons_ne_nil c t) =
              M₂.reverse.head (List.reverse_ne_nil_iff.mpr hM₂ne) := by simp [hM₂req]
          rw [← List.head_reverse (List.reverse_ne_nil_iff.mpr hM₂ne)]
          exact h1
        refine List.isChain_cons_cons.mpr ⟨hc ▸ haM₂last, ?_⟩
        have := isChain_reverse' hM₂_ch; rwa [hM₂req] at this
    have hM₁b_ch : (M₁ ++ [b]).IsChain G.Adj := by
      refine isChain_append_of_adj' hM₁_ch (List.isChain_singleton b) ?_
      intro _ _
      rw [List.head_singleton]
      have h1 : M₁.getLast hM₁ne = cycPred C b := by
        have := hsplit_b.1 (List.cons_ne_nil a M₁)
        rw [List.getLast_cons hM₁ne, (hRnb b hb).2] at this; exact this
      rw [h1]; exact cycPred_adj hC hb
    dsimp only [P]
    refine isChain_append_of_adj' haM₂rev_ch hM₁b_ch ?_
    intro _ _
    rw [List.getLast_cons (List.reverse_ne_nil_iff.mpr hM₂ne), List.getLast_reverse,
      List.head_append_of_ne_nil hM₁ne, ha_succ, hb_succ]
    exact hadj.symm
  have hPhead : P.head hPne = a := by simp [P]
  have hPlast : P.getLast hPne = b := by simp [P]
  refine ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, ?_⟩
  intro w hwC hwa hwb hwas hwbs
  have hwR : w ∈ M₁ ∨ w ∈ M₂ := by
    have hw := (hRmem w).mpr hwC
    rw [hCeq] at hw; simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with (rfl | h1) | (rfl | h2)
    · exact (hwa rfl).elim
    · exact Or.inl h1
    · exact (hwb rfl).elim
    · exact Or.inr h2
  rcases hwR with hwM₁ | hwM₂
  · obtain ⟨A, B, hM₁split⟩ := List.append_of_mem hwM₁
    have hAne : A ≠ [] := by
      intro h0; subst h0
      have : M₁.head hM₁ne = w := by simp [hM₁split]
      exact hwas (this.symm.trans ha_succ)
    have hsplit_w := cycPred_cycSucc_of_split hRnd (by omega)
      (show a :: R = (a :: A) ++ w :: (B ++ b :: M₂) by rw [hCeq, hM₁split]; simp [List.append_assoc])
    refine ⟨(a :: M₂.reverse) ++ A, B ++ [b],
      List.append_ne_nil_of_right_ne_nil _ hAne,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b []),
      by simp [P, hM₁split, List.append_assoc], Or.inl ⟨?_, ?_⟩⟩
    · rw [List.getLast_append_of_ne_nil _ hAne]
      have h1 := hsplit_w.1 (List.cons_ne_nil a A)
      rw [List.getLast_cons hAne, (hRnb w hwC).2] at h1
      exact h1
    · have h2 := hsplit_w.2.1 (List.append_ne_nil_of_right_ne_nil B (List.cons_ne_nil b M₂))
      rw [(hRnb w hwC).1] at h2
      by_cases hB : B = []
      · subst hB; simpa using h2
      · rw [List.head_append_of_ne_nil hB]
        rw [List.head_append_of_ne_nil hB] at h2
        exact h2
  · obtain ⟨A, B, hM₂split⟩ := List.append_of_mem hwM₂
    have hAne : A ≠ [] := by
      intro h0; subst h0
      have : M₂.head hM₂ne = w := by simp [hM₂split]
      exact hwbs (this.symm.trans hb_succ)
    have hsplit_w := cycPred_cycSucc_of_split hRnd (by omega)
      (show a :: R = ((a :: M₁) ++ b :: A) ++ w :: B by rw [hCeq, hM₂split]; simp [List.append_assoc])
    refine ⟨a :: B.reverse, A.reverse ++ (M₁ ++ [b]),
      List.cons_ne_nil a _,
      List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b [])),
      by simp [P, hM₂split, List.reverse_append, List.append_assoc], Or.inr ⟨?_, ?_⟩⟩
    · have h2 := hsplit_w.2.1
      by_cases hB : B = []
      · subst hB
        simp only [List.reverse_nil, List.getLast_singleton]
        have h3 := hsplit_w.2.2.2 rfl (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil a M₁) _)
        rw [List.head_append_of_ne_nil (List.cons_ne_nil a M₁), List.head_cons, (hRnb w hwC).1] at h3
        exact h3
      · rw [List.getLast_cons (List.reverse_ne_nil_iff.mpr hB), List.getLast_reverse]
        rw [h2 hB, (hRnb w hwC).1]
    · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hAne), List.head_reverse]
      have h1 := hsplit_w.1 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b A))
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b A), List.getLast_cons hAne,
        (hRnb w hwC).2] at h1
      exact h1

/-! ### Woodall's Hopping Lemma (1973) -/

/-- Core induction of Woodall's Hopping Lemma: for every `k : ℕ`, `hopX G C v k ⊆ C.toFinset` and
`hopX G C v k` contains no two consecutive vertices of `C`. -/
theorem woodall_hopping_levels
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List α} (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List α, IsSimpleCycle G C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List α, IsSimpleCycle G C' → C'.length = C.length →
      Nat.card (G.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (G.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent)
    {v : α} (hvC : v ∉ C) (hvisol : ∀ w, G.Adj v w → w ∈ C) :
    ∀ k : ℕ, hopX G C v k ⊆ C.toFinset ∧
      ∀ u ∈ hopX G C v k, cycSucc C u ∉ hopX G C v k := by
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  intro k
  induction k with
  | zero =>
    exact ⟨Finset.empty_subset _, fun _ hu => by simp [hopX, hopXY] at hu⟩
  | succ k ih =>
    obtain ⟨hXsub, hnoConsec⟩ := ih
    -- Part 1: `hopX G C v (k + 1) ⊆ C.toFinset`.
    have hsub' : hopX G C v (k + 1) ⊆ C.toFinset := by
      intro w hw
      by_contra hwC
      have hwC' : w ∉ C := fun h => hwC (List.mem_toFinset.mpr h)
      obtain ⟨z, hz, hzw⟩ := mem_hopX_succ.mp hw
      rcases Finset.mem_insert.mp hz with rfl | hzY
      · exact hwC' (hvisol w hzw)
      · -- `z ∈ hopY G C v k` (`k ≥ 1`), so `z ∉ hopY G C v (k - 1)` by IH `hXsub`!
        cases k with
        | zero => simp [hopY, hopXY] at hzY
        | succ k' =>
          have hz_not_prev : z ∉ hopY G C v k' := by
            intro hprev
            have hwprev : w ∈ hopX G C v (k' + 1) :=
              mem_hopX_succ.mpr ⟨z, Finset.mem_insert_of_mem hprev, hzw⟩
            exact hwC (hXsub hwprev)
          have hz_info := mem_hopY_succ.mp hzY
          have hzC : z ∈ C := hz_info.1
          obtain ⟨z₁, hz₁, hadj₁⟩ := mem_hopX_succ.mp hz_info.2.2
          obtain ⟨z₂, hz₂, hadj₂⟩ := mem_hopX_succ.mp hz_info.2.1
          obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, hPint⟩ :=
            path_of_cycle_erase hC hzC
          have hint_k' : ∀ u ∈ hopY G C v k', IsIntact C P u := by
            intro u hu
            have huC : u ∈ C := List.mem_toFinset.mp (hopY_subset_cycle G C v k' hu)
            have huz : u ≠ z := fun h => hz_not_prev (h ▸ hu)
            have hup : u ≠ cycPred C z := fun h =>
              not_mem_hopY_of_mem_hopX hnoConsec le_rfl (by omega) hz_info.2.1 (h ▸ hu)
            have hus : u ≠ cycSucc C z := fun h =>
              not_mem_hopY_of_mem_hopX hnoConsec le_rfl (by omega) hz_info.2.2 (h ▸ hu)
            exact hPint u huC huz hup hus
          have hC'_ex := hopping_path_closure hC hvC hnoConsec (k' + k') k' k' rfl
            (by omega) (by omega) P hP2 hPnd hPch (fun x hx => ((hPmem x).mp hx).1)
            z₁ z₂ hz₁ hz₂
            (by rw [hPhead]; exact hadj₁.symm) (by rw [hPlast]; exact hadj₂.symm)
            (fun u hu => hint_k' u (hopY_mono G C v (by omega) hu))
            (fun h => hint_k' z₁ ((Finset.mem_insert.mp hz₁).resolve_left h))
            (fun h => hint_k' z₂ ((Finset.mem_insert.mp hz₂).resolve_left h))
          obtain ⟨C', hC', hC'len, hC'mem⟩ := hC'_ex
          have hlen_eq : C'.length = C.length := by omega
          have hS'_eq : C'.toFinset = insert v (C.toFinset.erase z) := by
            ext x
            simp only [List.mem_toFinset, hC'mem, hPmem, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hxC, hxz⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hxz, hxC⟩
            · rintro (rfl | ⟨hxz, hxC⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hxC, hxz⟩
          have hwv : w ≠ v := by
            intro hw_eq
            have hzX1 : z ∈ hopX G C v 1 :=
              mem_hopX_succ.mpr ⟨v, Finset.mem_insert_self v _, (hw_eq ▸ hzw).symm⟩
            exact not_mem_hopY_of_mem_hopX hnoConsec (by omega) le_rfl hzX1 hzY
          have hlt := card_components_swap_lt (S := C.toFinset)
            (by simpa using hvC) (List.mem_toFinset.mpr hzC) (by simpa using hwC') hwv
            (fun u hu => List.mem_toFinset.mpr (hvisol u hu)) hzw
          rw [← hS'_eq] at hlt
          have hle := hminComp C' hC' hlen_eq
          omega
    -- Part 2: `hopX G C v (k + 1)` contains no two consecutive vertices of `C`.
    refine ⟨hsub', ?_⟩
    intro u hu hus
    have huC : u ∈ C := List.mem_toFinset.mp (hsub' hu)
    have husC : cycSucc C u ∈ C := List.mem_toFinset.mp (hsub' hus)
    obtain ⟨z₂, hz₂, hadj₂⟩ := mem_hopX_succ.mp hu
    obtain ⟨z₁, hz₁, hadj₁⟩ := mem_hopX_succ.mp hus
    -- Helper: if ANY vertex `a ∈ hopY k` is adjacent to `b ∈ insert v (hopY k)`, derive `False`!
    have hno_Y_adj : ∀ a b : α, a ∈ hopY G C v k → b ∈ insert v (hopY G C v k) →
        G.Adj a b → False := by
      intro a b haY hbY hab
      cases k with
      | zero => simp [hopY, hopXY] at haY
      | succ k' =>
        have ha_info := mem_hopY_succ.mp haY
        have haC : a ∈ C := ha_info.1
        have hb_nev : b ≠ v := by
          intro hb_eq
          have haX1 : a ∈ hopX G C v 1 :=
            mem_hopX_succ.mpr ⟨v, Finset.mem_insert_self v _, (hb_eq ▸ hab).symm⟩
          exact not_mem_hopY_of_mem_hopX hnoConsec (by omega) le_rfl haX1 haY
        have hbY' : b ∈ hopY G C v (k' + 1) := (Finset.mem_insert.mp hbY).resolve_left hb_nev
        have hb_info := mem_hopY_succ.mp hbY'
        have hbC : b ∈ C := hb_info.1
        have ha_not_prev : a ∉ hopY G C v k' := by
          intro hprev
          have hbX : b ∈ hopX G C v (k' + 1) :=
            mem_hopX_succ.mpr ⟨a, Finset.mem_insert_of_mem hprev, hab⟩
          exact not_mem_hopY_of_mem_hopX hnoConsec le_rfl le_rfl hbX hbY'
        have hb_not_prev : b ∉ hopY G C v k' := by
          intro hprev
          have haX : a ∈ hopX G C v (k' + 1) :=
            mem_hopX_succ.mpr ⟨b, Finset.mem_insert_of_mem hprev, hab.symm⟩
          exact not_mem_hopY_of_mem_hopX hnoConsec le_rfl le_rfl haX haY
        have hb_ns : b ≠ cycSucc C a := fun h =>
          not_mem_hopY_of_mem_hopX hnoConsec le_rfl le_rfl ha_info.2.2 (h ▸ hbY')
        have hb_np : b ≠ cycPred C a := fun h =>
          not_mem_hopY_of_mem_hopX hnoConsec le_rfl le_rfl ha_info.2.1 (h ▸ hbY')
        obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, hPint⟩ :=
          path_of_cycle_chord_pred hC haC hbC hab.ne hb_ns hb_np hab
        obtain ⟨w₁, hw₁, hwa₁⟩ := mem_hopX_succ.mp ha_info.2.1
        obtain ⟨w₂, hw₂, hwa₂⟩ := mem_hopX_succ.mp hb_info.2.1
        have hint_k' : ∀ w ∈ hopY G C v k', IsIntact C P w := by
          intro w hw
          have hwC : w ∈ C := List.mem_toFinset.mp (hopY_subset_cycle G C v k' hw)
          exact hPint w hwC (fun h => ha_not_prev (h ▸ hw)) (fun h => hb_not_prev (h ▸ hw))
            (fun h => not_mem_hopY_of_mem_hopX hnoConsec le_rfl (by omega) ha_info.2.1 (h ▸ hw))
            (fun h => not_mem_hopY_of_mem_hopX hnoConsec le_rfl (by omega) hb_info.2.1 (h ▸ hw))
        have hC'_ex := hopping_path_closure hC hvC hnoConsec (k' + k') k' k' rfl
          (by omega) (by omega) P hP2 hPnd hPch (fun x hx => (hPmem x).mp hx)
          w₁ w₂ hw₁ hw₂
          (by rw [hPhead]; exact hwa₁.symm) (by rw [hPlast]; exact hwa₂.symm)
          (fun w hw => hint_k' w (hopY_mono G C v (by omega) hw))
          (fun h => hint_k' w₁ ((Finset.mem_insert.mp hw₁).resolve_left h))
          (fun h => hint_k' w₂ ((Finset.mem_insert.mp hw₂).resolve_left h))
        obtain ⟨C', hC', hC'len, _⟩ := hC'_ex
        have hle := hmax C' hC'
        omega
    -- Neither `u` nor `cycSucc C u` can belong to `hopY G C v k` (by `hno_Y_adj`)!
    have hu_notY : u ∉ hopY G C v k := fun h => hno_Y_adj u z₂ h hz₂ hadj₂.symm
    have hus_notY : cycSucc C u ∉ hopY G C v k := fun h => hno_Y_adj (cycSucc C u) z₁ h hz₁ hadj₁.symm
    -- Open `C` at `(u, cycSucc C u)`: every `w ∈ hopY k` is intact on `P`!
    obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, hPint⟩ :=
      path_of_cycle_open hC huC
    have hint_k : ∀ w ∈ hopY G C v k, IsIntact C P w := by
      intro w hw
      have hwC : w ∈ C := List.mem_toFinset.mp (hopY_subset_cycle G C v k hw)
      exact hPint w hwC (fun h => hu_notY (h ▸ hw)) (fun h => hus_notY (h ▸ hw))
    have hC'_ex := hopping_path_closure hC hvC hnoConsec (k + k) k k rfl
      le_rfl le_rfl P hP2 hPnd hPch (fun x hx => (hPmem x).mp hx)
      z₁ z₂ hz₁ hz₂
      (by rw [hPhead]; exact hadj₁.symm) (by rw [hPlast]; exact hadj₂.symm)
      (fun w hw => hint_k w (hopY_mono G C v (by omega) hw))
      (fun h => hint_k z₁ ((Finset.mem_insert.mp hz₁).resolve_left h))
      (fun h => hint_k z₂ ((Finset.mem_insert.mp hz₂).resolve_left h))
    obtain ⟨C', hC', hC'len, _⟩ := hC'_ex
    have hle := hmax C' hC'
    omega

/-- Stabilization of the monotone sequence `hopY G C v k ⊆ C.toFinset` by `k = C.length`. -/
private lemma hopY_stabilizes {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) :
    hopY G C v (C.length + 1) = hopY G C v C.length := by
  -- If `hopY (j+1) = hopY j`, then `hopX (j+2) = hopX (j+1)` and `hopY (j+2) = hopY (j+1)`.
  have hstep : ∀ j : ℕ, hopY G C v (j + 1) = hopY G C v j →
      hopY G C v (j + 2) = hopY G C v (j + 1) := by
    intro j hj
    have hXeq : hopX G C v (j + 2) = hopX G C v (j + 1) := by
      ext w; simp only [mem_hopX_succ, hj]
    ext u; simp only [mem_hopY_succ, hXeq]
  have hstay : ∀ j m : ℕ, hopY G C v (j + 1) = hopY G C v j →
      hopY G C v (j + m + 1) = hopY G C v (j + m) := by
    intro j m hj
    induction m with
    | zero => simpa using hj
    | succ m ih => simpa [Nat.add_assoc] using hstep (j + m) ih
  by_contra hne
  -- Then for every `j ≤ C.length`, `hopY (j+1) ≠ hopY j`, so `(hopY j).card ≥ j`!
  have hgrow : ∀ j : ℕ, j ≤ C.length + 1 → j ≤ (hopY G C v j).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj_ne : hopY G C v (j + 1) ≠ hopY G C v j := by
        intro heq
        have := hstay j (C.length - j) heq
        rw [show j + (C.length - j) = C.length by omega] at this
        exact hne this
      have hss : hopY G C v j ⊂ hopY G C v (j + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨(hopX_mono_step G C v j).2, hj_ne.symm⟩
      have hlt := Finset.card_lt_card hss
      have hle := ih (by omega)
      omega
  have hle_card : (hopY G C v (C.length + 1)).card ≤ C.length := by
    calc (hopY G C v (C.length + 1)).card
        ≤ C.toFinset.card := Finset.card_le_card (hopY_subset_cycle G C v _)
      _ ≤ C.length := List.toFinset_card_le C
  have hge_card := hgrow (C.length + 1) le_rfl
  omega

/-- **Woodall's Hopping Lemma (1973) — Full Package**:
Let `C` be a longest simple cycle of `G` minimizing `c(G - V(C))`, and let `v ∉ C` be an isolated
vertex of `G - V(C)`. Setting `K := C.length`, `Y := hopY G C v K`, and `X := hopX G C v (K + 1)`:
1. `X ⊆ C.toFinset` and `Y ⊆ C.toFinset`;
2. `∀ u ∈ insert v Y, ∀ w, G.Adj u w → w ∈ X` (closed neighborhood: `N_G(Y ∪ {v}) = X`);
3. `∀ u ∈ X, cycSucc C u ∉ X` (no two consecutive vertices of `C` lie in `X`), and `Disjoint X Y`;
4. `G.IsIndepSet (insert v Y : Set α)`;
5. `G.IsIndepSet (insert v (X.image (cycSucc C)) : Set α)` of cardinality `X.card + 1`, and
   `G.IsIndepSet (insert v (X.image (cycPred C)) : Set α)` of cardinality `X.card + 1`. -/
theorem woodall_hopping_lemma
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {C : List α} (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List α, IsSimpleCycle G C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List α, IsSimpleCycle G C' → C'.length = C.length →
      Nat.card (G.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (G.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent)
    {v : α} (hvC : v ∉ C) (hvisol : ∀ w, G.Adj v w → w ∈ C) :
    let K := C.length
    let Y := hopY G C v K
    let X := hopX G C v (K + 1)
    X ⊆ C.toFinset ∧
    Y ⊆ C.toFinset ∧
    (∀ u ∈ insert v Y, ∀ w, G.Adj u w → w ∈ X) ∧
    (∀ u ∈ X, cycSucc C u ∉ X) ∧
    Disjoint X Y ∧
    G.IsIndepSet (↑(insert v Y) : Set α) ∧
    (G.IsIndepSet (↑(insert v (X.image (cycSucc C))) : Set α) ∧
      (insert v (X.image (cycSucc C))).card = X.card + 1) ∧
    (G.IsIndepSet (↑(insert v (X.image (cycPred C))) : Set α) ∧
      (insert v (X.image (cycPred C))).card = X.card + 1) := by
  classical
  intro K Y X
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  have hstabY : hopY G C v (K + 1) = Y := hopY_stabilizes G C v
  have hstabX : hopX G C v (K + 2) = X := by
    ext w; change w ∈ hopX G C v (K + 2) ↔ w ∈ hopX G C v (K + 1)
    simp only [mem_hopX_succ, hstabY, Y]
  have hXlvl := woodall_hopping_levels hC hmax hminComp hvC hvisol (K + 1)
  have hXsub : X ⊆ C.toFinset := hXlvl.1
  have hnoConsec : ∀ u ∈ X, cycSucc C u ∉ X := hXlvl.2
  have hYsub : Y ⊆ C.toFinset := hopY_subset_cycle G C v K
  have hclosed : ∀ u ∈ insert v Y, ∀ w, G.Adj u w → w ∈ X := fun u hu w huw =>
    mem_hopX_succ.mpr ⟨u, hu, huw⟩
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro u huX huY
    exact not_mem_hopY_of_mem_hopX hnoConsec le_rfl (by omega) huX huY
  have hYind : G.IsIndepSet (↑(insert v Y) : Set α) := by
    intro a ha b hb _ hab
    have hbX : b ∈ X := hclosed a (Finset.mem_coe.mp ha) b hab
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbY
    · exact hvC (List.mem_toFinset.mp (hXsub hbX))
    · exact Finset.disjoint_left.mp hdisj hbX hbY
  -- Independence of `insert v (X.image (cycSucc C))`!
  have hXplus_ind : G.IsIndepSet (↑(insert v (X.image (cycSucc C))) : Set α) := by
    intro a ha b hb hne hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at ha hb
    rcases ha with hav | ⟨x₁, hx₁, rfl⟩
    · rcases hb with hbv | ⟨x₂, hx₂, rfl⟩
      · exact hne (hav.trans hbv.symm)
      · have hmem : cycSucc C x₂ ∈ X := hclosed v (Finset.mem_insert_self v _) _ (hav ▸ hab)
        exact hnoConsec x₂ hx₂ hmem
    · rcases hb with hbv | ⟨x₂, hx₂, rfl⟩
      · have hmem : cycSucc C x₁ ∈ X := hclosed v (Finset.mem_insert_self v _) _ (hbv ▸ hab).symm
        exact hnoConsec x₁ hx₁ hmem
      · -- `x₁, x₂ ∈ X`, `cycSucc C x₁ ~ cycSucc C x₂`!
        have hx1C : x₁ ∈ C := List.mem_toFinset.mp (hXsub hx₁)
        have hx2C : x₂ ∈ C := List.mem_toFinset.mp (hXsub hx₂)
        have hx12_ne : x₁ ≠ x₂ := fun h => hne (congrArg (cycSucc C) h)
        have hx2_ns : x₂ ≠ cycSucc C x₁ := fun h => hnoConsec x₁ hx₁ (h ▸ hx₂)
        have hx2_np : x₂ ≠ cycPred C x₁ := fun h => by
          have : cycSucc C x₂ = x₁ := by rw [h, cycSucc_cycPred hCnd (by omega) hx1C]
          exact hnoConsec x₂ hx₂ (this ▸ hx₁)
        -- Neither `cycSucc C x₁` nor `cycSucc C x₂` can lie in `Y` (else the other is in `X`, consecutive!).
        have hs1_notY : cycSucc C x₁ ∉ Y := fun h =>
          hnoConsec x₂ hx₂ (hclosed (cycSucc C x₁) (Finset.mem_insert_of_mem h) (cycSucc C x₂) hab)
        have hs2_notY : cycSucc C x₂ ∉ Y := fun h =>
          hnoConsec x₁ hx₁ (hclosed (cycSucc C x₂) (Finset.mem_insert_of_mem h) (cycSucc C x₁) hab.symm)
        obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, hPint⟩ :=
          path_of_cycle_succ_adj hC hx1C hx2C hx12_ne hx2_ns hx2_np hab
        obtain ⟨z₁, hz₁, hadj₁⟩ := mem_hopX_succ.mp hx₁
        obtain ⟨z₂, hz₂, hadj₂⟩ := mem_hopX_succ.mp hx₂
        have hint_Y : ∀ w ∈ Y, IsIntact C P w := by
          intro w hw
          have hwC : w ∈ C := List.mem_toFinset.mp (hYsub hw)
          exact hPint w hwC
            (fun h => Finset.disjoint_left.mp hdisj hx₁ (h ▸ hw))
            (fun h => Finset.disjoint_left.mp hdisj hx₂ (h ▸ hw))
            (fun h => hs1_notY (h ▸ hw))
            (fun h => hs2_notY (h ▸ hw))
        have hC'_ex := hopping_path_closure hC hvC hnoConsec (K + K) K K rfl
          (by omega) (by omega) P hP2 hPnd hPch (fun x hx => (hPmem x).mp hx)
          z₁ z₂ hz₁ hz₂
          (by rw [hPhead]; exact hadj₁.symm) (by rw [hPlast]; exact hadj₂.symm)
          (fun w hw => hint_Y w (hopY_mono G C v (by omega) hw))
          (fun h => hint_Y z₁ ((Finset.mem_insert.mp hz₁).resolve_left h))
          (fun h => hint_Y z₂ ((Finset.mem_insert.mp hz₂).resolve_left h))
        obtain ⟨C', hC', hC'len, _⟩ := hC'_ex
        have hle := hmax C' hC'
        omega
  have hXplus_card : (insert v (X.image (cycSucc C))).card = X.card + 1 := by
    have hv_not : v ∉ X.image (cycSucc C) := by
      intro hvmem
      obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp hvmem
      exact hvC (hxv ▸ cycSucc_mem (by omega) x)
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have h1 := congrArg (cycPred C) hab
    rw [cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub ha)),
      cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub hb))] at h1
    exact h1
  -- Independence of `insert v (X.image (cycPred C))` by reversing `C`? Or directly via `P*`!
  -- Even simpler: prove `hXminus_ind` directly by observing `cycSucc C.reverse u = cycPred C u`!
  have hXminus_ind : G.IsIndepSet (↑(insert v (X.image (cycPred C))) : Set α) := by
    intro a ha b hb hne hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at ha hb
    rcases ha with hav | ⟨x₁, hx₁, rfl⟩
    · rcases hb with hbv | ⟨x₂, hx₂, rfl⟩
      · exact hne (hav.trans hbv.symm)
      · have hmem : cycPred C x₂ ∈ X := hclosed v (Finset.mem_insert_self v _) _ (hav ▸ hab)
        have h2 : cycSucc C (cycPred C x₂) = x₂ :=
          cycSucc_cycPred hCnd (by omega) (List.mem_toFinset.mp (hXsub hx₂))
        have h2' : cycSucc C (cycPred C x₂) ∈ X := by rw [h2]; exact hx₂
        exact hnoConsec (cycPred C x₂) hmem h2'
    · rcases hb with hbv | ⟨x₂, hx₂, rfl⟩
      · have hmem : cycPred C x₁ ∈ X := hclosed v (Finset.mem_insert_self v _) _ (hbv ▸ hab).symm
        have h1 : cycSucc C (cycPred C x₁) = x₁ :=
          cycSucc_cycPred hCnd (by omega) (List.mem_toFinset.mp (hXsub hx₁))
        have h1' : cycSucc C (cycPred C x₁) ∈ X := by rw [h1]; exact hx₁
        exact hnoConsec (cycPred C x₁) hmem h1'
      · -- `x₁, x₂ ∈ X`, `cycPred C x₁ ~ cycPred C x₂`: use `path_of_cycle_succ_adj` on `C.reverse`!
        have hx1C : x₁ ∈ C := List.mem_toFinset.mp (hXsub hx₁)
        have hx2C : x₂ ∈ C := List.mem_toFinset.mp (hXsub hx₂)
        have hC_rev : IsSimpleCycle G C.reverse := by
          refine ⟨by simpa using hC3, List.nodup_reverse.mpr hCnd, isChain_reverse' hC.2.2.1, ?_⟩
          intro hne'
          have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getLast_reverse, List.head_reverse]
          exact (hC.2.2.2 hCne).symm
        -- Show `cycSucc C.reverse u = cycPred C u` and `cycPred C.reverse u = cycSucc C u` for `u ∈ C`.
        have hrev_nb : ∀ u ∈ C, cycSucc C.reverse u = cycPred C u ∧ cycPred C.reverse u = cycSucc C u := by
          intro u hu
          obtain ⟨L, R, hsplit⟩ := List.append_of_mem hu
          have hsp := cycPred_cycSucc_of_split hCnd (by omega) hsplit
          have hspR := cycPred_cycSucc_of_split (List.nodup_reverse.mpr hCnd) (by simpa using (by omega : 2 ≤ C.length))
            (show C.reverse = R.reverse ++ u :: L.reverse by rw [hsplit]; simp [List.reverse_append])
          constructor
          · by_cases hL : L = []
            · subst hL
              have hRne : R ≠ [] := by
                intro h0; subst h0; have : C.length = 1 := by simp [hsplit]
                omega
              rw [← hspR.2.2.2 (by simp) (List.reverse_ne_nil_iff.mpr hRne), List.head_reverse,
                hsp.2.2.1 rfl hRne]
            · rw [← hspR.2.1 (List.reverse_ne_nil_iff.mpr hL), List.head_reverse, hsp.1 hL]
          · by_cases hR : R = []
            · subst hR
              have hLne : L ≠ [] := by
                intro h0; subst h0; have : C.length = 1 := by simp [hsplit]
                omega
              rw [← hspR.2.2.1 (by simp) (List.reverse_ne_nil_iff.mpr hLne), List.getLast_reverse,
                hsp.2.2.2 rfl hLne]
            · rw [← hspR.1 (List.reverse_ne_nil_iff.mpr hR), List.getLast_reverse, hsp.2.1 hR]
        have hx12_ne : x₁ ≠ x₂ := fun h => hne (congrArg (cycPred C) h)
        have hx2_ns : x₂ ≠ cycSucc C.reverse x₁ := by
          rw [(hrev_nb x₁ hx1C).1]
          intro h
          have : cycSucc C x₂ = x₁ := by rw [h, cycSucc_cycPred hCnd (by omega) hx1C]
          exact hnoConsec x₂ hx₂ (this ▸ hx₁)
        have hx2_np : x₂ ≠ cycPred C.reverse x₁ := by
          rw [(hrev_nb x₁ hx1C).2]
          intro h; exact hnoConsec x₁ hx₁ (h ▸ hx₂)
        have hp1_notY : cycPred C x₁ ∉ Y := fun h => by
          have hm : cycPred C x₂ ∈ X :=
            hclosed (cycPred C x₁) (Finset.mem_insert_of_mem h) (cycPred C x₂) hab
          have h2 : cycSucc C (cycPred C x₂) = x₂ := cycSucc_cycPred hCnd (by omega) hx2C
          have h2' : cycSucc C (cycPred C x₂) ∈ X := by rw [h2]; exact hx₂
          exact hnoConsec (cycPred C x₂) hm h2'
        have hp2_notY : cycPred C x₂ ∉ Y := fun h => by
          have hm : cycPred C x₁ ∈ X :=
            hclosed (cycPred C x₂) (Finset.mem_insert_of_mem h) (cycPred C x₁) hab.symm
          have h1 : cycSucc C (cycPred C x₁) = x₁ := cycSucc_cycPred hCnd (by omega) hx1C
          have h1' : cycSucc C (cycPred C x₁) ∈ X := by rw [h1]; exact hx₁
          exact hnoConsec (cycPred C x₁) hm h1'
        obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, hPint⟩ :=
          path_of_cycle_succ_adj hC_rev (List.mem_reverse.mpr hx1C) (List.mem_reverse.mpr hx2C)
            hx12_ne hx2_ns hx2_np (by rw [(hrev_nb x₁ hx1C).1, (hrev_nb x₂ hx2C).1]; exact hab)
        obtain ⟨z₁, hz₁, hadj₁⟩ := mem_hopX_succ.mp hx₁
        obtain ⟨z₂, hz₂, hadj₂⟩ := mem_hopX_succ.mp hx₂
        have hint_Y : ∀ w ∈ Y, IsIntact C P w := by
          intro w hw
          have hwC : w ∈ C := List.mem_toFinset.mp (hYsub hw)
          have h1 := hPint w (List.mem_reverse.mpr hwC)
            (fun h => Finset.disjoint_left.mp hdisj hx₁ (h ▸ hw))
            (fun h => Finset.disjoint_left.mp hdisj hx₂ (h ▸ hw))
            (fun h => hp1_notY ((hrev_nb x₁ hx1C).1 ▸ h ▸ hw))
            (fun h => hp2_notY ((hrev_nb x₂ hx2C).1 ▸ h ▸ hw))
          obtain ⟨L, R, hL, hR, hPeq, hnb⟩ := h1
          rw [(hrev_nb w hwC).1, (hrev_nb w hwC).2] at hnb
          exact ⟨L, R, hL, hR, hPeq, hnb.symm⟩
        have hC'_ex := hopping_path_closure hC hvC hnoConsec (K + K) K K rfl
          (by omega) (by omega) P hP2 hPnd hPch (fun x hx => List.mem_reverse.mp ((hPmem x).mp hx))
          z₁ z₂ hz₁ hz₂
          (by rw [hPhead]; exact hadj₁.symm) (by rw [hPlast]; exact hadj₂.symm)
          (fun w hw => hint_Y w (hopY_mono G C v (by omega) hw))
          (fun h => hint_Y z₁ ((Finset.mem_insert.mp hz₁).resolve_left h))
          (fun h => hint_Y z₂ ((Finset.mem_insert.mp hz₂).resolve_left h))
        obtain ⟨C', hC', hC'len, _⟩ := hC'_ex
        have hle := hmax C' hC'
        simp only [List.length_reverse] at hPlen
        omega
  have hXminus_card : (insert v (X.image (cycPred C))).card = X.card + 1 := by
    have hv_not : v ∉ X.image (cycPred C) := by
      intro hvmem
      obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp hvmem
      exact hvC (hxv ▸ cycPred_mem (by omega) x)
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have h1 := congrArg (cycSucc C) hab
    rw [cycSucc_cycPred hCnd (by omega) (List.mem_toFinset.mp (hXsub ha)),
      cycSucc_cycPred hCnd (by omega) (List.mem_toFinset.mp (hXsub hb))] at h1
    exact h1
  exact ⟨hXsub, hYsub, hclosed, hnoConsec, hdisj, hYind,
    ⟨hXplus_ind, hXplus_card⟩, ⟨hXminus_ind, hXminus_card⟩⟩

/-! ### `1`-Toughness Corollary of Woodall's Hopping Lemma -/

/-- **Woodall's `1`-Toughness Corollary**:
Under the hypotheses of `woodall_hopping_lemma`, if `G` is `1`-tough (`c(G - S) ≤ |S|` for every
nonempty `S`) and `X` is nonempty, then `Y.card + 2 ≤ X.card` (equivalently, `C - X` contains at
least two segments of size `≥ 2`). -/
theorem woodall_hopping_one_tough
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {C : List α} (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List α, IsSimpleCycle G C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List α, IsSimpleCycle G C' → C'.length = C.length →
      Nat.card (G.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (G.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent)
    {v : α} (hvC : v ∉ C) (hvisol : ∀ w, G.Adj v w → w ∈ C)
    (htough : ∀ S : Finset α, S.Nonempty →
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card)
    (hXne : (hopX G C v (C.length + 1)).Nonempty) :
    (hopY G C v C.length).card + 2 ≤ (hopX G C v (C.length + 1)).card := by
  classical
  set K := C.length
  set Y := hopY G C v K
  set X := hopX G C v (K + 1)
  obtain ⟨hXsub, hYsub, hclosed, hnoConsec, hdisj, _, _, _⟩ :=
    woodall_hopping_lemma G hC hmax hminComp hvC hvisol
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  -- Every vertex of `insert v Y` is an isolated vertex of `G - X`, giving `|Y| + 1` distinct components!
  have hv_notX : v ∉ X := fun h => hvC (List.mem_toFinset.mp (hXsub h))
  have hv_notY : v ∉ Y := fun h => hvC (List.mem_toFinset.mp (hYsub h))
  have hnotX : ∀ u ∈ insert v Y, u ∉ X := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huY
    · exact hv_notX
    · exact Finset.disjoint_right.mp hdisj huY
  have hisol_Y : ∀ u ∈ insert v Y, ∀ w, G.Adj u w → w ∈ X := hclosed
  have : Finite (G.induce ((X : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (G.induce ((X : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  let : Fintype (G.induce ((X : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  -- Any two distinct vertices where the first is in `insert v Y` lie in DIFFERENT components of `G - X`.
  have hcomp_ne : ∀ (u : α) (hu : u ∈ insert v Y) (w : α) (hw : w ∉ X),
      u ≠ w →
      (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨u, hnotX u hu⟩ ≠
        (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨w, hw⟩ := by
    intro u hu w hw huw heq
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases p with
    | nil => exact huw rfl
    | @cons x y z hxy _ =>
      exact y.2 (hisol_Y u hu y.1 hxy)
  have htoughX : Nat.card (G.induce ((X : Set α)ᶜ)).ConnectedComponent ≤ X.card := htough X hXne
  rw [Nat.card_eq_fintype_card] at htoughX
  -- First show `C.toFinset \ (X ∪ Y)` is nonempty! Otherwise `Y = X.image (cycSucc C)`, giving `|Y| = |X|`,
  -- so `insert v Y` gives `|X| + 1` components in `G - X`, contradicting `htoughX`!
  have hrem_ne : (C.toFinset \ (X ∪ Y)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    -- Then `X.image (cycSucc C) ⊆ Y` (since `cycSucc C x ∉ X` by `hnoConsec`)!
    have hsubY : X.image (cycSucc C) ⊆ Y := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hzC : cycSucc C x ∈ C.toFinset := List.mem_toFinset.mpr (cycSucc_mem (by omega) x)
      rcases Finset.mem_union.mp (hemp hzC) with hX | hY
      · exact (hnoConsec x hx hX).elim
      · exact hY
    have hXleY : X.card ≤ Y.card := by
      have hinj : (X.image (cycSucc C)).card = X.card := by
        refine Finset.card_image_of_injOn (fun a ha b hb hab => ?_)
        have := congrArg (cycPred C) hab
        rwa [cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub ha)),
          cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub hb))] at this
      rw [← hinj]; exact Finset.card_le_card hsubY
    -- Inject `insert v Y` into components of `G - X`!
    let f : ↥(insert v Y) → (G.induce ((X : Set α)ᶜ)).ConnectedComponent :=
      fun u => (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨u.1, hnotX u.1 u.2⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact hcomp_ne a.1 a.2 b.1 (hnotX b.1 b.2) (fun h => hne (Subtype.ext h)) hab
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hv_notY] at hle
    omega
  obtain ⟨r, hr⟩ := hrem_ne
  have hrC : r ∈ C.toFinset := (Finset.mem_sdiff.mp hr).1
  have hr_notXY : r ∉ X ∪ Y := (Finset.mem_sdiff.mp hr).2
  have hr_notX : r ∉ X := fun h => hr_notXY (Finset.mem_union_left Y h)
  have hr_notY : r ∉ Y := fun h => hr_notXY (Finset.mem_union_right X h)
  have hr_nev : r ≠ v := fun h => hvC (List.mem_toFinset.mp (h ▸ hrC))
  have hr_notvY : r ∉ insert v Y := by simp [hr_nev, hr_notY]
  -- Inject `insert r (insert v Y)` into components of `G - X`!
  have hnotX' : ∀ u ∈ insert r (insert v Y), u ∉ X := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hr_notX
    · exact hnotX u hu'
  let f : ↥(insert r (insert v Y)) → (G.induce ((X : Set α)ᶜ)).ConnectedComponent :=
    fun u => (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨u.1, hnotX' u.1 u.2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hab_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases Finset.mem_insert.mp a.2 with ha_r | ha_vY
    · rcases Finset.mem_insert.mp b.2 with hb_r | hb_vY
      · exact hab_ne (ha_r.trans hb_r.symm)
      · exact hcomp_ne b.1 hb_vY a.1 (hnotX' a.1 a.2) hab_ne.symm hab.symm
    · exact hcomp_ne a.1 ha_vY b.1 (hnotX' b.1 b.2) hab_ne hab
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Finset.card_insert_of_notMem hr_notvY,
    Finset.card_insert_of_notMem hv_notY] at hle
  omega

end WOW199

