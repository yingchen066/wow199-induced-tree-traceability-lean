/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.UniversalToughness

/-!
# All-`κ` Resolutions of WOWII Conjecture 199 for Interval Graphs, Cographs (`P₄`-Free), and Complete Multipartite Graphs

This file proves three complete all-`κ` (`κ(G) ≥ 1`) resolutions of Written on the Wall II
Conjecture 199 for major non-split graph classes (both chordal of arbitrary diameter and
non-chordal):

1. **Interval Graphs (Keil 1985 / Hung–Chang 2011, All `κ ≥ 1`)**:
   - `IsIntervalRep`: exact closed-interval intersection representation over an arbitrary
     `LinearOrder L`.
   - `interval_scattering_le_one_traceable`: every finite interval graph satisfying
     `c(G - S) ≤ |S| + 1` for all `S ⊆ V(G)` has a Hamiltonian path — proved constructively via
     Keil's greedy minimum-right-endpoint path and a one-pass backward-closure separator `S`
     with `0 ∉ S`, `last ∉ S`, and no two consecutive vertices in `S`, witnessing
     `c(G - S) ≥ |S| + 2`.
   - `interval_wow199_complete`: **Complete All-`κ` Interval-Graph Resolution** of WOWII #199
     (every connected interval graph with `tree(G) - 2 ≤ κ(G)` is traceable across all `κ ≥ 1`).

2. **Cographs / `P₄`-Free Graphs & Complete Multipartite Graphs (Seinsche 1974 + Jung 1978, All `κ ≥ 1`)**:
   - `IsP4Free` and `isP4Free_compl_iff`: self-complementarity of `P₄`-freeness.
   - `p4Free_disconnected_or_compl_disconnected`: Seinsche's cotree decomposition theorem.
   - `cograph_pathCover_of_scattering`: Jung's exact path-cover / scattering duality for all
     `P₄`-free graphs (`∀ S, c(G - S) ≤ |S| + p → ∃` path cover of size `≤ p`).
   - `cograph_scattering_le_one_traceable` & `cograph_wow199_complete`: **Complete All-`κ`
     Cograph (`P₄`-Free) Resolution** of WOWII #199.
   - `completeMultipartite_wow199_complete`: **Complete All-`κ` Complete-Multipartite Resolution**
     of WOWII #199.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Part 1: Interval Graphs (All `κ ≥ 1`) -/

section IntervalGraphs

/-- `G` is represented as the intersection graph of closed intervals `[l v, r v]` in a linear
order `L`. -/
def IsIntervalRep {α L : Type*} [LinearOrder L] (G : SimpleGraph α) (l r : α → L) : Prop :=
  (∀ v : α, l v ≤ r v) ∧ ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u

/-- Helper: existence of a minimum-`r` element in a nonempty `Finset`. -/
private lemma exists_min_r {α L : Type*} [LinearOrder L]
    (s : Finset α) (hs : s.Nonempty) (r : α → L) :
    ∃ v ∈ s, ∀ u ∈ s, r v ≤ r u := by
  classical
  induction s using Finset.induction with
  | empty => cases hs with | intro _ h => simp at h
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨v, hv, hmin⟩ := ih ht
      by_cases har : r a ≤ r v
      · refine ⟨a, Finset.mem_insert_self _ _, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hut
        · exact le_rfl
        · exact le_trans har (hmin u hut)
      · push Not at har
        refine ⟨v, Finset.mem_insert_of_mem hv, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hut
        · exact le_of_lt har
        · exact hmin u hut
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun u hu => by
        rw [Finset.mem_singleton.mp hu]⟩

/-- Keil's greedy path specification: a `Nodup` adjacency chain starting at a global minimum of `r`,
always stepping to an unvisited neighbor minimizing `r`, and maximal (stuck at the last vertex). -/
private structure KeilPath {α L : Type*} [LinearOrder L] (G : SimpleGraph α) (r : α → L) where
  list : List α
  nonempty : list ≠ []
  nodup : list.Nodup
  chain : list.IsChain G.Adj
  start_min : ∀ v : α, r (list[0]'(List.length_pos_iff.mpr nonempty)) ≤ r v
  step_min : ∀ (i : ℕ) (hi : i + 1 < list.length) (w : α),
    (∀ t (ht : t ≤ i), list[t]'(by omega) ≠ w) →
    G.Adj (list[i]'(by omega)) w →
    r (list[i + 1]'hi) ≤ r w
  stuck : ∀ w : α, w ∉ list →
    ¬ G.Adj (list[list.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr nonempty) Nat.zero_lt_one)) w

/-- Construct a `KeilPath` on any finite nonempty graph by greedy extension. -/
private lemma exists_keilPath {α L : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [LinearOrder L] (G : SimpleGraph α) (r : α → L) :
    Nonempty (KeilPath G r) := by
  classical
  -- Helper: extend any partial greedy prefix to a stuck `KeilPath` by induction on remaining count.
  suffices h : ∀ (rem : ℕ) (P : List α),
      Fintype.card α - P.length ≤ rem →
      (hne : P ≠ []) →
      P.Nodup →
      P.IsChain G.Adj →
      (∀ v : α, r (P[0]'(List.length_pos_iff.mpr hne)) ≤ r v) →
      (∀ (i : ℕ) (hi : i + 1 < P.length) (w : α),
        (∀ t (ht : t ≤ i), P[t]'(by omega) ≠ w) →
        G.Adj (P[i]'(by omega)) w →
        r (P[i + 1]'hi) ≤ r w) →
      Nonempty (KeilPath G r) by
    obtain ⟨v₀, _, hv₀⟩ := exists_min_r Finset.univ Finset.univ_nonempty r
    exact h (Fintype.card α) [v₀] (by simp) (by simp) (by simp) (by simp)
      (fun v => hv₀ v (Finset.mem_univ v)) (fun i hi => by simp at hi)
  intro rem
  induction rem with
  | zero =>
    intro P hrem hne hnd hch hstart hstep
    have hlen : P.length = Fintype.card α := by
      have hle : P.length ≤ Fintype.card α := by
        simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ P.toFinset
      omega
    have hcov : ∀ w : α, w ∈ P := by
      intro w
      have hsub : P.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [List.toFinset_card_of_nodup hnd, hlen])
      have : w ∈ P.toFinset := by rw [hsub]; exact Finset.mem_univ w
      exact List.mem_toFinset.mp this
    exact ⟨⟨P, hne, hnd, hch, hstart, hstep, fun w hw => (hw (hcov w)).elim⟩⟩
  | succ rem ih =>
    intro P hrem hne hnd hch hstart hstep
    set lastIdx : ℕ := P.length - 1
    have hlast_lt : lastIdx < P.length :=
      Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one
    let lastV : α := P[lastIdx]'hlast_lt
    let cands : Finset α := Finset.univ.filter (fun w => w ∉ P ∧ G.Adj lastV w)
    by_cases hc : cands.Nonempty
    · obtain ⟨nxt, hnxt_mem, hnxt_min⟩ := exists_min_r cands hc r
      have hnxt_notP : nxt ∉ P := (Finset.mem_filter.mp hnxt_mem).2.1
      have hnxt_adj : G.Adj lastV nxt := (Finset.mem_filter.mp hnxt_mem).2.2
      let P' := P ++ [nxt]
      have hP'ne : P' ≠ [] := by simp [P']
      have hP'nd : P'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton nxt,
        fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab
          exact hnxt_notP (hab ▸ ha)⟩
      have hP'ch : P'.IsChain G.Adj := by
        have hgl : P.getLast hne = lastV := by
          rw [List.getLast_eq_getElem]
        exact List.isChain_append.mpr ⟨hch, List.isChain_singleton nxt, fun x hx y hy => by
          have hx' : x = lastV := by
            rw [List.getLast?_eq_some_getLast hne] at hx
            exact (Option.some.inj hx).symm.trans hgl
          have hy' : y = nxt := by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            exact hy.symm
          subst hx'; subst hy'; exact hnxt_adj⟩
      have hP'start : ∀ v : α, r (P'[0]'(List.length_pos_iff.mpr hP'ne)) ≤ r v := by
        intro v
        have h0 : P'[0]'(List.length_pos_iff.mpr hP'ne) = P[0]'(List.length_pos_iff.mpr hne) :=
          List.getElem_append_left (List.length_pos_iff.mpr hne)
        rw [h0]; exact hstart v
      have hP'step : ∀ (i : ℕ) (hi : i + 1 < P'.length) (w : α),
          (∀ t (ht : t ≤ i), P'[t]'(by omega) ≠ w) →
          G.Adj (P'[i]'(by omega)) w →
          r (P'[i + 1]'hi) ≤ r w := by
        intro i hi w hprev hadj
        have hP'len : P'.length = P.length + 1 := by simp [P']
        by_cases hilt : i + 1 < P.length
        · have hi_eq : P'[i]'(by omega) = P[i]'(by omega) := List.getElem_append_left (by omega)
          have hi1_eq : P'[i + 1]'hi = P[i + 1]'hilt := List.getElem_append_left hilt
          rw [hi1_eq]
          rw [hi_eq] at hadj
          exact hstep i hilt w (fun t ht => by
            have := hprev t ht
            rwa [List.getElem_append_left (by omega)] at this) hadj
        · have hieq : i = lastIdx := by omega
          have hi_eq : P'[i]'(by omega) = lastV := by
            have h1 : P'[i]'(by omega) = P[i]'(by omega) := List.getElem_append_left (by omega)
            rw [h1]; congr 1
          have hi1_eq : P'[i + 1]'hi = nxt := by
            have h1 : i + 1 = P.length := by omega
            simp [P', h1]
          rw [hi1_eq]
          rw [hi_eq] at hadj
          have hw_notP : w ∉ P := by
            intro hwP
            obtain ⟨t, ht, htw⟩ := List.getElem_of_mem hwP
            have htle : t ≤ i := by omega
            have := hprev t htle
            rw [List.getElem_append_left (by omega)] at this
            exact this htw
          exact hnxt_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_notP, hadj⟩)
      exact ih P' (by simp [P']; omega) hP'ne hP'nd hP'ch hP'start hP'step
    · refine ⟨⟨P, hne, hnd, hch, hstart, hstep, fun w hw hadj => ?_⟩⟩
      exact hc ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hadj⟩⟩

/-- Every step of `KeilPath` is an edge of `G`. -/
private lemma keilPath_step_adj {α L : Type*} [LinearOrder L]
    {G : SimpleGraph α} {r : α → L} (K : KeilPath G r)
    (i : ℕ) (hi : i + 1 < K.list.length) :
    G.Adj (K.list[i]'(by omega)) (K.list[i + 1]'hi) :=
  List.isChain_iff_getElem.mp K.chain i hi

/-- Injectivity of `K.list` indexing. -/
private lemma keil_idx_inj {α L : Type*} [LinearOrder L]
    {G : SimpleGraph α} {r : α → L} (K : KeilPath G r)
    {i j : ℕ} (hi : i < K.list.length) (hj : j < K.list.length)
    (heq : K.list[i]'hi = K.list[j]'hj) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp K.nodup
  exact congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-- Lemma 1 (No Left-Stuck Vertex): Along Keil's greedy path, for all `a < b`, `l P[a] ≤ r P[b]`. -/
private lemma keil_left_le_right {α L : Type*} [LinearOrder L]
    {G : SimpleGraph α} {l r : α → L} (hrep : IsIntervalRep G l r) (K : KeilPath G r)
    {a b : ℕ} (hab : a < b) (hb : b < K.list.length) :
    l (K.list[a]'(by omega)) ≤ r (K.list[b]'hb) := by
  by_contra hlt
  push Not at hlt
  -- Find the smallest `q ≤ a` with `r P[b] < l P[q]`.
  have hex : ∃ q, ∃ hq : q ≤ a, r (K.list[b]'hb) < l (K.list[q]'(by omega)) := ⟨a, le_rfl, hlt⟩
  let q := Nat.find hex
  obtain ⟨hqa, hq_lt⟩ := Nat.find_spec hex
  have hq_pos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    have h0 : r (K.list[0]'(by omega)) ≤ r (K.list[b]'hb) := K.start_min _
    have hl0 : l (K.list[0]'(by omega)) ≤ r (K.list[0]'(by omega)) := hrep.1 _
    have hkeq : K.list[q]'(by omega) = K.list[0]'(by omega) := by congr 1
    have : r (K.list[b]'hb) < l (K.list[0]'(by omega)) := hkeq ▸ hq_lt
    exact not_lt_of_ge (le_trans hl0 h0) this
  have hprev_le : l (K.list[q - 1]'(by omega)) ≤ r (K.list[b]'hb) := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (by omega : q - 1 < q) ⟨by omega, hgt⟩
  have hadj_q : G.Adj (K.list[q - 1]'(by omega)) (K.list[q]'(by omega)) := by
    have := keilPath_step_adj K (q - 1) (by omega)
    simpa [Nat.sub_add_cancel hq_pos] using this
  have hq_le_rprev : l (K.list[q]'(by omega)) ≤ r (K.list[q - 1]'(by omega)) :=
    ((hrep.2 _ _).mp hadj_q).2.2
  have hne_prev_b : K.list[q - 1]'(by omega) ≠ K.list[b]'hb := fun heq => by
    have := keil_idx_inj K (by omega) hb heq; omega
  have hadj_prev_b : G.Adj (K.list[q - 1]'(by omega)) (K.list[b]'hb) :=
    (hrep.2 _ _).mpr ⟨hne_prev_b, hprev_le,
      le_trans (hrep.1 _) (le_of_lt (lt_of_lt_of_le hq_lt hq_le_rprev))⟩
  have hgreed : r (K.list[q]'(by omega)) ≤ r (K.list[b]'hb) := by
    have := K.step_min (q - 1) (by omega) (K.list[b]'hb) (fun t ht heq => by
      have := keil_idx_inj K (by omega) hb heq; omega) hadj_prev_b
    simpa [Nat.sub_add_cancel hq_pos] using this
  exact not_lt_of_ge (le_trans (hrep.1 _) hgreed) hq_lt

/-- Corollary of Lemma 1: Any right-endpoint drop `r P[b] < r P[a]` (`a < b`) forces
`r P[a + 1] ≤ r P[b]`. -/
private lemma keil_drop_le {α L : Type*} [LinearOrder L]
    {G : SimpleGraph α} {l r : α → L} (hrep : IsIntervalRep G l r) (K : KeilPath G r)
    {a b : ℕ} (hab : a < b) (hb : b < K.list.length)
    (hdrop : r (K.list[b]'hb) < r (K.list[a]'(by omega))) :
    r (K.list[a + 1]'(by omega)) ≤ r (K.list[b]'hb) := by
  have hne : K.list[a]'(by omega) ≠ K.list[b]'hb := fun heq => by
    have := keil_idx_inj K (by omega) hb heq; omega
  have hadj : G.Adj (K.list[a]'(by omega)) (K.list[b]'hb) :=
    (hrep.2 _ _).mpr ⟨hne, keil_left_le_right hrep K hab hb, le_trans (hrep.1 _) (le_of_lt hdrop)⟩
  exact K.step_min a (by omega) (K.list[b]'hb) (fun t ht heq => by
    have := keil_idx_inj K (by omega) hb heq; omega) hadj

/-- One-pass backward recursion constructing the separator index set `S_idx` on `Fin K.list.length`:
at step `d`, we decide index `i = K.list.length - 1 - d` using only already-decided indices `> i`. -/
private noncomputable def keilSepAux {α L : Type*} [Fintype α] [DecidableEq α] [LinearOrder L]
    (G : SimpleGraph α) (r : α → L) (K : KeilPath G r) : ℕ → Finset (Fin K.list.length)
  | 0 => ∅
  | d + 1 => by
    classical
    let prev := keilSepAux G r K d
    exact if hd : d < K.list.length then
      let idx : Fin K.list.length := ⟨K.list.length - 1 - d, by omega⟩
      if (∃ u : α, u ∉ K.list ∧ G.Adj (K.list[idx.1]'idx.2) u) ∨
         (∃ m ∈ prev, ∃ j : Fin K.list.length,
            idx.1 < m.1 ∧ m.1 < j.1 ∧ j ∉ prev ∧
            G.Adj (K.list[idx.1]'idx.2) (K.list[j.1]'j.2))
      then insert idx prev
      else prev
    else prev

private lemma keilSepAux_mem_gt {α L : Type*} [Fintype α] [DecidableEq α] [LinearOrder L]
    (G : SimpleGraph α) (r : α → L) (K : KeilPath G r) :
    ∀ d (x : Fin K.list.length), x ∈ keilSepAux G r K d → K.list.length ≤ x.1 + d := by
  intro d
  induction d with
  | zero => intro x hx; simp [keilSepAux] at hx
  | succ d ih =>
    intro x hx
    unfold keilSepAux at hx
    dsimp only at hx
    split_ifs at hx with hd hcond
    · rcases Finset.mem_insert.mp hx with rfl | hprev
      · simp; omega
      · have := ih x hprev; omega
    · have := ih x hx; omega
    · have := ih x hx; omega

private lemma keilSepAux_stable {α L : Type*} [Fintype α] [DecidableEq α] [LinearOrder L]
    (G : SimpleGraph α) (r : α → L) (K : KeilPath G r) :
    ∀ d d' (x : Fin K.list.length), d ≤ d' → K.list.length ≤ x.1 + d →
      (x ∈ keilSepAux G r K d' ↔ x ∈ keilSepAux G r K d) := by
  intro d d'
  induction d' with
  | zero =>
    intro x hle _
    have : d = 0 := by omega
    subst this; rfl
  | succ d' ih =>
    intro x hle hx
    by_cases heq : d = d' + 1
    · subst heq; rfl
    · have hle' : d ≤ d' := by omega
      rw [← ih x hle' hx]
      conv_lhs => unfold keilSepAux
      dsimp only
      split_ifs with hd hcond
      · have hne : x ≠ ⟨K.list.length - 1 - d', by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact Finset.mem_insert.trans (by simp [hne])
      · rfl
      · rfl

/-- Exact fixed-point characterization of `S_idx := keilSepAux G r K K.list.length`. -/
private lemma mem_keilSep_iff {α L : Type*} [Fintype α] [DecidableEq α] [LinearOrder L]
    (G : SimpleGraph α) (r : α → L) (K : KeilPath G r) (i : Fin K.list.length) :
    let S := keilSepAux G r K K.list.length
    i ∈ S ↔
      (∃ u : α, u ∉ K.list ∧ G.Adj (K.list[i.1]'i.2) u) ∨
      (∃ m ∈ S, ∃ j : Fin K.list.length,
        i.1 < m.1 ∧ m.1 < j.1 ∧ j ∉ S ∧ G.Adj (K.list[i.1]'i.2) (K.list[j.1]'j.2)) := by
  dsimp only
  set S := keilSepAux G r K K.list.length
  set d := K.list.length - 1 - i.1
  have hd : d < K.list.length := by omega
  have hid : K.list.length - 1 - d = i.1 := by omega
  have hstab_i : i ∈ S ↔ i ∈ keilSepAux G r K (d + 1) :=
    keilSepAux_stable G r K (d + 1) K.list.length i (by omega) (by omega)
  rw [hstab_i]
  conv_lhs => unfold keilSepAux
  dsimp only
  simp only [hd, ↓reduceDIte]
  have hidx_eq : (⟨K.list.length - 1 - d, by omega⟩ : Fin K.list.length) = i :=
    Fin.ext hid
  have hnot_prev : i ∉ keilSepAux G r K d := by
    intro hmem
    have := keilSepAux_mem_gt G r K d i hmem
    omega
  have hcond_iff :
      ((∃ u : α, u ∉ K.list ∧ G.Adj (K.list[K.list.length - 1 - d]'(by omega)) u) ∨
       (∃ m ∈ keilSepAux G r K d, ∃ j : Fin K.list.length,
          K.list.length - 1 - d < m.1 ∧ m.1 < j.1 ∧ j ∉ keilSepAux G r K d ∧
          G.Adj (K.list[K.list.length - 1 - d]'(by omega)) (K.list[j.1]'j.2))) ↔
      ((∃ u : α, u ∉ K.list ∧ G.Adj (K.list[i.1]'i.2) u) ∨
       (∃ m ∈ S, ∃ j : Fin K.list.length,
          i.1 < m.1 ∧ m.1 < j.1 ∧ j ∉ S ∧ G.Adj (K.list[i.1]'i.2) (K.list[j.1]'j.2))) := by
    simp only [hid]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨m, hm, j, him, hmj, hj, hadj⟩
      have hmS : m ∈ S := (keilSepAux_stable G r K d K.list.length m (by omega) (by omega)).mpr hm
      have hjS : j ∉ S := fun h => hj ((keilSepAux_stable G r K d K.list.length j (by omega)
        (by omega)).mp h)
      exact ⟨m, hmS, j, him, hmj, hjS, hadj⟩
    · rintro ⟨m, hmS, j, him, hmj, hjS, hadj⟩
      have hm : m ∈ keilSepAux G r K d :=
        (keilSepAux_stable G r K d K.list.length m (by omega) (by omega)).mp hmS
      have hj : j ∉ keilSepAux G r K d := fun h =>
        hjS ((keilSepAux_stable G r K d K.list.length j (by omega) (by omega)).mpr h)
      exact ⟨m, hm, j, him, hmj, hj, hadj⟩
  split_ifs with hcond
  · rw [hidx_eq, Finset.mem_insert]
    exact ⟨fun _ => hcond_iff.mp hcond, fun _ => Or.inl rfl⟩
  · exact ⟨fun h => (hnot_prev h).elim, fun h => (hcond (hcond_iff.mpr h)).elim⟩

/-- **INTERVAL-GRAPH SCATTERING-1 TRACEABILITY (Keil 1985 / Hung–Chang 2011)**:
Every finite interval graph satisfying `c(G - S) ≤ |S| + 1` for all `S ⊆ V(G)` has a
Hamiltonian path! -/
theorem interval_scattering_le_one_traceable {α L : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [LinearOrder L]
    (G : SimpleGraph α) (l r : α → L) (hrep : IsIntervalRep G l r)
    (hsc : ∀ S : Finset α, Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨K⟩ := exists_keilPath G r
  by_cases hcov : ∀ v : α, v ∈ K.list
  · exact hasHamiltonianPath_of_chain K.list K.nodup K.chain hcov
  · exfalso
    push Not at hcov
    obtain ⟨u₀, hu₀⟩ := hcov
    set S_idx : Finset (Fin K.list.length) := keilSepAux G r K K.list.length
    have hS_iff : ∀ i : Fin K.list.length, i ∈ S_idx ↔
        (∃ u : α, u ∉ K.list ∧ G.Adj (K.list[i.1]'i.2) u) ∨
        (∃ m ∈ S_idx, ∃ j : Fin K.list.length,
          i.1 < m.1 ∧ m.1 < j.1 ∧ j ∉ S_idx ∧ G.Adj (K.list[i.1]'i.2) (K.list[j.1]'j.2)) :=
      fun i => mem_keilSep_iff G r K i
    have hlen_pos : 0 < K.list.length := List.length_pos_iff.mpr K.nonempty
    -- Property 1: The last vertex `K.list.length - 1` is NOT in `S_idx`.
    have hlast_notS : (⟨K.list.length - 1, by omega⟩ : Fin K.list.length) ∉ S_idx := by
      intro hmem
      rcases (hS_iff _).mp hmem with ⟨u, hu, hadj⟩ | ⟨m, _, j, him, hmj, _, _⟩
      · exact K.stuck u hu hadj
      · have := j.2; dsimp at him; omega
    -- Property 2: No two consecutive indices lie in `S_idx` (`i ∈ S_idx → i + 1 ∉ S_idx`).
    have hno_consec : ∀ (d : ℕ) (i : Fin K.list.length),
        K.list.length - 1 - i.1 ≤ d → i ∈ S_idx →
        ∀ (hi1 : i.1 + 1 < K.list.length), (⟨i.1 + 1, hi1⟩ : Fin K.list.length) ∉ S_idx := by
      intro d
      induction d with
      | zero =>
        intro i hd hiS hi1
        omega
      | succ d ih =>
        intro i hd hiS hi1 hi1S
        -- By IH on `i + 1`, `i + 2 < K.list.length` and `i + 2 ∉ S_idx`.
        have hi2_lt : i.1 + 2 < K.list.length := by
          by_contra hge
          have heq : (⟨i.1 + 1, hi1⟩ : Fin K.list.length) = ⟨K.list.length - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact hlast_notS (heq ▸ hi1S)
        have hi2_notS : (⟨i.1 + 2, hi2_lt⟩ : Fin K.list.length) ∉ S_idx :=
          ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega) hi1S hi2_lt
        -- Extract witness `w₂` of `i + 1 ∈ S_idx` and `w₁` of `i ∈ S_idx`.
        have hw₂_ex : ∃ w₂ : α,
            ((w₂ ∉ K.list) ∨ (∃ m₂ ∈ S_idx, ∃ j₂ : Fin K.list.length,
              i.1 + 1 < m₂.1 ∧ m₂.1 < j₂.1 ∧ j₂ ∉ S_idx ∧ w₂ = K.list[j₂.1]'j₂.2)) ∧
            G.Adj (K.list[i.1 + 1]'hi1) w₂ := by
          rcases (hS_iff ⟨i.1 + 1, hi1⟩).mp hi1S with ⟨u, hu, hadj⟩ | ⟨m₂, hm₂, j₂, h1, h2, hj₂, hadj⟩
          · exact ⟨u, Or.inl hu, hadj⟩
          · exact ⟨K.list[j₂.1]'j₂.2, Or.inr ⟨m₂, hm₂, j₂, h1, h2, hj₂, rfl⟩, hadj⟩
        obtain ⟨w₂, hw₂_kind, hadj_i1_w2⟩ := hw₂_ex
        -- Show `w₂` is unvisited at step `i + 1` and `K[i+2] ≁ w₂` and `K[i+2] ≠ w₂`.
        have hw₂_unvis : ∀ t (ht : t ≤ i.1 + 1), K.list[t]'(by omega) ≠ w₂ := by
          intro t ht heq
          rcases hw₂_kind with hu | ⟨m₂, _, j₂, h1, h2, _, rfl⟩
          · exact hu (heq ▸ List.getElem_mem _)
          · have := keil_idx_inj K (by omega) j₂.2 heq; omega
        have hi2_nadj_w2 : ¬ G.Adj (K.list[i.1 + 2]'hi2_lt) w₂ := by
          intro hadj
          apply hi2_notS
          rw [hS_iff]
          rcases hw₂_kind with hu | ⟨m₂, hm₂, j₂, h1, h2, hj₂, rfl⟩
          · exact Or.inl ⟨w₂, hu, hadj⟩
          · have hm₂_gt : i.1 + 2 < m₂.1 := by
              by_contra hle
              have heq : m₂ = ⟨i.1 + 2, hi2_lt⟩ := Fin.ext (by dsimp; omega)
              exact hi2_notS (heq ▸ hm₂)
            exact Or.inr ⟨m₂, hm₂, j₂, hm₂_gt, h2, hj₂, hadj⟩
        have hi2_ne_w2 : K.list[i.1 + 2]'hi2_lt ≠ w₂ := by
          intro heq
          rcases hw₂_kind with hu | ⟨m₂, hm₂, j₂, h1, h2, _, rfl⟩
          · exact hu (heq ▸ List.getElem_mem _)
          · have := keil_idx_inj K hi2_lt j₂.2 heq
            omega
        have hr_i2_le_w2 : r (K.list[i.1 + 2]'hi2_lt) ≤ r w₂ :=
          K.step_min (i.1 + 1) hi2_lt w₂ hw₂_unvis hadj_i1_w2
        have hr_i2_lt_lw2 : r (K.list[i.1 + 2]'hi2_lt) < l w₂ := by
          by_contra hge
          push Not at hge
          exact hi2_nadj_w2 ((hrep.2 _ _).mpr ⟨hi2_ne_w2, le_trans (hrep.1 _) hr_i2_le_w2, hge⟩)
        have hlw2_le_ri1 : l w₂ ≤ r (K.list[i.1 + 1]'hi1) :=
          ((hrep.2 _ _).mp hadj_i1_w2).2.2
        have hr_i2_lt_ri1 : r (K.list[i.1 + 2]'hi2_lt) < r (K.list[i.1 + 1]'hi1) :=
          lt_of_lt_of_le hr_i2_lt_lw2 hlw2_le_ri1
        -- Key consequence of Corollary of Lemma 1: `r K[i] ≤ r K[i+2]`.
        have hr_i_le_ri2 : r (K.list[i.1]'i.2) ≤ r (K.list[i.1 + 2]'hi2_lt) := by
          by_contra hgt
          push Not at hgt
          have := keil_drop_le hrep K (a := i.1) (b := i.1 + 2) (by omega) hi2_lt hgt
          exact not_lt_of_ge this hr_i2_lt_ri1
        -- Now extract witness `w₁` of `i ∈ S_idx`.
        have hw₁_ex : ∃ w₁ : α,
            ((w₁ ∉ K.list) ∨ (∃ m₁ ∈ S_idx, ∃ j₁ : Fin K.list.length,
              i.1 < m₁.1 ∧ m₁.1 < j₁.1 ∧ j₁ ∉ S_idx ∧ w₁ = K.list[j₁.1]'j₁.2)) ∧
            G.Adj (K.list[i.1]'i.2) w₁ := by
          rcases (hS_iff i).mp hiS with ⟨u, hu, hadj⟩ | ⟨m₁, hm₁, j₁, h1, h2, hj₁, hadj⟩
          · exact ⟨u, Or.inl hu, hadj⟩
          · exact ⟨K.list[j₁.1]'j₁.2, Or.inr ⟨m₁, hm₁, j₁, h1, h2, hj₁, rfl⟩, hadj⟩
        obtain ⟨w₁, hw₁_kind, hadj_i_w1⟩ := hw₁_ex
        have hw₁_unvis : ∀ t (ht : t ≤ i.1), K.list[t]'(by omega) ≠ w₁ := by
          intro t ht heq
          rcases hw₁_kind with hu | ⟨m₁, _, j₁, h1, h2, _, rfl⟩
          · exact hu (heq ▸ List.getElem_mem _)
          · have := keil_idx_inj K (by omega) j₁.2 heq; omega
        have hr_i1_le_w1 : r (K.list[i.1 + 1]'hi1) ≤ r w₁ :=
          K.step_min i.1 hi1 w₁ hw₁_unvis hadj_i_w1
        have hr_i2_lt_rw1 : r (K.list[i.1 + 2]'hi2_lt) < r w₁ :=
          lt_of_lt_of_le hr_i2_lt_ri1 hr_i1_le_w1
        have hlw1_le_ri : l w₁ ≤ r (K.list[i.1]'i.2) := ((hrep.2 _ _).mp hadj_i_w1).2.2
        -- Therefore `K[i+2] ~ w₁`!
        have hadj_i2_w1 : G.Adj (K.list[i.1 + 2]'hi2_lt) w₁ :=
          (hrep.2 _ _).mpr ⟨fun heq => ne_of_lt hr_i2_lt_rw1 (congrArg r heq),
            le_trans (hrep.1 _) (le_of_lt hr_i2_lt_rw1),
            le_trans hlw1_le_ri hr_i_le_ri2⟩
        rcases hw₁_kind with hu₁ | ⟨m₁, hm₁, j₁, h1, h2, hj₁, rfl⟩
        · exact hi2_notS ((hS_iff _).mpr (Or.inl ⟨w₁, hu₁, hadj_i2_w1⟩))
        · have hj1_gt : i.1 + 2 < j₁.1 := by
            have hne : j₁.1 ≠ i.1 + 2 := fun heq =>
              ne_of_lt hr_i2_lt_rw1 (by congr 2; exact heq.symm)
            omega
          by_cases hmid : ∃ m' ∈ S_idx, i.1 + 2 < m'.1 ∧ m'.1 < j₁.1
          · obtain ⟨m', hm', h1', h2'⟩ := hmid
            exact hi2_notS ((hS_iff _).mpr (Or.inr ⟨m', hm', j₁, h1', h2', hj₁, hadj_i2_w1⟩))
          · -- No index in `[i + 2, j₁]` lies in `S_idx`!
            push Not at hmid
            have hseg_notS : ∀ t : Fin K.list.length, i.1 + 2 ≤ t.1 → t.1 ≤ j₁.1 → t ∉ S_idx := by
              intro t htl htu htS
              by_cases ht1 : t.1 = i.1 + 2
              · have heq : t = ⟨i.1 + 2, hi2_lt⟩ := Fin.ext ht1
                exact hi2_notS (heq ▸ htS)
              · by_cases ht2 : t.1 = j₁.1
                · have heq : t = j₁ := Fin.ext ht2
                  exact hj₁ (heq ▸ htS)
                · exact not_lt_of_ge (hmid t htS (by omega)) (by omega)
            -- Intermediate value along `K[i+2] - ... - K[j₁]`: `r K[i+2] < l w₂ ≤ r K[j₁]`.
            have hlw2_le_rj1 : l w₂ ≤ r (K.list[j₁.1]'j₁.2) := le_trans hlw2_le_ri1 hr_i1_le_w1
            have hj₁_lt : j₁.1 < K.list.length := j₁.2
            have hex_t : ∃ t, ∃ ht : i.1 + 2 ≤ t ∧ t ≤ j₁.1,
                l w₂ ≤ r (K.list[t]'(by omega)) :=
              ⟨j₁.1, ⟨by omega, le_rfl⟩, hlw2_le_rj1⟩
            let t := Nat.find hex_t
            obtain ⟨⟨ht_ge, ht_le⟩, hlw2_le_rt⟩ := Nat.find_spec hex_t
            have ht_gt : i.1 + 2 < t := by
              by_contra hle
              have heq : t = i.1 + 2 := by omega
              have hkeq : K.list[t]'(by omega) = K.list[i.1 + 2]'hi2_lt := by congr 1
              have : l w₂ ≤ r (K.list[i.1 + 2]'hi2_lt) := hkeq ▸ hlw2_le_rt
              exact not_lt_of_ge this hr_i2_lt_lw2
            have hr_tprev_lt : r (K.list[t - 1]'(by omega)) < l w₂ := by
              by_contra hge
              push Not at hge
              exact Nat.find_min hex_t (by omega : t - 1 < t) ⟨⟨by omega, by omega⟩, hge⟩
            have hadj_tstep : G.Adj (K.list[t - 1]'(by omega)) (K.list[t]'(by omega)) := by
              have := keilPath_step_adj K (t - 1) (by omega)
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using this
            have hlt_le_rprev : l (K.list[t]'(by omega)) ≤ r (K.list[t - 1]'(by omega)) :=
              ((hrep.2 _ _).mp hadj_tstep).2.2
            have ht_notS : (⟨t, by omega⟩ : Fin K.list.length) ∉ S_idx :=
              hseg_notS ⟨t, by omega⟩ ht_ge ht_le
            have ht_ne_w2 : K.list[t]'(by omega) ≠ w₂ := by
              intro heq
              rcases hw₂_kind with hu | ⟨m₂, hm₂, j₂, h1', h2', _, rfl⟩
              · exact hu (heq ▸ List.getElem_mem _)
              · have hinj := keil_idx_inj K (by omega) j₂.2 heq
                exact hseg_notS m₂ (by omega) (by omega) hm₂
            have hadj_t_w2 : G.Adj (K.list[t]'(by omega)) w₂ :=
              (hrep.2 _ _).mpr ⟨ht_ne_w2,
                le_trans (le_of_lt (lt_of_le_of_lt hlt_le_rprev hr_tprev_lt)) (hrep.1 w₂),
                hlw2_le_rt⟩
            apply ht_notS
            rw [hS_iff]
            rcases hw₂_kind with hu | ⟨m₂, hm₂, j₂, h1', h2', hj₂, rfl⟩
            · exact Or.inl ⟨w₂, hu, hadj_t_w2⟩
            · have hm₂_gt : t < m₂.1 := by
                by_contra hle
                exact hseg_notS m₂ (by omega) (by omega) hm₂
              exact Or.inr ⟨m₂, hm₂, j₂, hm₂_gt, h2', hj₂, hadj_t_w2⟩
    have hconsec : ∀ m ∈ S_idx, ∃ hm1 : m.1 + 1 < K.list.length,
        (⟨m.1 + 1, hm1⟩ : Fin K.list.length) ∉ S_idx := by
      intro m hmS
      have hm1 : m.1 + 1 < K.list.length := by
        by_contra hge
        have hm_lt := m.2
        have : m = ⟨K.list.length - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hlast_notS (this ▸ hmS)
      exact ⟨hm1, hno_consec K.list.length m (by omega) hmS hm1⟩
    -- Property 3: `0 ∉ S_idx`.
    have hzero_notS : (⟨0, hlen_pos⟩ : Fin K.list.length) ∉ S_idx := by
      intro h0S
      obtain ⟨h1lt, h1notS⟩ := hconsec ⟨0, hlen_pos⟩ h0S
      have h01 : G.Adj (K.list[0]'hlen_pos) (K.list[1]'h1lt) := keilPath_step_adj K 0 h1lt
      have hl1_le_r0 : l (K.list[1]'h1lt) ≤ r (K.list[0]'hlen_pos) := ((hrep.2 _ _).mp h01).2.2
      have hr0_le_r1 : r (K.list[0]'hlen_pos) ≤ r (K.list[1]'h1lt) := K.start_min _
      rcases (hS_iff ⟨0, hlen_pos⟩).mp h0S with ⟨u, hu, hadj⟩ | ⟨m, hmS, j, h0m, hmj, hjnotS, hadj⟩
      · have hr1_le_ru : r (K.list[1]'h1lt) ≤ r u :=
          K.step_min 0 h1lt u (fun t ht heq => hu (heq ▸ List.getElem_mem _)) hadj
        have hlu_le_r0 : l u ≤ r (K.list[0]'hlen_pos) := ((hrep.2 _ _).mp hadj).2.2
        have hadj1 : G.Adj (K.list[1]'h1lt) u :=
          (hrep.2 _ _).mpr ⟨fun heq => hu (heq ▸ List.getElem_mem _),
            le_trans hl1_le_r0 (le_trans hr0_le_r1 hr1_le_ru), le_trans hlu_le_r0 hr0_le_r1⟩
        exact h1notS ((hS_iff _).mpr (Or.inl ⟨u, hu, hadj1⟩))
      · have hm_gt1 : 1 < m.1 := by
          by_contra hle
          have : m = ⟨1, h1lt⟩ := Fin.ext (by dsimp at h0m ⊢; omega)
          exact h1notS (this ▸ hmS)
        have hr1_le_rj : r (K.list[1]'h1lt) ≤ r (K.list[j.1]'j.2) :=
          K.step_min 0 h1lt (K.list[j.1]'j.2) (fun t ht heq => by
            have := keil_idx_inj K (by omega) j.2 heq; omega) hadj
        have hlj_le_r0 : l (K.list[j.1]'j.2) ≤ r (K.list[0]'hlen_pos) := ((hrep.2 _ _).mp hadj).2.2
        have hne1j : K.list[1]'h1lt ≠ K.list[j.1]'j.2 := fun heq => by
          have := keil_idx_inj K h1lt j.2 heq; omega
        have hadj1 : G.Adj (K.list[1]'h1lt) (K.list[j.1]'j.2) :=
          (hrep.2 _ _).mpr ⟨hne1j, le_trans hl1_le_r0 (le_trans hr0_le_r1 hr1_le_rj),
            le_trans hlj_le_r0 hr0_le_r1⟩
        exact h1notS ((hS_iff _).mpr (Or.inr ⟨m, hmS, j, hm_gt1, hmj, hjnotS, hadj1⟩))
    -- Build the vertex separator `S := S_idx.image (fun i => K.list[i])` and count components!
    let getV : Fin K.list.length → α := fun i => K.list[i.1]'i.2
    have hgetV_inj : Function.Injective getV := List.nodup_iff_injective_getElem.mp K.nodup
    let S : Finset α := S_idx.image getV
    have hScard : S.card = S_idx.card := Finset.card_image_of_injective S_idx hgetV_inj
    have hmem_S_iff : ∀ i : Fin K.list.length, getV i ∈ S ↔ i ∈ S_idx := by
      intro i
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨i', hi', heq⟩
        exact (hgetV_inj heq) ▸ hi'
      · intro h; exact Finset.mem_image.mpr ⟨i, h, rfl⟩
    let H := G.induce ((S : Set α)ᶜ)
    have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    -- Define the component invariant `color : H → ℕ`.
    let color : {v : α // v ∉ S} → ℕ := fun v =>
      if hv : ∃ i : Fin K.list.length, getV i = v.1 then
        (S_idx.filter (fun m => m.1 < (Classical.choose hv).1)).card
      else S_idx.card + 1
    have hcolor_getV : ∀ (i : Fin K.list.length) (hi : getV i ∉ S),
        color ⟨getV i, hi⟩ = (S_idx.filter (fun m => m.1 < i.1)).card := by
      intro i hi
      have hex : ∃ j : Fin K.list.length, getV j = getV i := ⟨i, rfl⟩
      simp only [color, hex, ↓reduceDIte]
      have heq : Classical.choose hex = i := hgetV_inj (Classical.choose_spec hex)
      rw [heq]
    have hcolor_out : ∀ (u : α) (hu : u ∉ K.list) (huS : u ∉ S),
        color ⟨u, huS⟩ = S_idx.card + 1 := by
      intro u hu huS
      have hnex : ¬ ∃ j : Fin K.list.length, getV j = u := by
        rintro ⟨j, hj⟩; exact hu (hj ▸ List.getElem_mem _)
      simp only [color, hnex, ↓reduceDIte]
    -- Show `color` is preserved by every edge of `H`.
    have hcolor_adj : ∀ {x y : {v : α // v ∉ S}}, H.Adj x y → color x = color y := by
      intro x y hadj
      have hxy : G.Adj x.1 y.1 := hadj
      by_cases hx : ∃ i : Fin K.list.length, getV i = x.1
      · obtain ⟨i, hi_eq⟩ := hx
        have hi_notS : i ∉ S_idx := fun h => x.2 (hi_eq ▸ (hmem_S_iff i).mpr h)
        by_cases hy : ∃ j : Fin K.list.length, getV j = y.1
        · obtain ⟨j, hj_eq⟩ := hy
          have hj_notS : j ∉ S_idx := fun h => y.2 (hj_eq ▸ (hmem_S_iff j).mpr h)
          have hcx : color x = (S_idx.filter (fun m => m.1 < i.1)).card := by
            have : x = ⟨getV i, hi_eq ▸ x.2⟩ := Subtype.ext hi_eq.symm
            rw [this]; exact hcolor_getV i (hi_eq ▸ x.2)
          have hcy : color y = (S_idx.filter (fun m => m.1 < j.1)).card := by
            have : y = ⟨getV j, hj_eq ▸ y.2⟩ := Subtype.ext hj_eq.symm
            rw [this]; exact hcolor_getV j (hj_eq ▸ y.2)
          rw [hcx, hcy]
          congr 1
          ext m
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hm, hmi⟩ => ⟨hm, ?_⟩, fun ⟨hm, hmj⟩ => ⟨hm, ?_⟩⟩
          · by_contra hge
            push Not at hge
            have hm_ne_j : m ≠ j := fun h => hj_notS (h ▸ hm)
            have hjm : j.1 < m.1 := by omega
            have : j ∈ S_idx := (hS_iff j).mpr (Or.inr ⟨m, hm, i, hjm, hmi, hi_notS,
              by change G.Adj (getV j) (getV i); rw [hj_eq, hi_eq]; exact hxy.symm⟩)
            exact hj_notS this
          · by_contra hge
            push Not at hge
            have hm_ne_i : m ≠ i := fun h => hi_notS (h ▸ hm)
            have him : i.1 < m.1 := by omega
            have : i ∈ S_idx := (hS_iff i).mpr (Or.inr ⟨m, hm, j, him, hmj, hj_notS,
              by change G.Adj (getV i) (getV j); rw [hi_eq, hj_eq]; exact hxy⟩)
            exact hi_notS this
        · exfalso
          have hy_out : y.1 ∉ K.list := fun h => by
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem h
            exact hy ⟨⟨j, hj⟩, hjeq⟩
          exact hi_notS ((hS_iff i).mpr (Or.inl ⟨y.1, hy_out,
            by change G.Adj (getV i) y.1; rw [hi_eq]; exact hxy⟩))
      · by_cases hy : ∃ j : Fin K.list.length, getV j = y.1
        · exfalso
          obtain ⟨j, hj_eq⟩ := hy
          have hj_notS : j ∉ S_idx := fun h => y.2 (hj_eq ▸ (hmem_S_iff j).mpr h)
          have hx_out : x.1 ∉ K.list := fun h => by
            obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem h
            exact hx ⟨⟨i, hi⟩, hieq⟩
          exact hj_notS ((hS_iff j).mpr (Or.inl ⟨x.1, hx_out,
            by change G.Adj (getV j) x.1; rw [hj_eq]; exact hxy.symm⟩))
        · simp only [color, hx, hy, ↓reduceDIte]
    have hcolor_reach : ∀ {x y : {v : α // v ∉ S}}, H.Reachable x y → color x = color y := by
      rintro x y ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hcolor_adj hadj).trans ih
    let compColor : H.ConnectedComponent → ℕ := Quot.lift color (fun _ _ h => hcolor_reach h)
    -- Construct an injection `Option (Option ↥S_idx) → H.ConnectedComponent`.
    have hu₀_notS : u₀ ∉ S := by
      intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact hu₀ (hi ▸ List.getElem_mem _)
    have h0_notS' : getV ⟨0, hlen_pos⟩ ∉ S := fun h => hzero_notS ((hmem_S_iff _).mp h)
    let f : Option (Option ↥S_idx) → H.ConnectedComponent
      | none => H.connectedComponentMk ⟨u₀, hu₀_notS⟩
      | some none => H.connectedComponentMk ⟨getV ⟨0, hlen_pos⟩, h0_notS'⟩
      | some (some m) =>
        let hm1 := (hconsec m.1 m.2).choose
        let hnotS : getV ⟨m.1.1 + 1, hm1⟩ ∉ S := fun h =>
          (hconsec m.1 m.2).choose_spec ((hmem_S_iff _).mp h)
        H.connectedComponentMk ⟨getV ⟨m.1.1 + 1, hm1⟩, hnotS⟩
    have hf_color_none : compColor (f none) = S_idx.card + 1 := hcolor_out u₀ hu₀ hu₀_notS
    have hf_color_zero : compColor (f (some none)) = 0 := by
      change color ⟨getV ⟨0, hlen_pos⟩, h0_notS'⟩ = 0
      rw [hcolor_getV ⟨0, hlen_pos⟩ h0_notS']
      simp
    have hf_color_some : ∀ m : ↥S_idx,
        compColor (f (some (some m))) = (S_idx.filter (fun x => x.1 ≤ m.1.1)).card := by
      intro m
      change color ⟨getV ⟨m.1.1 + 1, (hconsec m.1 m.2).choose⟩, _⟩ = _
      rw [hcolor_getV]
      exact congrArg Finset.card (Finset.ext fun x => by simp)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hcol : compColor (f a) = compColor (f b) := congrArg compColor hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b' =>
          cases b' with
          | none => rw [hf_color_none, hf_color_zero] at hcol; omega
          | some m =>
            rw [hf_color_none, hf_color_some] at hcol
            have : (S_idx.filter (fun x => x.1 ≤ m.1.1)).card ≤ S_idx.card :=
              Finset.card_filter_le _ _
            omega
      | some a' =>
        cases b with
        | none =>
          cases a' with
          | none => rw [hf_color_zero, hf_color_none] at hcol; omega
          | some m =>
            rw [hf_color_some, hf_color_none] at hcol
            have : (S_idx.filter (fun x => x.1 ≤ m.1.1)).card ≤ S_idx.card :=
              Finset.card_filter_le _ _
            omega
        | some b' =>
          cases a' with
          | none =>
            cases b' with
            | none => rfl
            | some m =>
              rw [hf_color_zero, hf_color_some] at hcol
              have hpos : 0 < (S_idx.filter (fun x => x.1 ≤ m.1.1)).card :=
                Finset.card_pos.mpr ⟨m.1, Finset.mem_filter.mpr ⟨m.2, le_rfl⟩⟩
              omega
          | some m₁ =>
            cases b' with
            | none =>
              rw [hf_color_some, hf_color_zero] at hcol
              have hpos : 0 < (S_idx.filter (fun x => x.1 ≤ m₁.1.1)).card :=
                Finset.card_pos.mpr ⟨m₁.1, Finset.mem_filter.mpr ⟨m₁.2, le_rfl⟩⟩
              omega
            | some m₂ =>
              rw [hf_color_some, hf_color_some] at hcol
              congr 2
              apply Subtype.ext
              apply Fin.ext
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hss : S_idx.filter (fun x => x.1 ≤ m₁.1.1) ⊂
                    S_idx.filter (fun x => x.1 ≤ m₂.1.1) := by
                  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
                  · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
                  · have hm2_mem : m₂.1 ∈ S_idx.filter (fun x => x.1 ≤ m₂.1.1) :=
                      Finset.mem_filter.mpr ⟨m₂.2, le_rfl⟩
                    rw [← heq, Finset.mem_filter] at hm2_mem; omega
                have := Finset.card_lt_card hss; omega
              · have hss : S_idx.filter (fun x => x.1 ≤ m₂.1.1) ⊂
                    S_idx.filter (fun x => x.1 ≤ m₁.1.1) := by
                  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
                  · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
                  · have hm1_mem : m₁.1 ∈ S_idx.filter (fun x => x.1 ≤ m₁.1.1) :=
                      Finset.mem_filter.mpr ⟨m₁.2, le_rfl⟩
                    rw [← heq, Finset.mem_filter] at hm1_mem; omega
                have := Finset.card_lt_card hss; omega
    have hcard_ge : S.card + 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
      change S.card + 2 ≤ Nat.card H.ConnectedComponent
      rw [Nat.card_eq_fintype_card]
      have h1 := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_option, Fintype.card_coe] at h1
      omega
    have hsc_S := hsc S
    omega

/-- **COMPLETE ALL-`κ` INTERVAL-GRAPH RESOLUTION OF WOWII CONJECTURE 199**:
For **every** `κ(G) ≥ 1`, every finite connected interval graph `G` (`|V| ≥ 2`, arbitrary
diameter and connectivity) satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
has a Hamiltonian path! -/
theorem interval_wow199_complete {α L : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    [LinearOrder L]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (l r : α → L) (hrep : IsIntervalRep G l r) :
    HasHamiltonianPath G :=
  interval_scattering_le_one_traceable G l r hrep (fun S => (universal_toughness G hconn hκ S).1)

end IntervalGraphs

/-! ### Part 2: Cographs (`P₄`-Free) & Complete Multipartite Graphs (All `κ ≥ 1`) -/

section Cographs

/-- `G` is `P₄`-free (a cograph). -/
def IsP4Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ v₀ v₁ v₂ v₃ : α,
    G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ →
    ¬G.Adj v₀ v₂ → ¬G.Adj v₀ v₃ → ¬G.Adj v₁ v₃ →
    v₀ = v₂ ∨ v₀ = v₃ ∨ v₁ = v₃

/-- `P₄`-freeness is preserved under graph complementation (since `P₄` is self-complementary). -/
theorem isP4Free_compl_iff {α : Type*} (G : SimpleGraph α) :
    IsP4Free Gᶜ ↔ IsP4Free G := by
  have hdir : ∀ H : SimpleGraph α, IsP4Free H → IsP4Free Hᶜ := by
    intro H hH a b c d hab hbc hcd hnac hnad hnbd
    have hne_ab : a ≠ b := hab.1
    have hne_bc : b ≠ c := hbc.1
    have hne_cd : c ≠ d := hcd.1
    by_cases h1 : a = c ∨ a = d ∨ b = d
    · exact h1
    · push Not at h1
      obtain ⟨hne_ac, hne_ad, hne_bd⟩ := h1
      have hH_bd : H.Adj b d := by
        by_contra h; exact hnbd ⟨hne_bd, h⟩
      have hH_da : H.Adj d a := by
        by_contra h; exact hnad ⟨hne_ad, fun h' => h h'.symm⟩
      have hH_ac : H.Adj a c := by
        by_contra h; exact hnac ⟨hne_ac, h⟩
      have hH_nba : ¬ H.Adj b a := fun h => hab.2 h.symm
      have hH_nbc : ¬ H.Adj b c := hbc.2
      have hH_ndc : ¬ H.Adj d c := fun h => hcd.2 h.symm
      rcases hH b d a c hH_bd hH_da hH_ac hH_nba hH_nbc hH_ndc with h | h | h
      · exact (hne_ab h.symm).elim
      · exact (hne_bc h).elim
      · exact (hne_cd h.symm).elim
  exact ⟨fun h => by simpa [compl_compl] using hdir Gᶜ h, hdir G⟩

/-- Induced subgraphs of `P₄`-free graphs are `P₄`-free. -/
private lemma isP4Free_induce {α : Type*} {G : SimpleGraph α} (hP4 : IsP4Free G) (s : Set α) :
    IsP4Free (G.induce s) := by
  intro a b c d hab hbc hcd hnac hnad hnbd
  rcases hP4 a.1 b.1 c.1 d.1 hab hbc hcd hnac hnad hnbd with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- Helper: if `G` is `P₄`-free and `Gᶜ` is disconnected, then `V` partitions into two nonempty
parts `V₁, V₂` completely joined in `G`. -/
private lemma exists_join_partition_of_not_compl_connected {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h2 : 2 ≤ Fintype.card α) (hnc : ¬ Gᶜ.Connected) :
    ∃ (V₁ V₂ : Finset α), V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧
      V₁ ∪ V₂ = Finset.univ ∧ ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hnot_pre : ¬ Gᶜ.Preconnected := fun h => hnc ⟨h⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₀, v₀, hnr⟩ := hnot_pre
  let V₁ : Finset α := Finset.univ.filter (fun x => Gᶜ.Reachable u₀ x)
  let V₂ : Finset α := Finset.univ \ V₁
  have hu₀ : u₀ ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, Reachable.refl u₀⟩
  have hv₀ : v₀ ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀,
    fun h => hnr (Finset.mem_filter.mp h).2⟩
  refine ⟨V₁, V₂, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (Finset.subset_univ V₁), ?_⟩
  intro u hu v hv
  have hu_r : Gᶜ.Reachable u₀ u := (Finset.mem_filter.mp hu).2
  have hv_nr : ¬ Gᶜ.Reachable u₀ v := fun h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  have hne_uv : u ≠ v := fun heq => hv_nr (heq ▸ hu_r)
  by_contra hnadj
  exact hv_nr (hu_r.trans (Adj.reachable ⟨hne_uv, hnadj⟩))

/-- Helper: if `G` is disconnected and `|V| ≥ 2`, then `V` partitions into two nonempty parts
with no edges between them. -/
private lemma exists_disjoint_partition_of_not_connected {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h2 : 2 ≤ Fintype.card α) (hnc : ¬ G.Connected) :
    ∃ (V₁ V₂ : Finset α), V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧
      V₁ ∪ V₂ = Finset.univ ∧ ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hnot_pre : ¬ G.Preconnected := fun h => hnc ⟨h⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₀, v₀, hnr⟩ := hnot_pre
  let V₁ : Finset α := Finset.univ.filter (fun x => G.Reachable u₀ x)
  let V₂ : Finset α := Finset.univ \ V₁
  have hu₀ : u₀ ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, Reachable.refl u₀⟩
  have hv₀ : v₀ ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀,
    fun h => hnr (Finset.mem_filter.mp h).2⟩
  refine ⟨V₁, V₂, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (Finset.subset_univ V₁), ?_⟩
  intro u hu v hv hadj
  have hu_r : G.Reachable u₀ u := (Finset.mem_filter.mp hu).2
  have hv_nr : ¬ G.Reachable u₀ v := fun h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  exact hv_nr (hu_r.trans hadj.reachable)

/-- **SEINSCHE'S THEOREM (1974)**: Every finite `P₄`-free graph on `≥ 2` vertices is either
disconnected or has a disconnected complement (i.e., is a nontrivial join). -/
theorem p4Free_disconnected_or_compl_disconnected :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      Fintype.card α = n → 2 ≤ n → IsP4Free G → ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ G hcard hn2 hP4
    classical
    by_contra hboth
    push Not at hboth
    obtain ⟨hconn, hcconn⟩ := hboth
    -- If `n = 2`, the two vertices are either adjacent (`Gᶜ` disconnected) or non-adjacent (`G` disconnected).
    by_cases hn3 : n ≤ 2
    · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u⟩ := ‹Nonempty α›
      have hex_v : ∃ v : α, v ≠ u := by
        by_contra hall
        push Not at hall
        have hle1 : Fintype.card α ≤ 1 := by
          refine Fintype.card_le_one_iff.mpr (fun a b => ?_)
          rw [hall a, hall b]
        omega
      obtain ⟨v, hvu⟩ := hex_v
      have hall : ∀ x : α, x = u ∨ x = v := by
        intro x
        by_contra hne
        push Not at hne
        have h3 : ({u, v, x} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne.2.symm]
          · simp [hvu.symm, hne.1.symm]
        have := Finset.card_le_univ ({u, v, x} : Finset α)
        omega
      by_cases huv : G.Adj u v
      · -- `Gᶜ` has no edges, contradicting `Gᶜ.Connected`.
        obtain ⟨w⟩ := hcconn.preconnected u v
        cases w with
        | nil => exact hvu rfl
        | @cons _ z _ huz _ =>
          rcases hall z with hzu | hzv
          · exact huz.1 hzu.symm
          · exact huz.2 (hzv ▸ huv)
      · -- `G` has no edges, contradicting `G.Connected`.
        obtain ⟨w⟩ := hconn.preconnected u v
        cases w with
        | nil => exact hvu rfl
        | @cons _ z _ huz _ =>
          rcases hall z with hzu | hzv
          · exact G.loopless.irrefl u (hzu ▸ huz)
          · exact huv (hzv ▸ huz)
    · -- `n ≥ 3`: remove any vertex `v` and apply IH to `G - v`.
      have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := ‹Nonempty α›
      let H := G.induce ({v}ᶜ : Set α)
      have hHcard : Fintype.card {x : α // x ≠ v} = n - 1 := by
        have := Fintype.card_subtype_compl (fun x : α => x = v)
        simp only [Fintype.card_unique] at this
        simpa [this] using (by omega : Fintype.card α - 1 = n - 1)
      have : Nonempty ({v}ᶜ : Set α) := by
        have hne : Nonempty {x : α // x ≠ v} := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨⟨x, hx⟩⟩ := hne
        exact ⟨⟨x, fun h => hx (Set.mem_singleton_iff.mp h)⟩⟩
      have hHP4 : IsP4Free H := isP4Free_induce hP4 ({v}ᶜ : Set α)
      have hsplit := ih (n - 1) (by omega) H hHcard (by omega) hHP4
      -- Key sub-proof: if `(G - v)ᶜ` is disconnected while `G` and `Gᶜ` are both connected, contradiction!
      have hcontra_of_compl_disc : ∀ (G' : SimpleGraph α), IsP4Free G' →
          G'.Connected → G'ᶜ.Connected →
          ¬ (G'.induce ({v}ᶜ : Set α))ᶜ.Connected → False := by
        intro G' hP4' hG'conn hG'cconn hH'nc
        let H' := G'.induce ({v}ᶜ : Set α)
        -- Every connected component of `H'ᶜ` is a co-component of `G' - v`.
        have hnot_pre : ¬ H'ᶜ.Preconnected := fun h => hH'nc ⟨h⟩
        unfold SimpleGraph.Preconnected at hnot_pre
        push Not at hnot_pre
        obtain ⟨u₁, u₂, hnr⟩ := hnot_pre
        -- Case A: `v` is mixed on some co-component `C` of `H'ᶜ` (has both a neighbor and a non-neighbor in `C`).
        by_cases hmix : ∃ (a b : {x : α // x ≠ v}), H'ᶜ.Adj a b ∧ G'.Adj v a.1 ∧ ¬ G'.Adj v b.1
        · obtain ⟨a, b, hab_c, hva, hnvb⟩ := hmix
          have hnab : ¬ G'.Adj a.1 b.1 := hab_c.2
          have hne_ab : a.1 ≠ b.1 := fun h => hab_c.1 (Subtype.ext h)
          -- For every `c` in a DIFFERENT co-component of `H'ᶜ` from `a`, `G'.Adj v c.1`!
          have hv_other : ∀ c : {x : α // x ≠ v}, ¬ H'ᶜ.Reachable a c → G'.Adj v c.1 := by
            intro c hnac
            have hca : G'.Adj c.1 a.1 := by
              by_contra h
              exact hnac (Adj.reachable ⟨fun heq => hnac (heq ▸ Reachable.refl a),
                fun h' => h h'.symm⟩)
            have hcb : G'.Adj c.1 b.1 := by
              by_contra h
              exact hnac (hab_c.reachable.trans (Adj.reachable
                ⟨fun heq => hnac (heq ▸ hab_c.reachable), fun h' => h h'.symm⟩))
            by_contra hnvc
            -- Induced `P₄`: `v - a - c - b`!
            have hne_vc : v ≠ c.1 := c.2.symm
            have hne_vb : v ≠ b.1 := b.2.symm
            have hne_ac : a.1 ≠ c.1 := G'.ne_of_adj hca.symm
            rcases hP4' v a.1 c.1 b.1 hva hca.symm hcb hnvc hnvb hnab with h | h | h
            · exact hne_vc h
            · exact hne_vb h
            · exact hne_ab h
          -- Pick a vertex `c₀` NOT `H'ᶜ`-reachable from `a` (exists since `u₁, u₂` aren't mutually reachable).
          have hex_c₀ : ∃ c₀ : {x : α // x ≠ v}, ¬ H'ᶜ.Reachable a c₀ := by
            by_cases h1 : H'ᶜ.Reachable a u₁
            · exact ⟨u₂, fun h2 => hnr (h1.symm.trans h2)⟩
            · exact ⟨u₁, h1⟩
          obtain ⟨c₀, hc₀⟩ := hex_c₀
          obtain ⟨w⟩ := hG'cconn.preconnected v c₀.1
          have hw_stay : ∀ (x y : α) (p : G'ᶜ.Walk x y),
              (x = v ∨ ∃ hx : x ≠ v, H'ᶜ.Reachable a ⟨x, hx⟩) →
              (y = v ∨ ∃ hy : y ≠ v, H'ᶜ.Reachable a ⟨y, hy⟩) := by
            intro x y p
            induction p with
            | nil => exact id
            | @cons x z y hxz _ ihp =>
              intro hxA
              apply ihp
              by_cases hzv : z = v
              · exact Or.inl hzv
              · right
                refine ⟨hzv, ?_⟩
                rcases hxA with rfl | ⟨hxv, hax⟩
                · by_contra hnaz
                  exact hxz.2 (hv_other ⟨z, hzv⟩ hnaz)
                · exact hax.trans (Adj.reachable ⟨fun heq => hxz.1 (congrArg Subtype.val heq), hxz.2⟩)
          rcases hw_stay v c₀.1 w (Or.inl rfl) with h | ⟨_, hreach⟩
          · exact c₀.2 h
          · exact hc₀ hreach
        · -- Case B: `v` is uniform (all-adj or all-nonadj) on every co-component of `H'ᶜ`!
          push Not at hmix
          have hunif : ∀ (x y : {z : α // z ≠ v}), H'ᶜ.Reachable x y →
              (G'.Adj v x.1 ↔ G'.Adj v y.1) := by
            rintro x y ⟨w⟩
            induction w with
            | nil => exact Iff.rfl
            | @cons x z y hxz _ ihw =>
              have hstep : G'.Adj v x.1 ↔ G'.Adj v z.1 :=
                ⟨fun h => hmix x z hxz h,
                 fun h => hmix z x hxz.symm h⟩
              exact hstep.trans ihw
          -- Since `G'` is connected, `v` has at least one neighbor `a₀` in `G'`.
          have hex_a₀ : ∃ a₀ : {z : α // z ≠ v}, G'.Adj v a₀.1 := by
            have hwalk_nb : ∀ {y : α}, v ≠ y → G'.Walk v y → ∃ z : α, G'.Adj v z := by
              intro y hne w
              cases w with
              | nil => exact (hne rfl).elim
              | @cons _ z _ hvz _ => exact ⟨z, hvz⟩
            obtain ⟨w⟩ := hG'conn.preconnected v u₁.1
            obtain ⟨z, hvz⟩ := hwalk_nb (fun h => u₁.2 (Set.mem_singleton_iff.mpr h.symm)) w
            exact ⟨⟨z, (G'.ne_of_adj hvz).symm⟩, hvz⟩
          obtain ⟨a₀, hva₀⟩ := hex_a₀
          obtain ⟨w⟩ := hG'cconn.preconnected a₀.1 v
          have hw_stay : ∀ (x y : α) (p : G'ᶜ.Walk x y),
              (∃ hx : x ≠ v, H'ᶜ.Reachable a₀ ⟨x, hx⟩) →
              (∃ hy : y ≠ v, H'ᶜ.Reachable a₀ ⟨y, hy⟩) := by
            intro x y p
            induction p with
            | nil => exact id
            | @cons x z y hxz _ ihp =>
              rintro ⟨hxv, hax⟩
              apply ihp
              have hzv : z ≠ v := by
                intro h
                have hvx : G'.Adj v x := (hunif a₀ ⟨x, hxv⟩ hax).mp hva₀
                exact hxz.2 (h ▸ hvx.symm)
              exact ⟨hzv, hax.trans (Adj.reachable ⟨fun heq => hxz.1 (congrArg Subtype.val heq), hxz.2⟩)⟩
          obtain ⟨hv_ne, _⟩ := hw_stay a₀.1 v w ⟨a₀.2, Reachable.refl a₀⟩
          exact hv_ne rfl
      -- Apply `hcontra_of_compl_disc` to either `G` (if `¬ Hᶜ.Connected`) or `Gᶜ` (if `¬ H.Connected`)!
      rcases hsplit with hHnc | hHcnc
      · -- `¬ H.Connected`, and `H = ((Gᶜ).induce {v}ᶜ)ᶜ`!
        have hEq : (Gᶜ.induce ({v}ᶜ : Set α))ᶜ = H := by
          ext ⟨x, hx⟩ ⟨y, hy⟩
          simp only [compl_adj, induce_adj, H, ne_eq, Subtype.mk.injEq]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        exact hcontra_of_compl_disc Gᶜ ((isP4Free_compl_iff G).mpr hP4) hcconn
          (by simpa [compl_compl] using hconn) (by rwa [hEq])
      · exact hcontra_of_compl_disc G hP4 hconn hcconn hHcnc

/-- A path cover of `G`: a list of nonempty `G`-chains whose concatenation is a `Nodup` spanning
list of `V(G)`. -/
def IsPathCover {α : Type*} (G : SimpleGraph α) (P : List (List α)) : Prop :=
  (∀ L ∈ P, L ≠ [] ∧ L.IsChain G.Adj) ∧ P.flatten.Nodup ∧ ∀ v : α, v ∈ P.flatten

/-- Helper: every list in a `IsPathCover` has length `≥ 1`, so `P.length ≤ P.flatten.length`. -/
private lemma pathCover_length_le_card {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {P : List (List α)} (hP : IsPathCover G P) :
    P.length ≤ Fintype.card α := by
  have hflat : P.flatten.length = Fintype.card α := by
    have hsub : P.flatten.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v =>
      List.mem_toFinset.mpr (hP.2.2 v))
    rw [← List.toFinset_card_of_nodup hP.2.1, hsub, Finset.card_univ]
  have hle : P.length ≤ P.flatten.length := by
    have h1 : ∀ Q : List (List α), (∀ L ∈ Q, L ≠ []) → Q.length ≤ Q.flatten.length := by
      intro Q
      induction Q with
      | nil => intro _; simp
      | cons L R ih =>
        intro hne
        simp only [List.length_cons, List.flatten_cons, List.length_append]
        have hL : 1 ≤ L.length := List.length_pos_iff.mpr (hne L (by simp))
        have hR := ih (fun M hM => hne M (by simp [hM]))
        omega
    exact h1 P (fun L hL => (hP.1 L hL).1)
  omega

/-- Splitting one path of length `≥ 2` increases the path-cover size by `1`. -/
private lemma pathCover_split_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {P : List (List α)} (hP : IsPathCover G P)
    (hlt : P.length < Fintype.card α) :
    ∃ P' : List (List α), IsPathCover G P' ∧ P'.length = P.length + 1 := by
  have hflat : P.flatten.length = Fintype.card α := by
    have hsub : P.flatten.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v =>
      List.mem_toFinset.mpr (hP.2.2 v))
    rw [← List.toFinset_card_of_nodup hP.2.1, hsub, Finset.card_univ]
  -- Some list in `P` has length `≥ 2`.
  have hex : ∃ L ∈ P, 2 ≤ L.length := by
    by_contra hall
    push Not at hall
    have hle : P.flatten.length ≤ P.length := by
      have h1 : ∀ Q : List (List α), (∀ L ∈ Q, L.length ≤ 1) → Q.flatten.length ≤ Q.length := by
        intro Q
        induction Q with
        | nil => intro _; simp
        | cons L R ih =>
          intro hle1
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          have hL := hle1 L (by simp)
          have hR := ih (fun M hM => hle1 M (by simp [hM]))
          omega
      exact h1 P (fun L hL => by have := hall L hL; omega)
    omega
  obtain ⟨L, hLP, hL2⟩ := hex
  obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hLP
  cases L with
  | nil => simp at hL2
  | cons a t =>
    cases t with
    | nil => simp at hL2
    | cons b t' =>
      let P' := P₁ ++ [[a], b :: t'] ++ P₂
      have hflat_eq : P'.flatten = (P₁ ++ (a :: b :: t') :: P₂).flatten := by
        simp [P', List.flatten_append]
      refine ⟨P', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro M hM
        simp only [P', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with (h1 | (rfl | rfl)) | h2
        · exact hP.1 M (by simp [h1])
        · exact ⟨by simp, List.isChain_singleton a⟩
        · have hch := (hP.1 (a :: b :: t') (by simp)).2
          exact ⟨by simp, (List.isChain_cons_cons.mp hch).2⟩
        · exact hP.1 M (by simp [h2])
      · rw [hflat_eq]; exact hP.2.1
      · intro v; rw [hflat_eq]; exact hP.2.2 v
      · simp [P']; omega

/-- Any path cover of size `m` can be refined to any target size `q` with `m ≤ q ≤ |V|`. -/
private lemma pathCover_refine {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {P : List (List α)} (hP : IsPathCover G P)
    {q : ℕ} (hmq : P.length ≤ q) (hqn : q ≤ Fintype.card α) :
    ∃ Q : List (List α), IsPathCover G Q ∧ Q.length = q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmq
  clear hmq
  induction d generalizing P with
  | zero => exact ⟨P, hP, by omega⟩
  | succ d ih =>
    obtain ⟨P', hP', hlen'⟩ := pathCover_split_one hP (by omega)
    obtain ⟨Q, hQ, hQlen⟩ := ih hP' (by omega)
    exact ⟨Q, hQ, by omega⟩

/-- Interleave two lists of nonempty chains `A` and `B` (`A.length = B.length` or
`A.length = B.length + 1`) where every element of `A` is adjacent in `G` to every element of `B`,
producing a single `G`-chain containing the exact same elements! -/
private def interleaveLists {α : Type*} : List (List α) → List (List α) → List α
  | [], _ => []
  | a :: as, [] => a ++ interleaveLists as []
  | a :: as, b :: bs => a ++ b ++ interleaveLists as bs

private lemma isChain_append_of_adj_aux {α : Type*} {G : SimpleGraph α}
    {L₁ L₂ : List α} (h₁ : L₁.IsChain G.Adj) (h₂ : L₂.IsChain G.Adj)
    (hlink : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []), G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  exact List.isChain_append.mpr ⟨h₁, h₂, fun x hx y hy => by
    have hne₁ : L₁ ≠ [] := by intro h; subst h; simp at hx
    have hne₂ : L₂ ≠ [] := by intro h; subst h; simp at hy
    rw [List.getLast?_eq_some_getLast hne₁] at hx
    rw [List.head?_eq_some_head hne₂] at hy
    rw [← Option.some.inj hx, ← Option.some.inj hy]
    exact hlink hne₁ hne₂⟩

private lemma interleaveLists_perm {α : Type*} :
    ∀ (A B : List (List α)), B.length ≤ A.length →
      (interleaveLists A B).Perm (A.flatten ++ B.flatten)
  | [], [], _ => by simp [interleaveLists]
  | [], _ :: _, h => by simp at h
  | a :: as, [], _ => by
    simp only [interleaveLists, List.flatten_cons, List.flatten_nil, List.append_nil]
    have ih := interleaveLists_perm as [] (by simp)
    simpa using ih.append_left a
  | a :: as, b :: bs, h => by
    simp only [interleaveLists, List.flatten_cons]
    have ih := interleaveLists_perm as bs (by simp at h; omega)
    rw [List.append_assoc, List.append_assoc]
    have h1 : (a ++ (b ++ interleaveLists as bs)).Perm (a ++ (b ++ (as.flatten ++ bs.flatten))) :=
      (ih.append_left b).append_left a
    have h2 : (a ++ (b ++ (as.flatten ++ bs.flatten))).Perm
        (a ++ (as.flatten ++ (b ++ bs.flatten))) :=
      (by simpa [List.append_assoc] using List.perm_append_comm_assoc b as.flatten bs.flatten :
        (b ++ (as.flatten ++ bs.flatten)).Perm (as.flatten ++ (b ++ bs.flatten))).append_left a
    exact h1.trans h2

private lemma interleaveLists_isChain {α : Type*} {G : SimpleGraph α}
    (V₁ V₂ : Finset α) (hjoin : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v) :
    ∀ (A B : List (List α)),
      A.length = B.length ∨ A.length = B.length + 1 →
      (∀ L ∈ A, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ V₁) →
      (∀ L ∈ B, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ V₂) →
      (interleaveLists A B).IsChain G.Adj ∧
      (∀ hne : interleaveLists A B ≠ [],
        (A ≠ [] → (interleaveLists A B).head hne ∈ V₁)) := by
  intro A
  induction A with
  | nil =>
    intro B hlen _ _
    cases B with
    | nil => exact ⟨List.isChain_nil, fun _ h => (h rfl).elim⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro B hlen hA hB
    have ha := hA a (by simp)
    cases B with
    | nil =>
      have has : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst has
      simp only [interleaveLists, List.append_nil]
      refine ⟨ha.2.1, fun hne _ => ha.2.2 _ (List.head_mem hne)⟩
    | cons b bs =>
      have hb := hB b (by simp)
      have hlen' : as.length = bs.length ∨ as.length = bs.length + 1 := by
        simp at hlen; omega
      have hih := ih bs hlen' (fun L hL => hA L (by simp [hL])) (fun L hL => hB L (by simp [hL]))
      simp only [interleaveLists]
      have hab : (a ++ b).IsChain G.Adj :=
        isChain_append_of_adj_aux ha.2.1 hb.2.1 (fun hne₁ hne₂ =>
          hjoin _ (ha.2.2 _ (List.getLast_mem hne₁)) _ (hb.2.2 _ (List.head_mem hne₂)))
      have hfull : (a ++ b ++ interleaveLists as bs).IsChain G.Adj := by
        refine isChain_append_of_adj_aux hab hih.1 (fun hne₁ hne₂ => ?_)
        have hgl : (a ++ b).getLast hne₁ = b.getLast hb.1 := List.getLast_append_of_ne_nil hne₁ hb.1
        rw [hgl]
        have has_ne : as ≠ [] := by
          intro h; subst h; simp [interleaveLists] at hne₂
        exact (hjoin _ (hih.2 hne₂ has_ne) _ (hb.2.2 _ (List.getLast_mem hb.1))).symm
      refine ⟨hfull, fun hne _ => ?_⟩
      have hhd : (a ++ b ++ interleaveLists as bs).head hne = a.head ha.1 := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        have ha_pos : 0 < a.length := List.length_pos_iff.mpr ha.1
        have hab_pos : 0 < (a ++ b).length := by simp; omega
        rw [List.getElem_append_left hab_pos, List.getElem_append_left ha_pos]
      rw [hhd]
      exact ha.2.2 _ (List.head_mem ha.1)

/-- Lifting a `IsPathCover` of an induced subgraph `G.induce (V₁ : Set α)` to lists of `α`. -/
private lemma lift_pathCover {α : Type*} {G : SimpleGraph α} (V₁ : Finset α)
    {P : List (List {x : α // x ∈ V₁})} (hP : IsPathCover (G.induce (V₁ : Set α)) P) :
    let Q := P.map (List.map Subtype.val)
    Q.length = P.length ∧
    (∀ L ∈ Q, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ V₁) ∧
    Q.flatten.Nodup ∧ (∀ x : α, x ∈ Q.flatten ↔ x ∈ V₁) := by
  dsimp only
  refine ⟨List.length_map _, ?_, ?_, ?_⟩
  · intro L hL
    rcases List.mem_map.mp hL with ⟨M, hMP, rfl⟩
    obtain ⟨hMne, hMch⟩ := hP.1 M hMP
    refine ⟨fun h => hMne (List.map_eq_nil_iff.mp h), ?_, fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩
    exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hMch
  · have hflat : (P.map (List.map Subtype.val)).flatten = P.flatten.map Subtype.val := by
      induction P with
      | nil => rfl
      | cons M R _ => simp
    rw [hflat]
    exact hP.2.1.map Subtype.val_injective
  · intro x
    have hflat : (P.map (List.map Subtype.val)).flatten = P.flatten.map Subtype.val := by
      induction P with
      | nil => rfl
      | cons M R _ => simp
    rw [hflat, List.mem_map]
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, hP.2.2 ⟨x, hx⟩, rfl⟩⟩

/-- Component-count transfer for a disjoint union `G = G[V₁] ⊔ G[V₂]`. -/
private lemma comps_disjoint_union {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {V₁ V₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Finset.univ)
    (hnoedge : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v)
    (S₁ : Finset {x : α // x ∈ V₁}) (S₂ : Finset {x : α // x ∈ V₂}) :
    let S : Finset α := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                        S₂.map ⟨Subtype.val, Subtype.val_injective⟩
    S.card = S₁.card + S₂.card ∧
    Nat.card ((G.induce (V₁ : Set α)).induce ((S₁ : Set {x : α // x ∈ V₁})ᶜ)).ConnectedComponent +
    Nat.card ((G.induce (V₂ : Set α)).induce ((S₂ : Set {x : α // x ∈ V₂})ᶜ)).ConnectedComponent ≤
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
  classical
  dsimp only
  let S₁' : Finset α := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let S₂' : Finset α := S₂.map ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset α := S₁' ∪ S₂'
  have hSdisj : Disjoint S₁' S₂' := Finset.disjoint_left.mpr (fun x hx1 hx2 => by
    rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, _, hb⟩
    dsimp at hb
    exact Finset.disjoint_left.mp hdisj a.2 (hb ▸ b.2))
  have hScard : S.card = S₁.card + S₂.card := by
    rw [Finset.card_union_of_disjoint hSdisj, Finset.card_map, Finset.card_map]
  refine ⟨hScard, ?_⟩
  let H₁ := (G.induce (V₁ : Set α)).induce ((S₁ : Set {x : α // x ∈ V₁})ᶜ)
  let H₂ := (G.induce (V₂ : Set α)).induce ((S₂ : Set {x : α // x ∈ V₂})ᶜ)
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H₁.ConnectedComponent := Finite.of_surjective H₁.connectedComponentMk Quot.exists_rep
  have : Finite H₂.ConnectedComponent := Finite.of_surjective H₂.connectedComponentMk Quot.exists_rep
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₂.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  -- Map `H₁.ConnectedComponent ⊕ H₂.ConnectedComponent → H.ConnectedComponent` injectively!
  have h1_notS : ∀ x : {a : {v : α // v ∈ V₁} // a ∉ S₁}, x.1.1 ∉ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_map.mp h with ⟨a, ha, heq⟩
      dsimp at heq
      exact x.2 (Subtype.ext heq ▸ ha)
    · rcases Finset.mem_map.mp h with ⟨b, _, heq⟩
      dsimp at heq
      exact Finset.disjoint_left.mp hdisj x.1.2 (heq ▸ b.2)
  have h2_notS : ∀ x : {a : {v : α // v ∈ V₂} // a ∉ S₂}, x.1.1 ∉ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_map.mp h with ⟨a, _, heq⟩
      dsimp at heq
      exact Finset.disjoint_left.mp hdisj a.2 (heq ▸ x.1.2)
    · rcases Finset.mem_map.mp h with ⟨b, hb, heq⟩
      dsimp at heq
      exact x.2 (Subtype.ext heq ▸ hb)
  let f₁ : H₁.ConnectedComponent → H.ConnectedComponent :=
    Quot.lift (fun x => H.connectedComponentMk ⟨x.1.1, h1_notS x⟩) (by
      rintro x y ⟨w⟩
      apply SimpleGraph.ConnectedComponent.sound
      induction w with
      | nil => exact Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have hstep : H.Adj ⟨u.1.1, h1_notS u⟩ ⟨v.1.1, h1_notS v⟩ := hadj
        exact (Adj.reachable hstep).trans ih)
  let f₂ : H₂.ConnectedComponent → H.ConnectedComponent :=
    Quot.lift (fun x => H.connectedComponentMk ⟨x.1.1, h2_notS x⟩) (by
      rintro x y ⟨w⟩
      apply SimpleGraph.ConnectedComponent.sound
      induction w with
      | nil => exact Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have hstep : H.Adj ⟨u.1.1, h2_notS u⟩ ⟨v.1.1, h2_notS v⟩ := hadj
        exact (Adj.reachable hstep).trans ih)
  -- Any `H`-walk starting in `V₁` stays in `V₁` (and yields an `H₁`-walk).
  have hstay₁ : ∀ {x y : {v : α // v ∉ S}} (w : H.Walk x y),
      x.1 ∈ V₁ → y.1 ∈ V₁ ∧
      (∀ (hx1 : x.1 ∈ V₁) (hy1 : y.1 ∈ V₁) (hxS : ⟨x.1, hx1⟩ ∉ S₁) (hyS : ⟨y.1, hy1⟩ ∉ S₁),
        H₁.Reachable ⟨⟨x.1, hx1⟩, hxS⟩ ⟨⟨y.1, hy1⟩, hyS⟩) := by
    intro x y w
    induction w with
    | nil => exact fun hx => ⟨hx, fun _ _ _ _ => Reachable.refl _⟩
    | @cons x z y hxz _ ih =>
      intro hx
      have hz1 : z.1 ∈ V₁ := by
        have hmem : z.1 ∈ V₁ ∪ V₂ := by rw [hcov]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem with hz1 | hz2
        · exact hz1
        · exact (hnoedge x.1 hx z.1 hz2 hxz).elim
      have hzS : (⟨z.1, hz1⟩ : {v : α // v ∈ V₁}) ∉ S₁ := fun h =>
        z.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨⟨z.1, hz1⟩, h, rfl⟩)))
      obtain ⟨hy1, hih⟩ := ih hz1
      refine ⟨hy1, fun hx1 hy1 hxS hyS => ?_⟩
      have hstep : H₁.Adj ⟨⟨x.1, hx1⟩, hxS⟩ ⟨⟨z.1, hz1⟩, hzS⟩ := hxz
      exact (Adj.reachable hstep).trans (hih hz1 hy1 hzS hyS)
  have hstay₂ : ∀ {x y : {v : α // v ∉ S}} (w : H.Walk x y),
      x.1 ∈ V₂ → y.1 ∈ V₂ ∧
      (∀ (hx2 : x.1 ∈ V₂) (hy2 : y.1 ∈ V₂) (hxS : ⟨x.1, hx2⟩ ∉ S₂) (hyS : ⟨y.1, hy2⟩ ∉ S₂),
        H₂.Reachable ⟨⟨x.1, hx2⟩, hxS⟩ ⟨⟨y.1, hy2⟩, hyS⟩) := by
    intro x y w
    induction w with
    | nil => exact fun hx => ⟨hx, fun _ _ _ _ => Reachable.refl _⟩
    | @cons x z y hxz _ ih =>
      intro hx
      have hz2 : z.1 ∈ V₂ := by
        have hmem : z.1 ∈ V₁ ∪ V₂ := by rw [hcov]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem with hz1 | hz2
        · exact (hnoedge z.1 hz1 x.1 hx hxz.symm).elim
        · exact hz2
      have hzS : (⟨z.1, hz2⟩ : {v : α // v ∈ V₂}) ∉ S₂ := fun h =>
        z.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨z.1, hz2⟩, h, rfl⟩)))
      obtain ⟨hy2, hih⟩ := ih hz2
      refine ⟨hy2, fun hx2 hy2 hxS hyS => ?_⟩
      have hstep : H₂.Adj ⟨⟨x.1, hx2⟩, hxS⟩ ⟨⟨z.1, hz2⟩, hzS⟩ := hxz
      exact (Adj.reachable hstep).trans (hih hz2 hy2 hzS hyS)
  let f : H₁.ConnectedComponent ⊕ H₂.ConnectedComponent → H.ConnectedComponent :=
    Sum.elim f₁ f₂
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl c₁ =>
      obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
      cases b with
      | inl c₂ =>
        obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
        exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound
          ((hstay₁ w x.1.2).2 x.1.2 y.1.2 x.2 y.2))
      | inr c₂ =>
        obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
        exact (Finset.disjoint_left.mp hdisj (hstay₁ w x.1.2).1 y.1.2).elim
    | inr c₁ =>
      obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
      cases b with
      | inl c₂ =>
        obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
        exact (Finset.disjoint_left.mp hdisj y.1.2 (hstay₂ w x.1.2).1).elim
      | inr c₂ =>
        obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
        exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound
          ((hstay₂ w x.1.2).2 x.1.2 y.1.2 x.2 y.2))
  change Nat.card H₁.ConnectedComponent + Nat.card H₂.ConnectedComponent ≤ Nat.card H.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_sum] using h1

/-- Component-count transfer for a join `G = G[V₁] ∨ G[V₂]`: deleting `S₁ ∪ V₂` leaves `G[V₁] - S₁`. -/
private lemma comps_join_side {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {V₁ V₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Finset.univ)
    (S₁ : Finset {x : α // x ∈ V₁}) :
    let S : Finset α := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ V₂
    S.card = S₁.card + V₂.card ∧
    Nat.card ((G.induce (V₁ : Set α)).induce ((S₁ : Set {x : α // x ∈ V₁})ᶜ)).ConnectedComponent ≤
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
  classical
  dsimp only
  let S₁' : Finset α := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset α := S₁' ∪ V₂
  have hSdisj : Disjoint S₁' V₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => by
    rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
    exact Finset.disjoint_left.mp hdisj a.2 hx2)
  have hScard : S.card = S₁.card + V₂.card := by
    rw [Finset.card_union_of_disjoint hSdisj, Finset.card_map]
  refine ⟨hScard, ?_⟩
  let H₁ := (G.induce (V₁ : Set α)).induce ((S₁ : Set {x : α // x ∈ V₁})ᶜ)
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H₁.ConnectedComponent := Finite.of_surjective H₁.connectedComponentMk Quot.exists_rep
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have h1_notS : ∀ x : {a : {v : α // v ∈ V₁} // a ∉ S₁}, x.1.1 ∉ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_map.mp h with ⟨a, ha, heq⟩
      dsimp at heq
      exact x.2 (Subtype.ext heq ▸ ha)
    · exact Finset.disjoint_left.mp hdisj x.1.2 h
  let f : H₁.ConnectedComponent → H.ConnectedComponent :=
    Quot.lift (fun x => H.connectedComponentMk ⟨x.1.1, h1_notS x⟩) (by
      rintro x y ⟨w⟩
      apply SimpleGraph.ConnectedComponent.sound
      induction w with
      | nil => exact Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have hstep : H.Adj ⟨u.1.1, h1_notS u⟩ ⟨v.1.1, h1_notS v⟩ := hadj
        exact (Adj.reachable hstep).trans ih)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    apply SimpleGraph.ConnectedComponent.sound
    have hlift : ∀ {u v : {z : α // z ∉ S}} (p : H.Walk u v),
        ∀ (hu1 : u.1 ∈ V₁) (hv1 : v.1 ∈ V₁) (huS : ⟨u.1, hu1⟩ ∉ S₁) (hvS : ⟨v.1, hv1⟩ ∉ S₁),
          H₁.Reachable ⟨⟨u.1, hu1⟩, huS⟩ ⟨⟨v.1, hv1⟩, hvS⟩ := by
      intro u v p
      induction p with
      | nil => exact fun _ _ _ _ => Reachable.refl _
      | @cons u z v huz _ ih =>
        intro hu1 hv1 huS hvS
        have hz1 : z.1 ∈ V₁ := by
          have hmem : z.1 ∈ V₁ ∪ V₂ := by rw [hcov]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hmem with hz1 | hz2
          · exact hz1
          · exact (z.2 (Finset.mem_union.mpr (Or.inr hz2))).elim
        have hzS : (⟨z.1, hz1⟩ : {a : α // a ∈ V₁}) ∉ S₁ := fun h =>
          z.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨⟨z.1, hz1⟩, h, rfl⟩)))
        have hstep : H₁.Adj ⟨⟨u.1, hu1⟩, huS⟩ ⟨⟨z.1, hz1⟩, hzS⟩ := huz
        exact (Adj.reachable hstep).trans (ih hz1 hv1 hzS hvS)
    exact hlift w x.1.2 y.1.2 x.2 y.2
  change Nat.card H₁.ConnectedComponent ≤ Nat.card H.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

/-- Helper: maximum scattering deficiency `max_{S ⊆ V} (c(G - S) - |S|)` on a nonempty finite graph. -/
private lemma exists_max_scattering {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) :
    ∃ (p : ℕ) (S0 : Finset α),
      1 ≤ p ∧
      Nat.card (G.induce ((S0 : Set α)ᶜ)).ConnectedComponent = S0.card + p ∧
      ∀ S : Finset α, Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + p := by
  classical
  let f : Finset α → ℕ := fun S => Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent - S.card
  obtain ⟨S0, _, hSmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hge1 : 1 ≤ f ∅ := by
    simp only [f, Finset.card_empty, Nat.sub_zero]
    have : Nonempty {v : α // v ∉ (∅ : Finset α)} := ⟨⟨Classical.arbitrary α, by simp⟩⟩
    let H0 := G.induce ((∅ : Finset α) : Set α)ᶜ
    have : Finite H0.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
    let _ : Fintype H0.ConnectedComponent := Fintype.ofFinite _
    change 1 ≤ Nat.card H0.ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨H0.connectedComponentMk (Classical.arbitrary _)⟩
  set p := f S0
  have hp1 : 1 ≤ p := le_trans hge1 (hSmax ∅ (Finset.mem_univ ∅))
  refine ⟨p, S0, hp1, ?_, fun S => ?_⟩
  · have hdef : p = Nat.card (G.induce ((S0 : Set α)ᶜ)).ConnectedComponent - S0.card := rfl
    omega
  · have hle : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent - S.card ≤ p :=
      hSmax S (Finset.mem_univ S)
    omega

/-- **JUNG'S COGRAPH PATH-COVER = SCATTERING DUALITY (1978)**:
For every finite nonempty `P₄`-free graph `G` and `p ≥ 1`, if `c(G - S) ≤ |S| + p` for all
`S ⊆ V(G)`, then `G` admits a path cover of size at most `p`! -/
theorem cograph_pathCover_of_scattering :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
      (G : SimpleGraph α), Fintype.card α = n → IsP4Free G →
      ∀ (p : ℕ), 1 ≤ p →
      (∀ S : Finset α, Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + p) →
      ∃ P : List (List α), IsPathCover G P ∧ P.length ≤ p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ G hcard hP4 p hp hsc
    classical
    by_cases hn1 : n ≤ 1
    · obtain ⟨v⟩ := ‹Nonempty α›
      have hall : ∀ x : α, x = v := fun x =>
        Fintype.card_le_one_iff.mp (by omega) x v
      refine ⟨[[v]], ⟨?_, ?_, ?_⟩, by simp; omega⟩
      · intro L hL; rw [List.mem_singleton.mp hL]; exact ⟨by simp, List.isChain_singleton v⟩
      · simp
      · intro x; simp [hall x]
    · have hn2 : 2 ≤ n := by omega
      rcases p4Free_disconnected_or_compl_disconnected n G hcard hn2 hP4 with hdisc | hcdisc
      · -- Case 1: Disconnected (`G = G[V₁] ⊔ G[V₂]`).
        obtain ⟨V₁, V₂, hV₁ne, hV₂ne, hdisj, hcov, hnoedge⟩ :=
          exists_disjoint_partition_of_not_connected (by omega) hdisc
        have : Nonempty {x : α // x ∈ V₁} := ⟨⟨hV₁ne.choose, hV₁ne.choose_spec⟩⟩
        have : Nonempty {x : α // x ∈ V₂} := ⟨⟨hV₂ne.choose, hV₂ne.choose_spec⟩⟩
        have hsum : V₁.card + V₂.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ, hcard]
        have hV₁pos : 0 < V₁.card := Finset.card_pos.mpr hV₁ne
        have hV₂pos : 0 < V₂.card := Finset.card_pos.mpr hV₂ne
        let G₁ := G.induce (V₁ : Set α)
        let G₂ := G.induce (V₂ : Set α)
        obtain ⟨p₁, S₁0, hp₁, hS₁eq, hS₁max⟩ := exists_max_scattering G₁
        obtain ⟨p₂, S₂0, hp₂, hS₂eq, hS₂max⟩ := exists_max_scattering G₂
        obtain ⟨hSc, hCc⟩ := comps_disjoint_union hdisj hcov hnoedge S₁0 S₂0
        have hp_sum : p₁ + p₂ ≤ p := by
          dsimp only [G₁, G₂] at hS₁eq hS₂eq
          have hscS := hsc (S₁0.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
                            S₂0.map ⟨Subtype.val, Subtype.val_injective⟩)
          omega
        obtain ⟨P₁, hP₁, hP₁len⟩ := ih V₁.card (by omega) G₁ (Fintype.card_coe V₁)
          (isP4Free_induce hP4 _) p₁ hp₁ hS₁max
        obtain ⟨P₂, hP₂, hP₂len⟩ := ih V₂.card (by omega) G₂ (Fintype.card_coe V₂)
          (isP4Free_induce hP4 _) p₂ hp₂ hS₂max
        obtain ⟨hQ₁len, hQ₁ch, hQ₁nd, hQ₁mem⟩ := lift_pathCover V₁ hP₁
        obtain ⟨hQ₂len, hQ₂ch, hQ₂nd, hQ₂mem⟩ := lift_pathCover V₂ hP₂
        let Q₁ := P₁.map (List.map Subtype.val)
        let Q₂ := P₂.map (List.map Subtype.val)
        refine ⟨Q₁ ++ Q₂, ⟨?_, ?_, ?_⟩, by simp [Q₁, Q₂]; omega⟩
        · intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · exact ⟨(hQ₁ch L h1).1, (hQ₁ch L h1).2.1⟩
          · exact ⟨(hQ₂ch L h2).1, (hQ₂ch L h2).2.1⟩
        · rw [List.flatten_append]
          exact List.nodup_append.mpr ⟨hQ₁nd, hQ₂nd, fun a ha b hb hab =>
            Finset.disjoint_left.mp hdisj ((hQ₁mem a).mp ha) (hab ▸ (hQ₂mem b).mp hb)⟩
        · intro v
          have hv : v ∈ V₁ ∪ V₂ := by rw [hcov]; exact Finset.mem_univ v
          rw [List.flatten_append, List.mem_append]
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact Or.inl ((hQ₁mem v).mpr h1)
          · exact Or.inr ((hQ₂mem v).mpr h2)
      · -- Case 2: Join (`G = G[V₁] ∨ G[V₂]`).
        obtain ⟨V₁, V₂, hV₁ne, hV₂ne, hdisj, hcov, hjoin⟩ :=
          exists_join_partition_of_not_compl_connected (by omega) hcdisc
        have : Nonempty {x : α // x ∈ V₁} := ⟨⟨hV₁ne.choose, hV₁ne.choose_spec⟩⟩
        have : Nonempty {x : α // x ∈ V₂} := ⟨⟨hV₂ne.choose, hV₂ne.choose_spec⟩⟩
        have hsum : V₁.card + V₂.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ, hcard]
        have hV₁pos : 0 < V₁.card := Finset.card_pos.mpr hV₁ne
        have hV₂pos : 0 < V₂.card := Finset.card_pos.mpr hV₂ne
        let G₁ := G.induce (V₁ : Set α)
        let G₂ := G.induce (V₂ : Set α)
        obtain ⟨p₁, S₁0, hp₁, hS₁eq, hS₁max⟩ := exists_max_scattering G₁
        obtain ⟨p₂, S₂0, hp₂, hS₂eq, hS₂max⟩ := exists_max_scattering G₂
        have hp₁_le : p₁ ≤ V₂.card + p := by
          obtain ⟨hSc, hCc⟩ := comps_join_side (G := G) hdisj hcov S₁0
          dsimp only [G₁] at hS₁eq
          have hscS := hsc (S₁0.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ V₂)
          omega
        have hp₂_le : p₂ ≤ V₁.card + p := by
          obtain ⟨hSc, hCc⟩ := comps_join_side (G := G) hdisj.symm
            (by rw [Finset.union_comm]; exact hcov) S₂0
          dsimp only [G₂] at hS₂eq
          have hscS := hsc (S₂0.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ V₁)
          omega
        obtain ⟨P₁, hP₁, hP₁len⟩ := ih V₁.card (by omega) G₁ (Fintype.card_coe V₁)
          (isP4Free_induce hP4 _) p₁ hp₁ hS₁max
        obtain ⟨P₂, hP₂, hP₂len⟩ := ih V₂.card (by omega) G₂ (Fintype.card_coe V₂)
          (isP4Free_induce hP4 _) p₂ hp₂ hS₂max
        have hP₁_pos : 1 ≤ P₁.length := by
          by_contra h0
          have hnil : P₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          have := hP₁.2.2 ⟨hV₁ne.choose, hV₁ne.choose_spec⟩
          simp [hnil] at this
        have hP₂_pos : 1 ≤ P₂.length := by
          by_contra h0
          have hnil : P₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
          have := hP₂.2.2 ⟨hV₂ne.choose, hV₂ne.choose_spec⟩
          simp [hnil] at this
        have hP₁_leV : P₁.length ≤ V₁.card := by
          simpa [Fintype.card_coe] using pathCover_length_le_card hP₁
        have hP₂_leV : P₂.length ≤ V₂.card := by
          simpa [Fintype.card_coe] using pathCover_length_le_card hP₂
        -- Helper to combine lifted path covers of sizes `q₁, q₂` with `q₁ ≥ q₂` into `max 1 (q₁ - q₂)` paths!
        have hcombine : ∀ (W₁ W₂ : Finset α),
            Disjoint W₁ W₂ → W₁ ∪ W₂ = Finset.univ →
            (∀ u ∈ W₁, ∀ v ∈ W₂, G.Adj u v) →
            ∀ (A B : List (List α)),
              (∀ L ∈ A, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ W₁) →
              (∀ L ∈ B, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ W₂) →
              A.flatten.Nodup → (∀ x, x ∈ A.flatten ↔ x ∈ W₁) →
              B.flatten.Nodup → (∀ x, x ∈ B.flatten ↔ x ∈ W₂) →
              1 ≤ B.length → B.length ≤ A.length →
              ∃ R : List (List α), IsPathCover G R ∧ R.length ≤ max 1 (A.length - B.length) := by
          intro W₁ W₂ hWd hWcov hWjoin A B hA hB hAnd hAmem hBnd hBmem hBpos hBA
          by_cases hle1 : A.length ≤ B.length + 1
          · -- Interleave ALL of `A` and `B` into a single Hamiltonian chain!
            let L := interleaveLists A B
            have hLch := (interleaveLists_isChain W₁ W₂ hWjoin A B (by omega) hA hB).1
            have hperm := interleaveLists_perm A B hBA
            have hABnd : (A.flatten ++ B.flatten).Nodup :=
              List.nodup_append.mpr ⟨hAnd, hBnd, fun a ha b hb hab =>
                Finset.disjoint_left.mp hWd ((hAmem a).mp ha) (hab ▸ (hBmem b).mp hb)⟩
            have hLnd : L.Nodup := (hperm.nodup_iff).mpr hABnd
            have hLcov : ∀ v : α, v ∈ L := fun v => hperm.mem_iff.mpr (by
              rw [List.mem_append, hAmem, hBmem]
              exact Finset.mem_union.mp (by rw [hWcov]; exact Finset.mem_univ v))
            have hLne : L ≠ [] := fun h => by
              have := hLcov (Classical.arbitrary α); simp [h] at this
            refine ⟨[L], ⟨?_, ?_, ?_⟩, by simp⟩
            · intro M hM; rw [List.mem_singleton.mp hM]; exact ⟨hLne, hLch⟩
            · simpa using hLnd
            · simpa using hLcov
          · -- `A.length ≥ B.length + 2`: interleave `A.take (B.length + 1)` with `B`, keep `A.drop (B.length + 1)`.
            let A₁ := A.take (B.length + 1)
            let A₂ := A.drop (B.length + 1)
            have hA₁len : A₁.length = B.length + 1 := by simp [A₁]; omega
            have hA₂len : A₂.length = A.length - (B.length + 1) := by simp [A₂]
            have hA₁ : ∀ L ∈ A₁, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ W₁ :=
              fun L hL => hA L (List.mem_of_mem_take hL)
            have hA₂ : ∀ L ∈ A₂, L ≠ [] ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ W₁ :=
              fun L hL => hA L (List.mem_of_mem_drop hL)
            let L := interleaveLists A₁ B
            have hLch := (interleaveLists_isChain W₁ W₂ hWjoin A₁ B (Or.inr hA₁len) hA₁ hB).1
            have hperm₁ := interleaveLists_perm A₁ B (by omega)
            have hAeq : A₁ ++ A₂ = A := List.take_append_drop _ A
            have hperm_all : (L :: A₂).flatten.Perm (A.flatten ++ B.flatten) := by
              simp only [List.flatten_cons]
              have h1 : (L ++ A₂.flatten).Perm ((A₁.flatten ++ B.flatten) ++ A₂.flatten) :=
                hperm₁.append_right _
              have h2 : ((A₁.flatten ++ B.flatten) ++ A₂.flatten).Perm
                  (A₁.flatten ++ (A₂.flatten ++ B.flatten)) := by
                rw [List.append_assoc]
                exact List.perm_append_comm.append_left A₁.flatten
              have h3 : A₁.flatten ++ (A₂.flatten ++ B.flatten) = A.flatten ++ B.flatten := by
                rw [← List.append_assoc, ← List.flatten_append, hAeq]
              exact h3 ▸ h1.trans h2
            have hABnd : (A.flatten ++ B.flatten).Nodup :=
              List.nodup_append.mpr ⟨hAnd, hBnd, fun a ha b hb hab =>
                Finset.disjoint_left.mp hWd ((hAmem a).mp ha) (hab ▸ (hBmem b).mp hb)⟩
            have hLne : L ≠ [] := by
              intro h
              have hlen0 : (A₁.flatten ++ B.flatten).length = 0 := by
                have hpe := hperm₁.length_eq
                change L.length = (A₁.flatten ++ B.flatten).length at hpe
                rw [h, List.length_nil] at hpe
                exact hpe.symm
              rw [List.length_append] at hlen0
              have : B.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
              cases B with
              | nil => simp at hBpos
              | cons b bs =>
                simp at this
                exact (hB b (by simp)).1 this.1
            refine ⟨L :: A₂, ⟨?_, hperm_all.nodup_iff.mpr hABnd, fun v => hperm_all.mem_iff.mpr (by
              rw [List.mem_append, hAmem, hBmem]
              exact Finset.mem_union.mp (by rw [hWcov]; exact Finset.mem_univ v))⟩, ?_⟩
            · intro M hM
              rcases List.mem_cons.mp hM with rfl | hM2
              · exact ⟨hLne, hLch⟩
              · exact ⟨(hA₂ M hM2).1, (hA₂ M hM2).2.1⟩
            · simp only [List.length_cons, hA₂len]; omega
        -- Split into the three exact balancing regimes!
        by_cases hbig1 : V₂.card + 1 < P₁.length
        · -- Refine `P₂` to `V₂.card` singletons and combine!
          obtain ⟨P₂', hP₂', hP₂'len⟩ := pathCover_refine hP₂ hP₂_leV (by simp [Fintype.card_coe])
          obtain ⟨hQ₁len, hQ₁ch, hQ₁nd, hQ₁mem⟩ := lift_pathCover V₁ hP₁
          obtain ⟨hQ₂len, hQ₂ch, hQ₂nd, hQ₂mem⟩ := lift_pathCover V₂ hP₂'
          obtain ⟨R, hR, hRlen⟩ := hcombine V₁ V₂ hdisj hcov hjoin
            (P₁.map (List.map Subtype.val)) (P₂'.map (List.map Subtype.val))
            hQ₁ch hQ₂ch hQ₁nd hQ₁mem hQ₂nd hQ₂mem (by omega) (by omega)
          exact ⟨R, hR, by omega⟩
        · by_cases hbig2 : V₁.card + 1 < P₂.length
          · -- Refine `P₁` to `V₁.card` singletons and combine symmetrically!
            obtain ⟨P₁', hP₁', hP₁'len⟩ := pathCover_refine hP₁ hP₁_leV (by simp [Fintype.card_coe])
            obtain ⟨hQ₁len, hQ₁ch, hQ₁nd, hQ₁mem⟩ := lift_pathCover V₁ hP₁'
            obtain ⟨hQ₂len, hQ₂ch, hQ₂nd, hQ₂mem⟩ := lift_pathCover V₂ hP₂
            obtain ⟨R, hR, hRlen⟩ := hcombine V₂ V₁ hdisj.symm
              (by rw [Finset.union_comm]; exact hcov) (fun u hu v hv => (hjoin v hv u hu).symm)
              (P₂.map (List.map Subtype.val)) (P₁'.map (List.map Subtype.val))
              hQ₂ch hQ₁ch hQ₂nd hQ₂mem hQ₁nd hQ₁mem (by omega) (by omega)
            exact ⟨R, hR, by omega⟩
          · -- Balanced regime: `P₁.length ≤ V₂.card + 1` AND `P₂.length ≤ V₁.card + 1` → 1 Hamiltonian path!
            by_cases h12 : P₁.length ≤ P₂.length
            · let q₁ := min V₁.card P₂.length
              obtain ⟨P₁', hP₁', hP₁'len⟩ := pathCover_refine hP₁ (by omega : P₁.length ≤ q₁)
                (by simp [Fintype.card_coe, q₁])
              obtain ⟨hQ₁len, hQ₁ch, hQ₁nd, hQ₁mem⟩ := lift_pathCover V₁ hP₁'
              obtain ⟨hQ₂len, hQ₂ch, hQ₂nd, hQ₂mem⟩ := lift_pathCover V₂ hP₂
              obtain ⟨R, hR, hRlen⟩ := hcombine V₂ V₁ hdisj.symm
                (by rw [Finset.union_comm]; exact hcov) (fun u hu v hv => (hjoin v hv u hu).symm)
                (P₂.map (List.map Subtype.val)) (P₁'.map (List.map Subtype.val))
                hQ₂ch hQ₁ch hQ₂nd hQ₂mem hQ₁nd hQ₁mem (by omega) (by omega)
              exact ⟨R, hR, by omega⟩
            · let q₂ := min V₂.card P₁.length
              obtain ⟨P₂', hP₂', hP₂'len⟩ := pathCover_refine hP₂ (by omega : P₂.length ≤ q₂)
                (by simp [Fintype.card_coe, q₂])
              obtain ⟨hQ₁len, hQ₁ch, hQ₁nd, hQ₁mem⟩ := lift_pathCover V₁ hP₁
              obtain ⟨hQ₂len, hQ₂ch, hQ₂nd, hQ₂mem⟩ := lift_pathCover V₂ hP₂'
              obtain ⟨R, hR, hRlen⟩ := hcombine V₁ V₂ hdisj hcov hjoin
                (P₁.map (List.map Subtype.val)) (P₂'.map (List.map Subtype.val))
                hQ₁ch hQ₂ch hQ₁nd hQ₁mem hQ₂nd hQ₂mem (by omega) (by omega)
              exact ⟨R, hR, by omega⟩

/-- Every finite nonempty `P₄`-free graph with scattering number `≤ 1` has a Hamiltonian path! -/
theorem cograph_scattering_le_one_traceable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) (hP4 : IsP4Free G)
    (hsc : ∀ S : Finset α, Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1) :
    HasHamiltonianPath G := by
  obtain ⟨P, hP, hPlen⟩ := cograph_pathCover_of_scattering (Fintype.card α) G rfl hP4 1 le_rfl hsc
  cases P with
  | nil =>
    have := hP.2.2 (Classical.arbitrary α); simp at this
  | cons L rest =>
    have hrest : rest = [] := by simp at hPlen; exact hPlen
    subst hrest
    exact hasHamiltonianPath_of_chain L (by simpa using hP.2.1) (hP.1 L (by simp)).2
      (by simpa using hP.2.2)

/-- **COMPLETE ALL-`κ` COGRAPH (`P₄`-FREE) RESOLUTION OF WOWII CONJECTURE 199**:
For **every** `κ(G) ≥ 1`, every finite connected `P₄`-free graph (cograph) `G` (`|V| ≥ 2`)
satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path! -/
theorem cograph_wow199_complete {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hP4 : IsP4Free G) :
    HasHamiltonianPath G :=
  cograph_scattering_le_one_traceable G hP4 (fun S => (universal_toughness G hconn hκ S).1)

/-- Every complete multipartite graph (`G.Adj u v ↔ part u ≠ part v`) is `P₄`-free. -/
theorem isP4Free_of_completeMultipartite {α ι : Type*} (G : SimpleGraph α) (part : α → ι)
    (hmp : ∀ u v : α, G.Adj u v ↔ part u ≠ part v) :
    IsP4Free G := by
  intro a b c d hab hbc hcd hnac hnad _
  have hac : part a = part c := by by_contra h; exact hnac ((hmp a c).mpr h)
  have had : part a = part d := by by_contra h; exact hnad ((hmp a d).mpr h)
  exact (((hmp c d).mp hcd) (hac.symm.trans had)).elim

/-- **COMPLETE ALL-`κ` COMPLETE-MULTIPARTITE RESOLUTION OF WOWII CONJECTURE 199**:
For **every** `κ(G) ≥ 1`, every finite connected complete multipartite graph `G` (`|V| ≥ 2`)
satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path! -/
theorem completeMultipartite_wow199_complete {α ι : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (part : α → ι) (hmp : ∀ u v : α, G.Adj u v ↔ part u ≠ part v) :
    HasHamiltonianPath G :=
  cograph_wow199_complete G hconn hκ (isP4Free_of_completeMultipartite G part hmp)

end Cographs

end WOW199
