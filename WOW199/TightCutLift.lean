/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCutCycle

/-! # Opening the padded cycle and traversing its clique blocks -/

@[expose] public section
namespace WOW199.TightCut
open Finset SimpleGraph

private lemma start_at_dummy {X Y : Type*} {m : ℕ} [NeZero m] (N : X → Finset Y)
    (hh : HasBipHamCycle m (padded N)) :
    ∃ (f : Fin m ≃ Option X) (g : Fin m ≃ Y), f 0 = none ∧ IsBipHamCycle (padded N) f g := by
  obtain ⟨f,g,h⟩ := hh
  let t := f.symm none
  let e := Equiv.addLeft t
  have he (i : Fin m) : e (finNext i) = finNext (e i) := by
    change t + finNext i = finNext (t + i)
    apply Fin.ext
    simp only [Fin.val_add, finNext]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨e.trans f, e.trans g, ?_, fun i => ⟨(h (e i)).1, ?_⟩⟩
  · change f (t + 0) = none
    rw [add_zero, Equiv.apply_symm_apply]
  · simp only [Equiv.trans_apply, he]
    exact (h (e i)).2

variable {α Y : Type*} [DecidableEq α] {G : SimpleGraph α} {S : Finset α}

/-- The only partial incidence used by this clique, if any, dictates its orientation. -/
private lemma orient (D : Finset α) (hne : D.Nonempty) (hcl : G.IsClique (D : Set α))
    (a : ↥S) (l r : Option ↥S) (hlr : l ≠ r)
    (h : ∀ x : ↥S, l = some x ∨ r = some x →
      (∃ u ∈ D, G.Adj x.1 u) ∧ (x ≠ a → ∀ u ∈ D, G.Adj x.1 u)) :
    ∃ B : List α, ∃ hb : B ≠ [],
      B.Nodup ∧ B.IsChain G.Adj ∧ (∀ u, u ∈ B ↔ u ∈ D) ∧
      (∀ x : ↥S, l = some x → G.Adj x.1 (B.head hb)) ∧
      (∀ x : ↥S, r = some x → G.Adj (B.getLast hb) x.1) := by
  classical
  obtain ⟨u,hu,hua⟩ : ∃ u ∈ D, l = some a ∨ r = some a → G.Adj a.1 u := by
    by_cases ha : l = some a ∨ r = some a
    · obtain ⟨u,hu,hu'⟩ := (h a ha).1
      exact ⟨u,hu,fun _ => hu'⟩
    · obtain ⟨u,hu⟩ := hne
      exact ⟨u,hu,fun h' => (ha h').elim⟩
  let L := u :: (D.erase u).toList
  let B := if r = some a then L.reverse else L
  have hb : B ≠ [] := by unfold B; split <;> simp [L]
  have hL : L.Nodup := List.nodup_cons.mpr ⟨by simp, (D.erase u).nodup_toList⟩
  have hnd : B.Nodup := by unfold B; split <;> simpa using hL
  have hmem : ∀ v, v ∈ B ↔ v ∈ D := by
    intro v
    have hl : v ∈ L ↔ v ∈ D := by
      by_cases hv : v = u <;> simp [L,hv,hu]
    unfold B
    split <;> simpa using hl
  refine ⟨B,hb,hnd,?_,hmem,?_,?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    exact hcl ((hmem _).mp (List.getElem_mem _)) ((hmem _).mp (List.getElem_mem _))
      (fun he => by have := (List.Nodup.getElem_inj_iff hnd).mp he; omega)
  · intro x hx
    by_cases he : x = a
    · subst x
      have hr : r ≠ some a := fun hr => hlr (hx.trans hr.symm)
      simpa [B,hr,L] using hua (.inl hx)
    · exact (h x (.inl hx)).2 he _ ((hmem _).mp (List.head_mem hb))
  · intro x hx
    by_cases he : x = a
    · subst x
      simpa [B,hx,L] using (hua (.inr hx)).symm
    · exact ((h x (.inr hx)).2 he _ ((hmem _).mp (List.getLast_mem hb))).symm


/-- Open a cyclic order at index zero and traverse the clique blocks.
The optional first row lets the same proof handle a padded cycle.
Each block can have its own exceptional neighbor. -/
theorem lift_order [Nonempty α] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (D : Y → Finset α) (hne : ∀ c, (D c).Nonempty)
    (hcl : ∀ c, G.IsClique (D c : Set α)) (hout : ∀ c, Disjoint (D c) S)
    (hsep : ∀ c d, c ≠ d → Disjoint (D c) (D d))
    (hcov : ∀ u, u ∉ S → ∃ c, u ∈ D c)
    (f : Fin m → Option ↥S) (g : Fin m ≃ Y)
    (hinj : Function.Injective f) (hcovS : ∀ x, ∃ i, f i = some x)
    (hpos : ∀ i, i ≠ 0 → ∃ x, f i = some x)
    (hadj : ∀ i, ∃ a : ↥S, ∀ x : ↥S,
      f i = some x ∨ (finNext i ≠ 0 ∧ f (finNext i) = some x) →
      (∃ u ∈ D (g i), G.Adj x.1 u) ∧
        (x ≠ a → ∀ u ∈ D (g i), G.Adj x.1 u)) : HasHamiltonianPath G := by
  classical
  have hnext (i : Fin m) : i ≠ finNext i := by
    intro h
    have he := congrArg Fin.val h
    simp only [finNext] at he
    by_cases hi : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at he
      omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at he
      omega
  let r (i : Fin m) := if finNext i = 0 then none else f (finNext i)
  have hr (i : Fin m) (x : ↥S) : r i = some x ↔ finNext i ≠ 0 ∧ f (finNext i) = some x := by
    by_cases hi : finNext i = 0 <;> simp [r,hi]
  have hdiff (i : Fin m) : f i ≠ r i := by
    unfold r
    split
    · rename_i he
      obtain ⟨x,hx⟩ := hpos i (he ▸ hnext i)
      simp [hx]
    · exact fun h => hnext i (hinj h)
  choose a ha using hadj
  have hor (i : Fin m) := orient (G := G) (D (g i)) (hne _) (hcl _) (a i) (f i) (r i)
    (hdiff i) (fun x hx => ha i x (hx.imp id (hr i x).mp))
  choose B hB hnd hch hmem hleft hright using hor
  let row : Option ↥S → List α := fun o => (o.map Subtype.val).toList
  let block := fun i => row (f i) ++ B i
  let L := List.ofFn block
  have hrow (i : Fin m) (u : α) : u ∈ row (f i) ↔ ∃ x : ↥S, f i = some x ∧ u = x.1 := by
    cases hi : f i <;> simp [row]
  have hrout (i : Fin m) (u : α) (hu : u ∈ row (f i)) : u ∈ S := by
    obtain ⟨x,_,rfl⟩ := (hrow i u).mp hu
    exact x.2
  have hblockne (i : Fin m) : block i ≠ [] := by simp [block, hB i]
  have hblocknd (i : Fin m) : (block i).Nodup := by
    refine List.nodup_append.mpr ⟨?_, hnd i, ?_⟩
    · cases f i <;> simp [row]
    · rintro u hu v hv rfl
      exact disjoint_left.mp (hout _) ((hmem i _).mp hv) (hrout i _ hu)
  have hblockch (i : Fin m) : (block i).IsChain G.Adj := by
    unfold block
    cases he : f i with
    | none => exact hch i
    | some x =>
      change (x.1 :: B i).IsChain _
      apply (hch i).cons
      rw [List.head?_eq_some_head (hB i)]
      intro y hy
      have hy' : y = (B i).head (hB i) := (Option.mem_some_iff.mp hy).symm
      exact hy'.symm ▸ hleft i x he
  have hneL : [] ∉ L := by
    intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact hblockne i hi
  apply hasHamiltonianPath_of_chain L.flatten
  · apply List.nodup_flatten.mpr
    refine ⟨?_,List.pairwise_ofFn.mpr ?_⟩
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact hblocknd i
    intro i j hij u hui huj
    have hneij := ne_of_lt hij
    rcases List.mem_append.mp hui with hi | hi <;> rcases List.mem_append.mp huj with hj | hj
    · obtain ⟨x,hx,hux⟩ := (hrow i u).mp hi
      obtain ⟨y,hy,huy⟩ := (hrow j u).mp hj
      have he : x = y := Subtype.ext (hux.symm.trans huy)
      subst y
      exact hneij (hinj (hx.trans hy.symm))
    · exact disjoint_left.mp (hout _) ((hmem j _).mp hj) (hrout i _ hi)
    · exact disjoint_left.mp (hout _) ((hmem i _).mp hi) (hrout j _ hj)
    · exact disjoint_left.mp (hsep _ _ (fun h => hneij (g.injective h)))
        ((hmem i u).mp hi) ((hmem j u).mp hj)
  · refine (List.isChain_flatten hneL).mpr ⟨?_,?_⟩
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact hblockch i
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i+1 < m := by simpa [L] using hi
    let j : Fin m := ⟨i,by omega⟩
    let t : Fin m := ⟨i+1,hi'⟩
    have hj : finNext j = t := Fin.ext (Nat.mod_eq_of_lt hi')
    have ht : t ≠ 0 := by intro h; have := congrArg Fin.val h; simp [t] at this
    obtain ⟨x,hx⟩ := hpos t ht
    intro u hu v hv
    simp only [L,List.getElem_ofFn] at hu hv
    change u ∈ (block j).getLast? at hu
    change v ∈ (block t).head? at hv
    rw [List.getLast?_eq_some_getLast (hblockne j)] at hu
    unfold block at hu
    rw [List.getLast_append_of_ne_nil _ (hB j)] at hu
    have hu' := (Option.mem_some_iff.mp hu).symm
    simp [block,hx,row] at hv
    rw [hu',← hv]
    exact hright j x ((hr j x).mpr (by rw [hj]; exact ⟨ht,hx⟩))
  · intro u
    apply List.mem_flatten.mpr
    by_cases hu : u ∈ S
    · obtain ⟨i,hi⟩ := hcovS ⟨u,hu⟩
      exact ⟨block i, List.mem_ofFn.mpr ⟨i,rfl⟩,
        List.mem_append.mpr (.inl ((hrow i u).mpr ⟨⟨u,hu⟩,hi,rfl⟩))⟩
    · obtain ⟨c,hc⟩ := hcov u hu
      obtain ⟨i,rfl⟩ := g.surjective c
      exact ⟨block i, List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_append.mpr (.inr ((hmem i _).mpr hc))⟩

/-- Expand each column once. Prepend its preceding row except for the
initial dummy, so that all junctions are genuine edges of G. -/
theorem lift_cycle [Nonempty α] {m : ℕ} (hm : 2 ≤ m)
    (D : Y → Finset α) (hne : ∀ c, (D c).Nonempty)
    (hcl : ∀ c, G.IsClique (D c : Set α)) (hout : ∀ c, Disjoint (D c) S)
    (hsep : ∀ c d, c ≠ d → Disjoint (D c) (D d))
    (hcov : ∀ u, u ∉ S → ∃ c, u ∈ D c)
    (a : ↥S) (N : ↥S → Finset Y)
    (hadj : ∀ x c, c ∈ N x → (∃ u ∈ D c, G.Adj x.1 u) ∧
      (x ≠ a → ∀ u ∈ D c, G.Adj x.1 u))
    (hh : HasBipHamCycle m (padded N)) : HasHamiltonianPath G := by
  classical
  let : NeZero m := ⟨by omega⟩
  obtain ⟨f,g,hf,hcy⟩ := start_at_dummy N hh
  apply lift_order hm D hne hcl hout hsep hcov f g f.injective (fun x => f.surjective (some x))
  · intro i hi
    cases he : f i with
    | some x => exact ⟨x,rfl⟩
    | none => exact (hi (f.injective (he.trans hf.symm))).elim
  intro i
  refine ⟨a,fun x hx => hadj x _ ?_⟩
  rcases hx with hx | ⟨_,hx⟩
  · have hv := (hcy i).1
    rw [hx] at hv
    exact hv
  · have hv := (hcy i).2
    rw [hx] at hv
    exact hv

end WOW199.TightCut
