/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCutLift

/-!
# Opening an alternating cycle with two protected rows

If the two rows share a column of the cycle, open it immediately
after that column. Every clique now has at most one protected neighbor
in the resulting path, including the final clique.
-/

@[expose] public section

namespace WOW199.TightCut
open Finset SimpleGraph

private lemma two_steps {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finNext (finNext i) ≠ i := by
  intro he
  have h := congrArg Fin.val he
  simp only [finNext] at h
  rw [Nat.mod_add_mod] at h
  by_cases hi : i.val+1+1 < m
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i.val+1+1),
      Nat.mod_eq_of_lt (by omega : i.val+1+1-m < m)] at h
    omega

private lemma open_after_pair {X Y : Type*} {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {B : X → Y → Prop} (a b : X) (hab : a ≠ b) (hh : HasBipHamCycle m B) :
    ∃ (f : Fin m ≃ X) (g : Fin m ≃ Y), IsBipHamCycle B f g ∧
      ∀ i, finNext i ≠ 0 →
        ¬ ((f i = a ∨ f (finNext i) = a) ∧ (f i = b ∨ f (finNext i) = b)) := by
  obtain ⟨f,g,h⟩ := hh
  have hstart : ∃ t, (f t = a ∧ f (finNext t) ≠ b) ∨
      (f t = b ∧ f (finNext t) ≠ a) := by
    obtain ⟨u,hu⟩ := f.surjective a
    by_cases hb : f (finNext u) = b
    · exact ⟨finNext u,.inr ⟨hb,fun ha => two_steps hm u (f.injective (ha.trans hu.symm))⟩⟩
    · exact ⟨u,.inl ⟨hu,hb⟩⟩
  obtain ⟨t,ht⟩ := hstart
  let e := Equiv.addLeft t
  have he (i : Fin m) : e (finNext i) = finNext (e i) := by
    change t + finNext i = finNext (t + i)
    apply Fin.ext
    simp only [Fin.val_add, finNext]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have h0 : e 0 = t := add_zero _
  refine ⟨e.trans f,e.trans g,fun i => ⟨(h (e i)).1,?_⟩,?_⟩
  · simp only [Equiv.trans_apply,he]
    exact (h (e i)).2
  intro i hi hp
  simp only [Equiv.trans_apply] at hp
  have hne : e (finNext i) ≠ t := fun h => hi (e.injective (h.trans h0.symm))
  have aux : ∀ x y, x ≠ y → f t = x → f (finNext t) ≠ y →
      (f (e i) = x ∨ f (e (finNext i)) = x) →
      (f (e i) = y ∨ f (e (finNext i)) = y) → False := by
    intro x y hxy hx hy hu hv
    have hi' := hu.resolve_right fun heq => hne (f.injective (heq.trans hx.symm))
    have hj' := hv.resolve_left fun heq => hxy (hi'.symm.trans heq)
    rw [he,f.injective (hi'.trans hx.symm)] at hj'
    exact hy hj'
  rcases ht with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact aux _ _ hab ha hb hp.1 hp.2
  · exact aux _ _ hab.symm hb ha hp.2 hp.1


/-- The cycle may use partial contacts freely at two distinct rows. -/
theorem lift_two {α Y : Type*} [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {S : Finset α} {m : ℕ} (hm : 3 ≤ m)
    (D : Y → Finset α) (hne : ∀ c, (D c).Nonempty)
    (hcl : ∀ c, G.IsClique (D c : Set α)) (hout : ∀ c, Disjoint (D c) S)
    (hsep : ∀ c d, c ≠ d → Disjoint (D c) (D d))
    (hcov : ∀ u, u ∉ S → ∃ c, u ∈ D c)
    (a b : ↥S) (hab : a ≠ b) [DecidableEq Y] (N : ↥S → Finset Y)
    (hadj : ∀ x c, c ∈ N x → (∃ u ∈ D c, G.Adj x.1 u) ∧
      (x ≠ a → x ≠ b → ∀ u ∈ D c, G.Adj x.1 u))
    (hh : HasBipHamCycle m (fun x c => c ∈ N x)) : HasHamiltonianPath G := by
  classical
  let : NeZero m := ⟨by omega⟩
  obtain ⟨f,g,hcy,hopen⟩ := open_after_pair hm a b hab hh
  apply lift_order (by omega : 2 ≤ m) D hne hcl hout hsep hcov (fun i => some (f i)) g
    (fun _ _ he => f.injective (Option.some.inj he)) _ (fun i _ => ⟨_,rfl⟩)
  · intro i
    let P := fun x => f i = x ∨ (finNext i ≠ 0 ∧ f (finNext i) = x)
    have hone : ¬ (P a ∧ P b) := by
      rintro ⟨ha,hb⟩
      by_cases hi : finNext i = 0
      · simp [P,hi] at ha hb
        exact hab (ha.symm.trans hb)
      · exact hopen i hi ⟨ha.imp id And.right,hb.imp id And.right⟩
    refine ⟨if P a then a else b,fun x hx => ?_⟩
    have hpx : P x := by simpa only [P,Option.some.injEq] using hx
    have hcx : g i ∈ N x := by
      rcases hpx with rfl|⟨_,rfl⟩
      · exact (hcy i).1
      · exact (hcy i).2
    obtain ⟨hu,hv⟩ := hadj x (g i) hcx
    refine ⟨hu,fun hx' => hv ?_ ?_⟩
    · intro he
      subst x
      exact hx' (ite_eq_left hpx).symm
    · intro he
      subst x
      exact hx' (ite_eq_right fun h => hone ⟨h,hpx⟩).symm
  · intro x
    obtain ⟨i,hi⟩ := f.surjective x
    exact ⟨i,congrArg some hi⟩

end WOW199.TightCut
