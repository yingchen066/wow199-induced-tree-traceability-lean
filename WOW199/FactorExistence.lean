/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.FactorParity
public import WOW199.FactorCriterion

/-!
# Constructing a 2-factor from the cut inequalities

Apply Mathlib's perfect matching theorem to the two-copy graph. The
proof of sufficiency works for arbitrary finite graphs without isolated
vertices. Only the application uses the induced tree condition.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- A label class can combine multiple components, as rounding down after
adding never reduces the sum of the rounded terms. -/
private lemma coarsen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : SatisfiesTwoFactorCriterion G)
    (S U : Finset α) (hu : U ⊆ S) (g : α → ι)
    (hs : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → g u = g v) :
    open scoped Classical in
    (univ \ S).card ≤ (G.induce ((S : Set α)ᶜ)).edgeSet.ncard + (S \ U).card +
      ∑ i, (∑ v ∈ U with g v = i, ((univ \ S).filter (G.Adj v)).card) / 2 := by
  classical
  let H := G.induce (U : Set α)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let e (v : α) := ((univ \ S).filter (G.Adj v)).card
  let n (c : H.ConnectedComponent) := ∑ v ∈ U with
    (∃ hv : v ∈ U, H.connectedComponentMk ⟨v,hv⟩ = c), e v
  have hwalk : ∀ {v w}, H.Walk v w → g v.1 = g w.1 := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hs a.1 a.2 b.1 b.2 hab).trans ih
  let j : H.ConnectedComponent → ι :=
    ConnectedComponent.lift (fun v => g v.1) (fun _ _ p _ => hwalk p)
  have hn (i) : (∑ c with j c = i, n c) = ∑ v ∈ U with g v = i, e v := by
    have he : ∀ c, n c = ∑ v ∈ U, if (∃ h : v ∈ U, H.connectedComponentMk ⟨v,h⟩ = c)
        then e v else 0 := fun c => by rw [← sum_filter]
    simp_rw [he]
    rw [sum_comm,sum_filter (p := fun v => g v = i)]
    apply sum_congr rfl
    intro v hv
    have hmem (c : H.ConnectedComponent) :
        (∃ h : v ∈ U, H.connectedComponentMk ⟨v,h⟩ = c) ↔ H.connectedComponentMk ⟨v,hv⟩ = c :=
      ⟨fun ⟨_,h⟩ => h, fun h => ⟨_,h⟩⟩
    simp only [hmem,sum_ite_eq,mem_filter,mem_univ,true_and]
    rfl
  have hle : (∑ c, n c/2) ≤ ∑ i, (∑ v ∈ U with g v = i, e v) / 2 := by
    rw [← sum_fiberwise univ j (fun c => n c / 2)]
    apply sum_le_sum
    intro i _
    rw [← hn i,Nat.le_div_iff_mul_le (by omega : 0 < 2),sum_mul]
    exact sum_le_sum fun c _ => Nat.div_mul_le_self (n c) 2
  exact (h S U hu).trans (Nat.add_le_add_left hle _)

/-- Sufficiency in Tutte's 2-factor criterion, for graphs with no isolated
vertices. The resulting simple graph uses the original vertex type. -/
theorem hasTwoFactor_of_criterion (G : SimpleGraph α) (hdeg : ∀ v, ∃ w, G.Adj v w)
    (hc : SatisfiesTwoFactorCriterion G) : HasTwoFactor G := by
  classical
  suffices ∃ M : (Factor.gadget G).Subgraph, M.IsPerfectMatching by
    obtain ⟨M,hm⟩ := this
    exact Factor.of_matching hm
  apply Factor.matching_of_no_reduced
  intro ι _ _ _ f h
  obtain ⟨S,U,g,hp⟩ := Factor.pattern hdeg h
  exact Factor.parity_contradiction hp h.toBad (coarsen hc S U hp.sub g hp.same)

/-- Every 1-tough WOW graph with κ ≥ 4 has a spanning 2-regular subgraph. -/
theorem wow199_one_tough_two_factor [Nontrivial α] (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card) :
    HasTwoFactor G :=
  hasTwoFactor_of_criterion G hconn.preconnected.exists_adj_of_nontrivial
    (wow199_one_tough_two_factor_criterion G hconn hκ hk ht)

end WOW199
