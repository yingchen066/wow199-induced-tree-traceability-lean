/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ChordalGeneralClosure
public import WOW199.TightCutLift

/-!
# Traceability at equality in the universal component bound

For any nonempty S with c(G − S) = |S| + 1 the two-pivot bound forces
|S| < 2κ. Every component is therefore a clique. The weighted branch
inequality makes it possible to use the protected-row construction even
when the attachments to these cliques are nonuniform.
-/

@[expose] public section
namespace WOW199
open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

lemma tight_column_degree (G : SimpleGraph α) (S : Finset α)
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    open scoped Classical in
    vertexConnectivity G ≤ (univ.filter fun x : ↥S => c ∈ compNbhd G S x.1).card := by
  classical
  apply (cgc_kappa_le_comp_deg G S hsep c).trans_eq
  symm
  exact card_bij (fun x _ => x.1)
    (fun x hx => mem_filter.mpr ⟨x.2,mem_compNbhd.mp (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun v hv => ⟨⟨v,(mem_filter.mp hv).1⟩,
       mem_filter.mpr ⟨mem_univ _,mem_compNbhd.mpr (mem_filter.mp hv).2⟩,rfl⟩)

/-- A nonempty tight cut has strictly fewer than twice the connectivity
many vertices, with no structural hypotheses on the cut. -/
theorem scattering_one_cut_lt_two_kappa (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hne : S.Nonempty)
    (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    S.card < 2 * vertexConnectivity G := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  set k := vertexConnectivity G
  have ht : largestInducedTreeSize G ≤ k+2 := by omega
  have hk := one_le_vertexConnectivity_of_connected hconn
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := htight.symm ▸
    Nat.succ_le_succ (card_pos.mpr hne)
  have hu : ∀ x ∈ S, (compNbhd G S x).card ≤ k+1 :=
    fun x hx => by have := nonClique_component_nbhd_bound G hκ S x hx; omega
  obtain ⟨hp,_,hd⟩ := componentNeighborhood_bounds G hconn hk ht S hu
  by_contra! hs
  let M := fun x : ↥S => compNbhd G S x.1
  let r := S.card - 2*k
  have hr : S.card = 2*k+r := by unfold r; omega
  have hlarge : TightCut.Large M k r := by
    refine ⟨hk, by rw [Fintype.card_coe, hr], ?_, tight_column_degree G S hsep,
      fun x => hu x.1 x.2, ?_, ?_, ?_⟩
    · change Fintype.card H.ConnectedComponent = _
      rw [← Nat.card_eq_fintype_card, htight, hr]
    · intro x y hx hdis
      have hne' : x.1 ≠ y.1 := by
        intro h
        have he : x = y := Subtype.ext h
        subst y
        have hem : M x = ∅ := disjoint_self.mp hdis
        rw [hem,card_empty] at hx
        omega
      have hb : (M x).card + (M y).card ≤ k-1+(k+1) := hd _ x.2 _ y.2 hne' hdis
      omega
    · intro x y _ hi
      by_cases he : x = y
      · subst y; simp
      · exact hp _ x.2 _ y.2 (fun h => he (Subtype.ext h))
          (.inr (not_disjoint_iff.mp hi |>.imp fun _ => mem_inter.mpr))
    · intro x y v hx hdis hxv hyv
      refine tightCut_bridge ht x.2 y.2 v.2 hx hdis ?_ hxv hyv
      intro ha
      have hdif := hp _ x.2 _ y.2 ha.ne (.inl ha)
      rw [sdiff_eq_self_of_disjoint hdis, sdiff_eq_self_of_disjoint hdis.symm] at hdif
      omega
  exact hlarge.impossible

omit [Nontrivial α] in
private lemma tight_branch (G : SimpleGraph α) (S : Finset α) (x : ↥S)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (T : Finset α)
    (hc : ∀ u ∈ T, ∃ hu : u ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u,hu⟩ = c)
    (ht : (G.induce ((insert x.1 T : Finset α) : Set α)).IsTree) :
    T.card ≤ compBranchWeight G S x.1 c := by
  unfold compBranchWeight
  apply le_csSup _ (show ∃ U : Finset α, U.card = T.card ∧ _ from ⟨T,rfl,hc,ht⟩)
  exact ⟨Fintype.card α, fun n ⟨U,hu,_⟩ => hu ▸ card_le_univ _⟩

omit [Nontrivial α] in
/-- Each contact with a clique costs one vertex of a branch, and each
contact missing part of the clique costs at least one more. -/
lemma clique_incidence_bound (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (D : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → Finset α)
    (hD : ∀ c u, u ∈ D c ↔ ∃ hu : u ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u,hu⟩ = c)
    (hcl : ∀ c, G.IsClique (D c : Set α)) :
    open scoped Classical in
    let M := fun x : ↥S => compNbhd G S x.1
    let F := fun x : ↥S => (M x).filter fun c => ∀ u ∈ D c, G.Adj x.1 u
    ∀ x, (M x).card + ((M x).card - (F x).card) ≤ vertexConnectivity G + 1 := by
  classical
  intro M F
  have hadj : ∀ x c, c ∈ M x → ∃ u ∈ D c, G.Adj x.1 u := by
    intro x c h
    obtain ⟨u,hu,ha⟩ := mem_compNbhd.mp h
    exact ⟨u.1,(hD _ _).mpr ⟨u.2,hu⟩,ha⟩
  intro x
  have hpt : ∀ c ∈ M x, 1 + (if c ∈ M x \ F x then 1 else 0 : ℕ) ≤
      compBranchWeight G S x.1 c := by
    intro c hcm
    obtain ⟨u,hu,hxu⟩ := hadj x c hcm
    have ht : (G.induce ((insert x.1 {u} : Finset α) : Set α)).IsTree :=
      isTree_induce_star _ _ (by simpa using hxu) (by
        intro a ha b hb hab
        exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)
    split
    · rename_i hmiss
      have hnot : ¬∀ v ∈ D c, G.Adj x.1 v :=
        fun h => (mem_sdiff.mp hmiss).2 (mem_filter.mpr ⟨hcm,h⟩)
      push Not at hnot
      obtain ⟨v,hv,hxv⟩ := hnot
      have hvu : v ≠ u := fun he => hxv (he.symm ▸ hxu)
      have hvx : v ≠ x.1 := fun he => ((hD _ _).mp hv).choose (he.symm ▸ x.2)
      have ht' := isTree_induce_insert_of_unique_adj ht
        (show v ∉ (insert x.1 {u} : Finset α) by simp [hvu,hvx])
        (mem_insert_of_mem (mem_singleton_self u)) (hcl c hv hu hvu) (by
          intro b hb ha
          rcases mem_insert.mp hb with rfl | hb
          · exact (hxv ha.symm).elim
          · exact mem_singleton.mp hb)
      rw [insert_comm] at ht'
      have hle := tight_branch G S x c {v,u} (by
        intro b hb
        apply (hD _ _).mp
        rcases mem_insert.mp hb with rfl | hb
        · exact hv
        · exact (mem_singleton.mp hb).symm ▸ hu) ht'
      rw [card_pair hvu] at hle
      exact hle
    · have hle := tight_branch G S x c {u} (by
        intro b hb
        rw [mem_singleton.mp hb]
        exact (hD _ _).mp hu) ht
      simpa using hle
  have hsum := (sum_le_sum hpt).trans (universal_branch_weight_bound G hκ S x.1 x.2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id,
    filter_mem_eq_inter, inter_eq_right.mpr sdiff_subset,
    card_sdiff_of_subset (show F x ⊆ M x from filter_subset _ _)] at hsum
  exact hsum

/-- WOWII 199 holds for every graph with a nonempty cut attaining the
traceability component bound, including non-clique cuts and nonuniform attachments. -/
theorem wow199_traceable_of_scattering_one (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hne : S.Nonempty)
    (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  by_cases hk : k < 2
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
  have hs := scattering_one_cut_lt_two_kappa G hconn hκ S hne htight
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hc : Fintype.card H.ConnectedComponent = S.card+1 := by
    rw [← Nat.card_eq_fintype_card]; exact htight
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card,hc]; exact Nat.succ_le_succ (card_pos.mpr hne)
  let D (c : H.ConnectedComponent) := univ.filter fun u =>
    ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c
  have hD : ∀ c u, u ∈ D c ↔ ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c := by
    intro c u; simp [D]
  have hcl : ∀ c, G.IsClique (D c : Set α) := by
    intro c u hu v hv huv
    exact scattering_one_small_cut_all_cliques G hconn hκ S hne hs htight c
      ((hD _ _).mp hu) ((hD _ _).mp hv) huv
  let M := fun x : ↥S => compNbhd G S x.1
  let F := fun x : ↥S => (M x).filter fun c => ∀ u ∈ D c, G.Adj x.1 u
  have hadj : ∀ x c, c ∈ M x → ∃ u ∈ D c, G.Adj x.1 u := by
    intro x c h
    obtain ⟨u,hu,ha⟩ := mem_compNbhd.mp h
    exact ⟨u.1,(hD _ _).mpr ⟨u.2,hu⟩,ha⟩
  have hw := clique_incidence_bound G hκ S D hD hcl
  obtain ⟨a,N,hN,hfull,hham⟩ := TightCut.protected_cycle (k := k) (by omega)
    (by rw [Fintype.card_coe]; exact hs) (by rw [Fintype.card_coe]; exact hc)
    M F (fun _ => filter_subset _ _) hw (tight_column_degree G S hsep)
  refine TightCut.lift_cycle (by rw [← Nat.card_eq_fintype_card]; exact hsep)
    D ?_ hcl ?_ ?_ ?_ a N ?_ hham
  · intro c
    obtain ⟨v,hv⟩ := Quot.exists_rep c
    exact ⟨v.1,(hD _ _).mpr ⟨v.2,hv⟩⟩
  · intro c
    exact Finset.disjoint_left.mpr fun u hu => ((hD _ _).mp hu).choose
  · intro c d hcd
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨_,h1⟩ := (hD _ _).mp hu
    obtain ⟨_,h2⟩ := (hD _ _).mp hv
    exact hcd (h1.symm.trans h2)
  · intro u hu
    exact ⟨_,(hD _ _).mpr ⟨hu,rfl⟩⟩
  · intro x c hcx
    exact ⟨hadj x c (hN x hcx),fun hne' => (mem_filter.mp (hfull x hne' hcx)).2⟩

end WOW199
