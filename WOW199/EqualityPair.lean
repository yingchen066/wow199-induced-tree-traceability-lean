/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EqualityCut

/-!
# How a pair of components meets an equality cut

At least one of any two columns meets a full row, or both meet
the same row of degree k. The columns may coincide. In particular,
there cannot be two non-clique components.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
open scoped Classical

namespace Equality

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k : ℕ}

private lemma pair_tight (hs : Fintype.card X ≤ 2*k) (he : Fintype.card Y = Fintype.card X)
    (hl : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card)
    (c d : Y) (hn : ∀ x, (M x).card + (if c ∈ M x then 1 else 0) +
      (if d ∈ M x then 1 else 0) ≤ k+1) :
    Fintype.card X = 2*k ∧ (∑ x, (M x).card) = Fintype.card X*k ∧
    ∀ x, (M x).card + (if c ∈ M x then 1 else 0) + (if d ∈ M x then 1 else 0) = k+1 := by
  let f := fun x => (M x).card + (if c ∈ M x then 1 else 0) + (if d ∈ M x then 1 else 0)
  have h₁ : Fintype.card X*k ≤ ∑ x, (M x).card := by
    rw [TightCut.total]
    simpa [he] using sum_le_sum (s := univ) fun c _ => hl c
  have h₂ : ∑ x, f x = (∑ x, (M x).card) + (univ.filter fun x => c ∈ M x).card +
      (univ.filter fun x => d ∈ M x).card := by simp only [f,sum_add_distrib,sum_boole,Nat.cast_id]
  have h₃ := sum_le_sum (s := univ) (f := f) fun x _ => hn x
  rw [sum_const,card_univ,smul_eq_mul,mul_add,mul_one] at h₃
  have := hl c
  have := hl d
  refine ⟨by omega,by omega,fun x => ?_⟩
  by_contra! h
  have h₄ := sum_lt_sum (s := univ) (f := f) (fun v _ => hn v)
    ⟨x,mem_univ _,lt_of_le_of_ne (hn x) h⟩
  rw [sum_const,card_univ,smul_eq_mul,mul_add,mul_one] at h₄
  omega

private lemma disjoint_partner (hs : Fintype.card X = 2*k) (he : Fintype.card Y = Fintype.card X)
    (hl : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card)
    (ht : (∑ x, (M x).card) = Fintype.card X*k)
    (x : X) (hx : (M x).card = k+1) (hk : 4 ≤ k)
    (hn : ∀ v, ¬ Disjoint (M x) (M v) → (M v).card + 1 ≤ 2*(M x ∩ M v).card) :
    ∃ v, Disjoint (M x) (M v) := by
  classical
  by_contra! ha
  let U := univ \ M x
  have hu : U.card + 1 = k := by
    have := card_sdiff_add_card_eq_card (subset_univ (M x))
    rw [card_univ,he,hs,hx] at this
    unfold U
    omega
  have hpt : ∀ v, 2*(U ∩ M v).card + 1 + (if v = x then k else 0) ≤ (M v).card := by
    intro v
    by_cases hv : v = x
    · subst v
      rw [disjoint_iff_inter_eq_empty.mp (show Disjoint U (M x) from sdiff_disjoint),
        card_empty,hx,ite_eq_left rfl]
      omega
    have heq : U ∩ M v = M v \ M x := by ext; simp [U,and_comm]
    rw [heq,ite_eq_right hv]
    have := hn v (ha v)
    have hh := card_sdiff_add_card_inter (M v) (M x)
    rw [inter_comm] at hh
    omega
  have hh := sum_le_sum (s := univ) fun v _ => hpt v
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one,
    sum_ite_eq',mem_univ,ite_true,ht,hs] at hh
  have hd := sum_le_sum (s := U) fun c _ => hl c
  rw [← TightCut.count_columns, sum_const, smul_eq_mul] at hd
  linarith only [hd,hh,congrArg (· * k) hu,hk]

end Equality

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- For any two components of an equality cut, some row meets k+1 components
including one of them, or some row meets k components including both. -/
theorem wow199_equality_cut_pair (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α) (hs : 2 ≤ S.card)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    (c d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    let k := vertexConnectivity G
    ∃ x ∈ S, ((compNbhd G S x).card = k+1 ∧
        (c ∈ compNbhd G S x ∨ d ∈ compNbhd G S x)) ∨
      ((compNbhd G S x).card = k ∧ c ∈ compNbhd G S x ∧ d ∈ compNbhd G S x) := by
  classical
  intro k
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M := fun x : ↥S => compNbhd G S x.1
  have hk' : 4 ≤ k := hk
  have hc : Fintype.card H.ConnectedComponent = Fintype.card ↥S := by
    rw [← Nat.card_eq_fintype_card, he, Fintype.card_coe]
  have hsize : Fintype.card ↥S ≤ 2*k := by
    rw [Fintype.card_coe]
    exact wow199_equality_cut_size G hconn hκ hk S he
  have hl : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card :=
    tight_column_degree G S (by omega)
  have hu : ∀ x ∈ S, (compNbhd G S x).card ≤ k+1 :=
    fun x hx => by have := nonClique_component_nbhd_bound G hκ S x hx; unfold k; omega
  by_contra! hn
  have hpt : ∀ x, (M x).card + (if c ∈ M x then 1 else 0) +
      (if d ∈ M x then 1 else 0) ≤ k+1 := by
    intro x
    have hh := hn x.1 x.2
    have hle := hu x.1 x.2
    unfold M
    split_ifs <;> grind
  obtain ⟨hs',ht,htight⟩ := Equality.pair_tight hsize hc hl c d hpt
  have ht' : largestInducedTreeSize G ≤ k+2 := by unfold k; omega
  obtain ⟨hp,_,hf⟩ := componentNeighborhood_bounds_with_bridge G hconn
    (by omega : 1 ≤ k) ht' S hu
  have hpart : ∀ x, (M x).card = k+1 → ∃ y, Disjoint (M x) (M y) := by
    intro x hx
    apply Equality.disjoint_partner hs' hc hl ht x hx hk'
    intro y hi
    by_cases hh : x = y
    · subst y; rw [inter_self, hx]; omega
    have hh' : (M x \ M y).card + (M y \ M x).card ≤ k :=
      hp _ x.2 _ y.2 (fun h => hh (Subtype.ext h))
        (.inr ((not_disjoint_iff.mp hi).imp fun _ => mem_inter.mpr))
    have := card_sdiff_add_card_inter (M x) (M y)
    have h₂ := card_sdiff_add_card_inter (M y) (M x)
    rw [inter_comm] at h₂
    omega
  have hinfo : ∀ x y, (M x).card = k+1 → Disjoint (M x) (M y) →
      (M y).card + 1 = k ∧ c ∈ M y ∧ x.1 ≠ y.1 := by
    intro x y hx hdis
    have hne : x.1 ≠ y.1 := by
      intro h
      obtain rfl := Subtype.ext h
      have hh : M x = ∅ := disjoint_self.mp hdis
      rw [hh,card_empty] at hx
      omega
    have hh : (M x).card + (M y).card ≤ k-1+(k+1) :=
      (hf _ x.2 _ y.2 hne hdis).1
    have := htight y
    have hcy : c ∈ M y := by
      by_contra hn'
      rw [ite_eq_right hn'] at this
      split at this <;> omega
    refine ⟨?_,hcy,hne⟩
    split_ifs at this <;> omega
  obtain ⟨x,hx⟩ : ∃ x, (M x).card = k+1 := by
    by_contra! ha
    have hr : ∀ u ∈ S, (compNbhd G S u).card ≤ k := by
      intro u hv
      have hh : (compNbhd G S u).card ≠ k+1 := ha ⟨u,hv⟩
      have := hu u hv
      omega
    have hh := wow199_component_bound_of_no_full_row G hconn hκ (by omega) S hr
    dsimp only at hh
    rw [he] at hh
    change k*S.card + 1 ≤ (k-1)*S.card+2*k at hh
    rw [Fintype.card_coe] at hs'
    have heq : k-1+1 = k := by omega
    linarith only [hh,hs',congrArg (· * S.card) heq]
  obtain ⟨y,hxy⟩ := hpart x hx
  obtain ⟨hy,hcy,hne⟩ := hinfo x y hx hxy
  obtain ⟨u,hu',huz,huy⟩ := (hf _ x.2 _ y.2 hne hxy).2 rfl hx hy
  let z : ↥S := ⟨u,hu'⟩
  have hz : (M z).card = k+1 := huz
  obtain ⟨v,hzv⟩ := hpart z hz
  obtain ⟨hv,hcv,_⟩ := hinfo z v hz hzv
  have ht₀ : (M v).card + 2 ≤ (M y).card := by
    refine tightCut_bridge ht' z.2 v.2 y.2 hz hzv ?_ huy
      (not_disjoint_iff.mpr ⟨c,hcv,hcy⟩)
    intro ha
    have hdif := hp _ z.2 _ v.2 ha.ne (.inl ha)
    rw [sdiff_eq_self_of_disjoint hzv,sdiff_eq_self_of_disjoint hzv.symm] at hdif
    omega
  omega


/-- A clique component with some row of degree at least k that is
adjacent to every vertex of that component. -/
def HasCompleteAttachment (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Prop :=
  let D := {v : α | ∃ hv : v ∉ S,
    (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = c}
  G.IsClique D ∧ ∃ x ∈ S, vertexConnectivity G ≤ (compNbhd G S x).card ∧
    ∀ v ∈ D, G.Adj x v

namespace Equality

variable {G : SimpleGraph α} {S : Finset α} {x : α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}

omit [Nontrivial α] in
lemma branch_le (T : Finset α)
    (hc : ∀ v ∈ T, ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = c)
    (ht : (G.induce ((insert x T : Finset α) : Set α)).IsTree) :
    T.card ≤ compBranchWeight G S x c := by
  unfold compBranchWeight
  apply le_csSup _ (show ∃ U : Finset α, U.card = T.card ∧ _ from ⟨T,rfl,hc,ht⟩)
  exact ⟨Fintype.card α,fun n ⟨U,hu,_⟩ => hu ▸ card_le_univ _⟩

omit [Nontrivial α] in
lemma branch_one (ha : c ∈ compNbhd G S x) :
    1 ≤ compBranchWeight G S x c := by
  obtain ⟨u,hu,hxu⟩ := mem_compNbhd.mp ha
  simpa only [card_singleton] using branch_le (G := G) (x := x) (c := c) {u.1}
    (by intro v hv; rw [mem_singleton.mp hv]; exact ⟨u.2,hu⟩)
    (isTree_induce_star _ _ (by simpa using hxu) (by
      intro a ha b hb hab
      exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim))

omit [Nontrivial α] in
lemma branch_one_complete (hx : x ∈ S)
    (ha : c ∈ compNbhd G S x) (hw : compBranchWeight G S x c ≤ 1) :
    let D := {v : α | ∃ hv : v ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = c}
    G.IsClique D ∧ ∀ v ∈ D, G.Adj x v := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let D := {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v,hv⟩ = c}
  have hpair : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ¬(G.induce ((insert x {u,v} : Finset α) : Set α)).IsTree := by
    intro u hu v hv hne ht
    have hh := branch_le (G := G) (x := x) (c := c) {u,v} (by
      intro w h
      rcases mem_insert.mp h with rfl | h
      · exact hu
      · exact (mem_singleton.mp h).symm ▸ hv) ht
    rw [card_pair hne] at hh
    omega
  have hadj : ∀ v ∈ D, G.Adj x v := by
    intro v hv
    obtain ⟨a,hac,hxa⟩ := mem_compNbhd.mp ha
    obtain ⟨hvs,hvc⟩ := hv
    obtain ⟨p⟩ := ConnectedComponent.exact (hac.trans hvc.symm)
    have hh : ∀ {u w}, H.Walk u w → H.connectedComponentMk u = c →
        G.Adj x u.1 → G.Adj x w.1 := by
      intro u w q
      induction q with
      | nil => exact fun _ h => h
      | @cons u b w hub q ih =>
        intro huc hxu
        have hbc : H.connectedComponentMk b = c :=
          (ConnectedComponent.sound hub.reachable).symm.trans huc
        apply ih hbc
        by_contra hxb
        have hbu : b.1 ≠ u.1 := (show G.Adj u.1 b.1 from hub).ne.symm
        have hbx : b.1 ≠ x := fun he => b.2 (he.symm ▸ hx)
        have ht : (G.induce ((insert x {u.1} : Finset α) : Set α)).IsTree :=
          isTree_induce_star _ _ (by simpa using hxu) (by
            intro a ha b hb hab
            exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)
        have ht' := isTree_induce_insert_of_unique_adj ht
          (show b.1 ∉ (insert x {u.1} : Finset α) by simp [hbu,hbx])
          (mem_insert_of_mem (mem_singleton_self u.1)) (show G.Adj b.1 u.1 from hub.symm)
          (by intro a ha hba
              rcases mem_insert.mp ha with rfl | ha
              · exact (hxb hba.symm).elim
              · exact mem_singleton.mp ha)
        rw [insert_comm] at ht'
        exact hpair b.1 ⟨b.2,hbc⟩ u.1 ⟨u.2,huc⟩ hbu ht'
    exact hh p hac hxa
  refine ⟨?_,hadj⟩
  intro a ha b hb hab
  by_contra hn
  apply hpair a ha b hb hab
  apply isTree_induce_star
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hadj _ ha
    · rw [mem_singleton.mp hu]
      exact hadj _ hb
  · intro u hu v hv huv e
    simp only [mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact huv rfl
    · exact hn e
    · exact hn e.symm
    · exact huv rfl


omit [Nontrivial α] in
lemma complete (hx : x ∈ S) (hdeg : vertexConnectivity G ≤ (compNbhd G S x).card)
    (ha : c ∈ compNbhd G S x) (hw : compBranchWeight G S x c ≤ 1) :
    HasCompleteAttachment G S c := by
  obtain ⟨hcl,hadj⟩ := branch_one_complete hx ha hw
  exact ⟨hcl,x,hx,hdeg,hadj⟩

omit [Nontrivial α] in
lemma branch_room (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hx : x ∈ S) (hc : c ∈ compNbhd G S x) :
    (compNbhd G S x).card + compBranchWeight G S x c ≤ vertexConnectivity G + 2 := by
  classical
  have hh := universal_branch_weight_bound G hκ S x hx
  rw [← add_sum_erase _ _ hc] at hh
  have hle := sum_le_sum (s := (compNbhd G S x).erase c) fun _ hi =>
    branch_one (G := G) (x := x) (mem_of_mem_erase hi)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hc] at hle
  omega

end Equality

/-- Every component can be reached from a row of degree at least k
at which its induced branch has at most two additional vertices. -/
theorem wow199_equality_cut_branch (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α) (hs : 2 ≤ S.card)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    ∃ x ∈ S, vertexConnectivity G ≤ (compNbhd G S x).card ∧
      c ∈ compNbhd G S x ∧ compBranchWeight G S x c ≤ 2 := by
  obtain ⟨x,hx,hx'⟩ := wow199_equality_cut_pair G hconn hκ hk S hs he c c
  have hdeg : vertexConnectivity G ≤ (compNbhd G S x).card := by omega
  have hc : c ∈ compNbhd G S x := hx'.elim (fun h => h.2.elim id id) (fun h => h.2.1)
  have := Equality.branch_room hκ hx hc
  exact ⟨x,hx,hdeg,hc,by omega⟩

/-- At most one component of an equality cut can fail to be a clique
completely adjacent to some vertex in the cut meeting at least k components. -/
theorem wow199_equality_cut_attachments (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α) (hs : 2 ≤ S.card)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    (c d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) (hne : c ≠ d) :
    HasCompleteAttachment G S c ∨ HasCompleteAttachment G S d := by
  classical
  obtain ⟨x,hx,hx'⟩ := wow199_equality_cut_pair G hconn hκ hk S hs he c d
  have hdeg : vertexConnectivity G ≤ (compNbhd G S x).card := by omega
  rcases hx' with ⟨hh,hc|hd⟩|⟨hh,hc,hd⟩
  · exact Or.inl (Equality.complete hx hdeg hc (by have := Equality.branch_room hκ hx hc; omega))
  · exact Or.inr (Equality.complete hx hdeg hd (by have := Equality.branch_room hκ hx hd; omega))
  by_contra! ha
  have hwc : 2 ≤ compBranchWeight G S x c :=
    Nat.le_of_not_lt fun h => ha.1 (Equality.complete hx hdeg hc (by omega))
  have hwd : 2 ≤ compBranchWeight G S x d :=
    Nat.le_of_not_lt fun h => ha.2 (Equality.complete hx hdeg hd (by omega))
  have hpt : ∀ u ∈ compNbhd G S x,
      1 + (if u = c then 1 else 0) + (if u = d then 1 else 0) ≤ compBranchWeight G S x u := by
    intro u hu
    by_cases huc : u = c
    · subst u; rw [ite_eq_left rfl, ite_eq_right hne]; omega
    rw [ite_eq_right huc]
    by_cases hud : u = d
    · subst u; rw [ite_eq_left rfl]; omega
    rw [ite_eq_right hud]
    exact Equality.branch_one hu
  have hle := (sum_le_sum hpt).trans (universal_branch_weight_bound G hκ S x hx)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    sum_ite_eq', sum_ite_eq', ite_eq_left hc, ite_eq_left hd] at hle
  omega

end WOW199
