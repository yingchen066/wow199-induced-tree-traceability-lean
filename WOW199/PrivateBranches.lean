/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.MaximalCut

/-!
# Private branches of two adjacent cut vertices

If the symmetric difference of the rows of an adjacent pair is as
large as possible, each private column has branch weight one. This
excludes a row of degree κ−1 with a heavy column from being disjoint
from any row of degree κ+1.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} {x y : α}

private lemma add_private_leaves
    (U : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hU : ∀ c ∈ U, (c ∈ compNbhd G S x ∧ c ∉ compNbhd G S y) ∨
      (c ∈ compNbhd G S y ∧ c ∉ compNbhd G S x))
    (T : Finset α) (ht : (G.induce (T : Set α)).IsTree)
    (hxt : x ∈ T) (hyt : y ∈ T) (hs : ∀ u ∈ T, u ∈ S → u = x ∨ u = y)
    (hdis : ∀ u ∈ T, ∀ hu : u ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u,hu⟩ ∉ U) :
    T.card + U.card ≤ largestInducedTreeSize G := by
  induction U using Finset.induction_on generalizing T with
  | empty => simpa using card_le_largestInducedTreeSize ht
  | @insert c U hc ih =>
    let H := G.induce ((S : Set α)ᶜ)
    obtain ⟨a,hat,v,hvc,hav,huniq⟩ : ∃ a ∈ T, ∃ v : ↥((S : Set α)ᶜ),
        H.connectedComponentMk v = c ∧ G.Adj a v.1 ∧
        ∀ w ∈ T, w ∈ S → G.Adj v.1 w → w = a := by
      rcases hU c (mem_insert_self _ _) with ⟨ha,hb⟩|⟨ha,hb⟩
      · obtain ⟨v,hv,hxv⟩ := mem_compNbhd.mp ha
        refine ⟨x,hxt,v,hv,hxv,fun w hw hws h => ?_⟩
        exact (hs w hw hws).resolve_right fun e =>
          hb (mem_compNbhd.mpr ⟨v,hv,e ▸ h.symm⟩)
      · obtain ⟨v,hv,hyv⟩ := mem_compNbhd.mp ha
        refine ⟨y,hyt,v,hv,hyv,fun w hw hws h => ?_⟩
        exact (hs w hw hws).resolve_left fun e =>
          hb (mem_compNbhd.mpr ⟨v,hv,e ▸ h.symm⟩)
    have hv : v.1 ∉ T := fun h =>
      hdis _ h v.2 (mem_insert.mpr (.inl hvc))
    have hnew := isTree_induce_insert_of_unique_adj ht hv hat hav.symm (by
      intro w hw h
      by_cases hws : w ∈ S
      · exact huniq w hw hws h
      have he : H.connectedComponentMk ⟨w,hws⟩ = c :=
        (ConnectedComponent.sound (show H.Adj ⟨w,hws⟩ v from h.symm).reachable).trans hvc
      exact (hdis _ hw hws (mem_insert.mpr (.inl he))).elim)
    have hh := ih (fun d hd => hU _ (mem_insert_of_mem hd)) (insert v.1 T) hnew
      (mem_insert_of_mem hxt) (mem_insert_of_mem hyt) (by
        intro u hu hsu
        rcases mem_insert.mp hu with rfl|hu'
        · exact (v.2 hsu).elim
        · exact hs u hu' hsu) (by
        intro u hu hu' huU
        rcases mem_insert.mp hu with rfl|hu
        · exact hc (hvc ▸ huU)
        · exact hdis u hu hu' (mem_insert_of_mem huU))
    rw [card_insert_of_notMem hv] at hh
    rw [card_insert_of_notMem hc]
    omega

/-- Equality in the adjacent-pair difference bound leaves room for
only one vertex from each component private to one endpoint. -/
lemma private_branch_one (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y)
    (he : (compNbhd G S x \ compNbhd G S y).card +
      (compNbhd G S y \ compNbhd G S x).card = vertexConnectivity G)
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hc : c ∈ compNbhd G S x) (hc' : c ∉ compNbhd G S y) :
    compBranchWeight G S x c ≤ 1 := by
  let A := compNbhd G S x \ compNbhd G S y
  let B := compNbhd G S y \ compNbhd G S x
  let U := (A ∪ B).erase c
  have hdis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hcU : c ∈ A ∪ B := mem_union_left _ (mem_sdiff.mpr ⟨hc,hc'⟩)
  have hU : U.card + 1 = vertexConnectivity G := by
    unfold U
    rw [card_erase_add_one hcU,card_union_of_disjoint hdis]
    exact he
  unfold compBranchWeight
  apply csSup_le
  · obtain ⟨v,hv,ha⟩ := mem_compNbhd.mp hc
    refine ⟨1,{v.1},card_singleton _,?_,?_⟩
    · intro u hu
      rw [mem_singleton.mp hu]
      exact ⟨v.2,hv⟩
    · exact isTree_induce_star _ _ (by simpa using ha) (by
        intro a ha b hb hab
        exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)
  rintro n ⟨T,rfl,ht,htree⟩
  have hts : ∀ v ∈ T, v ∉ S := fun v hv => (ht _ hv).choose
  have hyn : y ∉ insert x T := fun h =>
    hts _ ((mem_insert.mp h).resolve_left hxy.ne.symm) hy
  have htree' := isTree_induce_insert_of_unique_adj htree hyn (mem_insert_self _ _) hxy.symm (by
    intro w hw hw'
    exact (mem_insert.mp hw).resolve_right fun h =>
      hc' (mem_compNbhd.mpr ⟨⟨w,hts _ h⟩,(ht w h).choose_spec,hw'⟩))
  have hh := add_private_leaves (G := G) (S := S) (x := x) (y := y) U (by
      intro d hd
      exact (mem_union.mp (mem_of_mem_erase hd)).imp mem_sdiff.mp mem_sdiff.mp)
    _ htree' (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
    (by
      intro w hw hws
      rcases mem_insert.mp hw with h|h
      · exact .inr h
      · exact .inl ((mem_insert.mp h).resolve_right fun hg => hts _ hg hws))
    (by
      intro w hw hws hu
      have hw' := (mem_insert.mp hw).resolve_left fun h => hws (h.symm ▸ hy)
      have hw'' := (mem_insert.mp hw').resolve_left fun h => hws (h.symm ▸ hx)
      exact (mem_erase.mp hu).1 (ht w hw'').choose_spec)
  rw [card_insert_of_notMem hyn,card_insert_of_notMem (show x ∉ T from fun h => hts _ h hx)] at hh
  omega


/-- Every column touched by a row of degree κ−1 avoiding a full row
has an attachment of branch weight one. -/
theorem disjoint_extreme_branch_one (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (hx : x ∈ S) (hy : y ∈ S)
    (hfx : (compNbhd G S x).card = vertexConnectivity G + 1)
    (hly : (compNbhd G S y).card + 1 = vertexConnectivity G)
    (hd : Disjoint (compNbhd G S x) (compNbhd G S y))
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hc : c ∈ compNbhd G S y) :
    ∃ u ∈ S, c ∈ compNbhd G S u ∧ compBranchWeight G S u c ≤ 1 := by
  set k := vertexConnectivity G
  let M := compNbhd G S
  have hmax : ∀ u ∈ S, (M u).card ≤ k+1 :=
    fun u hu => by have := nonClique_component_nbhd_bound G hκ S u hu; unfold M; omega
  obtain ⟨hs,hstrict,hfar⟩ := componentNeighborhood_bounds_with_bridge G hconn
    (by omega : 1 ≤ k) (by omega) S hmax
  have hne : x ≠ y := by intro he; subst x; omega
  obtain ⟨z,hz,hfz,hzy⟩ := (hfar _ hx _ hy hne hd).2 rfl hfx hly
  have hzx : ¬ Disjoint (M z) (M x) := by
    intro h
    by_cases he : z = x
    · subst z
      have : M x = ∅ := disjoint_self.mp h
      change (M x).card = _ at hfx
      rw [this,card_empty] at hfx
      omega
    have := (hfar _ hz _ hx he h).1
    omega
  have hzx' : k+2 ≤ 2*(M z ∩ M x).card := by
    by_cases he : z = x
    · subst z
      rw [inter_self]
      change (M x).card = _ at hfx
      omega
    have h := hs z hz x hx he (.inr (not_disjoint_iff.mp hzx |>.imp fun _ => mem_inter.mpr))
    have h₁ := card_inter_add_card_sdiff (M z) (M x)
    have h₂ := card_inter_add_card_sdiff (M x) (M z)
    rw [inter_comm] at h₂
    unfold M at *
    omega
  have hle : (M z ∩ M x).card ≤ (M z \ M y).card := by
    apply card_le_card
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_inter.mp hu).1,disjoint_left.mp hd (mem_inter.mp hu).2⟩
  have hyz : y ≠ z := by intro he; subst y; omega
  have hi : (M y ∩ M z).Nonempty := not_disjoint_iff.mp (show ¬ Disjoint (M y) (M z) from fun h => hzy h.symm) |>.imp fun _ => mem_inter.mpr
  have heq : (M y \ M z).card + (M z \ M y).card = k := by
    have h := hs _ hy _ hz hyz (.inr hi)
    have h₁ := card_inter_add_card_sdiff (M y) (M z)
    have h₂ := card_inter_add_card_sdiff (M z) (M y)
    rw [inter_comm] at h₂
    unfold M at *
    omega
  have ha : G.Adj y z := by
    by_contra hn
    have := hstrict _ hy _ hz hyz hn hi
    unfold M at *
    omega
  by_cases hcz : c ∈ M z
  · have hwt := Equality.branch_room hκ hz hcz
    exact ⟨z,hz,hcz,by omega⟩
  exact ⟨y,hy,hc,private_branch_one hκ hy hz ha heq hc hcz⟩

end WOW199
