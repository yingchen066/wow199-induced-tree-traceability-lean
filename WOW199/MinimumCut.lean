/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.AlphaK3Subcases
public import WOW199.CutIncidence
public import WOW199.PrescribedCycle

/-!
# Equality cuts with no row meeting κ+1 components

Suppose deleting s vertices leaves s components, s ≥ 2, and each cut
vertex meets at most κ of them. The incidence graph is then κ-regular
and s < 2κ. Two columns have a common row, so at most one column can
be a non-clique. Reserve that column for the ends of the path and
force the two required incidences in a Hamiltonian cycle.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
namespace MinimumCut
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

omit [DecidableEq α] in
lemma append_chain {L R : List α} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (h : ∀ (hL : L ≠ []) (hR : R ≠ []), G.Adj (L.getLast hL) (R.head hR)) :
    (L ++ R).IsChain G.Adj := by
  apply List.isChain_append.mpr
  refine ⟨hl,hr,?_⟩
  by_cases hL : L = []
  · simp [hL]
  by_cases hR : R = []
  · simp [hR]
  simpa [List.getLast?_eq_some_getLast hL,List.head?_eq_some_head hR] using h hL hR

private lemma regular {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} (M : X → Finset Y) (hs : Fintype.card X = Fintype.card Y)
    (hr : ∀ x, (M x).card ≤ k)
    (hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card) :
    (∀ x, (M x).card = k) ∧ (∀ c, (univ.filter fun x => c ∈ M x).card = k) := by
  have he := TightCut.total M
  have hl := sum_le_sum (s := univ) (fun c _ => hc c)
  have hu := sum_le_sum (s := univ) (fun x _ => hr x)
  rw [sum_const, smul_eq_mul, card_univ] at hl hu
  rw [hs] at hu
  constructor
  · intro x
    by_contra h
    have ht := sum_lt_sum (s := univ) (fun v _ => hr v)
      ⟨x,mem_univ _,lt_of_le_of_ne (hr x) h⟩
    rw [sum_const,smul_eq_mul,card_univ,hs,he] at ht
    exact (not_lt.mpr hl) ht
  · intro c
    by_contra h
    have ht := sum_lt_sum (s := univ) (fun v _ => hc v)
      ⟨c,mem_univ _,lt_of_le_of_ne (hc c) (Ne.symm h)⟩
    rw [sum_const,smul_eq_mul,card_univ,← he] at ht
    exact (not_lt.mpr hu) ht

private lemma passage (D S : Finset α) (hcl : G.IsClique (D : Set α)) (hds : Disjoint D S)
    (hsee : ∀ x ∈ S, ∃ u ∈ D, G.Adj x u)
    (hnb : ∀ d ∈ D, ∀ z, G.Adj d z → z ∈ D ∨ z ∈ S)
    (hcut : ∀ A R : Finset α, A ⊆ D → A.Nonempty → R ⊆ D ∪ S → Disjoint A R →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ R) → S.card ≤ R.card)
    (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ B : List α, ∃ hb : B ≠ [], B.Nodup ∧ B.IsChain G.Adj ∧
      (∀ u, u ∈ B ↔ u ∈ D) ∧ G.Adj x (B.head hb) ∧ G.Adj (B.getLast hb) y := by
  classical
  obtain ⟨u,hu,hxu⟩ := hsee x hx
  obtain ⟨v,hv,hyv⟩ := hsee y hy
  by_cases he : D = {u}
  · have hvu : v = u := mem_singleton.mp (he ▸ hv)
    subst v
    exact ⟨[u],by simp,by simp,by simp,by simp [he],hxu,hyv.symm⟩
  obtain ⟨a,ha,b,hb,hab,hxa,hyb⟩ : ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ G.Adj x a ∧ G.Adj y b := by
    by_cases hne : u ≠ v
    · exact ⟨u,hu,v,hv,hne,hxu,hyv⟩
    push Not at hne; subst v
    by_contra! hno
    have hd : (D.erase u).Nonempty := by
      by_contra! h
      exact he (by simpa [h] using (insert_erase hu).symm)
    let R := insert u ((S.erase x).erase y)
    have hle := hcut (D.erase u) R (erase_subset _ _) hd
      (insert_subset (mem_union_left _ hu) (fun _ h =>
        mem_union_right _ (mem_of_mem_erase (mem_of_mem_erase h))))
      (by
        apply Finset.disjoint_left.mpr
        intro a ha hr
        rcases mem_insert.mp hr with rfl | hm
        · exact (ne_of_mem_erase ha) rfl
        · exact Finset.disjoint_left.mp hds (mem_of_mem_erase ha)
            (mem_of_mem_erase (mem_of_mem_erase hm)))
      (by
        intro a ha w haw
        by_cases hwu : w = u
        · exact .inr (hwu.symm ▸ mem_insert_self _ _)
        rcases hnb a (mem_of_mem_erase ha) w haw with hw | hw
        · exact .inl (mem_erase.mpr ⟨hwu,hw⟩)
        have hwx : w ≠ x := by
          intro heq; subst w
          exact hno a (mem_of_mem_erase ha) u hu (ne_of_mem_erase ha) haw.symm hyv
        have hwy : w ≠ y := by
          intro heq; subst w
          exact hno u hu a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm hxu haw.symm
        exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨hwy,mem_erase.mpr ⟨hwx,hw⟩⟩)))
    have hcard := card_insert_le u ((S.erase x).erase y)
    have hy' := mem_erase.mpr ⟨hxy.symm,hy⟩
    rw [card_erase_of_mem hy',card_erase_of_mem hx] at hcard
    have hs := card_pos.mpr (show (S.erase x).Nonempty from ⟨y,hy'⟩)
    rw [card_erase_of_mem hx] at hs
    unfold R at hle
    omega
  let B := a :: (((D.erase a).erase b).toList ++ [b])
  have hbn : B.Nodup := by
    simp [B,List.nodup_append,hab,Finset.nodup_toList]
    exact fun _ h _ _ => h
  have hbm : ∀ u, u ∈ B ↔ u ∈ D := by
    intro w
    simp only [B,List.mem_cons,List.mem_append,mem_toList,mem_erase]
    grind
  refine ⟨B,by simp [B],hbn,?_,hbm,hxa,?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    exact hcl ((hbm _).mp (List.getElem_mem _)) ((hbm _).mp (List.getElem_mem _))
      (fun h => by have := (List.Nodup.getElem_inj_iff hbn).mp h; omega)
  · simpa [B] using hyb.symm


private lemma stitch [Nonempty α] (S D : Finset α)
    (hsize : 2 ≤ S.card)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ L : List α, ∃ hl : L ≠ [], L.Nodup ∧ L.IsChain G.Adj ∧
        (∀ u, u ∈ L ↔ u ∉ D) ∧ L.head hl = x ∧ L.getLast hl = y)
    (hcover :
      (∃ (Q : List α) (hQ : Q ≠ []) (x : α), x ∈ S ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
        (∀ u, u ∈ Q ↔ u ∈ D) ∧ G.Adj x (Q.head hQ)) ∨
      (∃ (P Q : List α) (hp : P ≠ []) (hq : Q ≠ []) (x y : α),
        x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ P.Nodup ∧ Q.Nodup ∧
        P.IsChain G.Adj ∧ Q.IsChain G.Adj ∧ (∀ u, u ∈ P → u ∉ Q) ∧
        (∀ u, (u ∈ P ∨ u ∈ Q) ↔ u ∈ D) ∧ G.Adj x (P.head hp) ∧ G.Adj y (Q.head hq))) :
    HasHamiltonianPath G := by
  obtain ⟨P,Q,hp,x,y,hx,hy,hxy,hpn,hqn,hpc,hqc,hdis,hmem,hxp,hyq⟩ :
      ∃ (P Q : List α) (hp : P ≠ []) (x y : α), x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
        P.Nodup ∧ Q.Nodup ∧ P.IsChain G.Adj ∧ Q.IsChain G.Adj ∧
        (∀ u, u ∈ P → u ∉ Q) ∧ (∀ u, (u ∈ P ∨ u ∈ Q) ↔ u ∈ D) ∧
        G.Adj x (P.head hp) ∧ (∀ hq : Q ≠ [], G.Adj y (Q.head hq)) := by
    rcases hcover with ⟨P,hp,x,hx,hpn,hpc,hm,ha⟩ |
      ⟨P,Q,hp,hq,x,y,hx,hy,hxy,hpn,hqn,hpc,hqc,hd,hm,ha,hb⟩
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx]; omega)
      exact ⟨P,[],hp,x,y,hx,mem_of_mem_erase hy,(ne_of_mem_erase hy).symm,hpn,by simp,
        hpc,by simp,by simp,by simpa using hm,ha,fun he => (he rfl).elim⟩
    · exact ⟨P,Q,hp,x,y,hx,hy,hxy,hpn,hqn,hpc,hqc,hd,hm,ha,fun _ => hb⟩
  obtain ⟨L,hl,hln,hlc,hlm,hlx,hly⟩ := hmid x hx y hy hxy
  apply hasHamiltonianPath_of_chain ((P.reverse ++ L) ++ Q)
  · simp only [List.nodup_append,List.nodup_reverse,List.mem_reverse,List.mem_append]
    grind
  · apply append_chain
    · refine append_chain ?_ hlc ?_
      · exact List.isChain_reverse.mpr (hpc.imp fun _ _ h => h.symm)
      · intro h1 h2
        rw [List.getLast_reverse,hlx]
        exact hxp.symm
    · exact hqc
    · intro h1 h2
      rw [List.getLast_append_of_ne_nil _ hl,hly]
      exact hyq h2
  · intro u
    simp only [List.mem_append,List.mem_reverse,hlm]
    grind

end MinimumCut

/-- In a cut with as many components as vertices removed, it suffices that
every removed vertex touches at most κ components. There is no restriction
on the sizes of the components or on edges within the cut. -/
theorem wow199_traceable_of_cut_no_full_row {α : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (hs : 2 ≤ S.card)
    (hc : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    (hr : ∀ x ∈ S, (compNbhd G S x).card ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hn : Fintype.card H.ConnectedComponent = S.card := by
    rw [← Nat.card_eq_fintype_card]; exact hc
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by rw [Nat.card_eq_fintype_card,hn]; omega
  let D (c : H.ConnectedComponent) := univ.filter fun u =>
    ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c
  have hmem : ∀ c u, u ∈ D c ↔ ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c := by
    intro c u; simp [D]
  have hne (c) : (D c).Nonempty := by
    obtain ⟨u,hu⟩ := Quot.exists_rep c
    exact ⟨u.1,(hmem c _).mpr ⟨u.2,hu⟩⟩
  have hout (c) : Disjoint (D c) S :=
    Finset.disjoint_left.mpr fun u hu => ((hmem c u).mp hu).choose
  have hdis : ∀ c d, c ≠ d → Disjoint (D c) (D d) := by
    intro c d hcd
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨_,h1⟩ := (hmem _ _).mp hu
    obtain ⟨_,h2⟩ := (hmem _ _).mp hv
    exact hcd (h1.symm.trans h2)
  let M (x : ↥S) := compNbhd G S x.1
  let X (c : H.ConnectedComponent) := S.filter fun x => c ∈ compNbhd G S x
  have hsub (c) : X c ⊆ S := filter_subset _ _
  have hconn := connected_of_one_le_vertexConnectivity (G := G) (by omega)
  have hsmall : S.card < 2 * vertexConnectivity G := by
    have h := wow199_component_bound_of_no_full_row G hconn hκ (by omega) S hr
    dsimp only at h
    rw [hc, Nat.sub_mul, one_mul] at h
    have := Nat.mul_le_mul_right S.card (show 1 ≤ vertexConnectivity G by omega)
    rw [one_mul] at this
    omega
  obtain ⟨hrow,hcol⟩ := MinimumCut.regular M (by rw [Fintype.card_coe,hn])
    (fun x => hr x x.2) (tight_column_degree G S hsep)
  have hcol' (c) : (X c).card = vertexConnectivity G := by
    rw [← hcol c]
    symm
    exact card_bij (fun x _ => x.1)
      (fun x hx => mem_filter.mpr ⟨x.2,(mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v,(mem_filter.mp hv).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩)
  have hsee (c) : ∀ x ∈ X c, ∃ u ∈ D c, G.Adj x u := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := mem_compNbhd.mp (mem_filter.mp hx).2
    exact ⟨u.1,(hmem _ _).mpr ⟨u.2,hu⟩,hxu⟩
  have hnb (c) : ∀ u ∈ D c, ∀ w, G.Adj u w → w ∈ D c ∨ w ∈ X c := by
    intro u hu w huw
    obtain ⟨hu',he⟩ := (hmem c u).mp hu
    by_cases hw : w ∈ S
    · exact .inr (mem_filter.mpr ⟨hw,mem_compNbhd.mpr ⟨⟨u,hu'⟩,he,huw.symm⟩⟩)
    have ha : H.Adj ⟨u,hu'⟩ ⟨w,hw⟩ := huw
    exact .inl ((hmem c _).mpr ⟨hw,(ConnectedComponent.sound ha.reachable).symm.trans he⟩)
  have hcut (c) : ∀ A R : Finset α, A ⊆ D c → A.Nonempty → R ⊆ D c ∪ X c → Disjoint A R →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ R) → (X c).card ≤ R.card := by
    rw [hcol']
    intro A R ha hane hr had hclosed
    by_contra! hlt
    have hcon := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := R) (by omega)
    have : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨d,hd⟩ := exists_ne c
    obtain ⟨u,hu⟩ := hne d
    have hu' := Finset.disjoint_left.mp (hdis d c hd) hu
    have hur : u ∉ R := fun h => (mem_union.mp (hr h)).elim hu'
      (fun hw => Finset.disjoint_left.mp (hout d) hu (hsub c hw))
    obtain ⟨a,ha'⟩ := hane
    obtain ⟨p⟩ := hcon ⟨a,Finset.disjoint_left.mp had ha'⟩ ⟨u,hur⟩
    have hstay : ∀ {b z : ↥((R : Set α)ᶜ)}, (G.induce ((R : Set α)ᶜ)).Walk b z →
        b.1 ∈ A → z.1 ∈ A := by
      intro b z q
      induction q with
      | nil => exact id
      | @cons b y z h _ ih =>
        exact fun hb => ih ((hclosed b.1 hb y.1 h).resolve_right y.2)
    exact hu' (ha (hstay p ha'))
  have hbad (c d : H.ConnectedComponent) (hnc : ¬G.IsClique (D c : Set α))
      (hnd : ¬G.IsClique (D d : Set α)) : c = d := by
    obtain ⟨x,hxc,hxd⟩ : ∃ x, x ∈ X c ∧ x ∈ X d := by
      by_contra h
      have hd : Disjoint (X c) (X d) := Finset.disjoint_left.mpr fun x hx hy => h ⟨x,hx,hy⟩
      have hu := card_le_card (union_subset (hsub c) (hsub d))
      rw [card_union_of_disjoint hd,hcol',hcol'] at hu
      omega
    have hx := hsub c hxc
    have hw := nonClique_component_nbhd_bound G hκ S x hx
    have hdeg : (compNbhd G S x).card = vertexConnectivity G := hrow ⟨x,hx⟩
    rw [hdeg] at hw
    let bad := (compNbhd G S x).filter fun i =>
      ¬ G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v,hv⟩ = i}
    have hh : bad.card ≤ 1 := by
      change vertexConnectivity G + bad.card ≤ _ at hw
      omega
    have hb (i) (hi : x ∈ X i) (hn : ¬G.IsClique (D i : Set α)) : i ∈ bad := by
      refine mem_filter.mpr ⟨(mem_filter.mp hi).2,fun h => hn ?_⟩
      exact fun u hu v hv huv => h ((hmem _ _).mp hu) ((hmem _ _).mp hv) huv
    exact card_le_one_iff.mp hh (hb c hxc hnc) (hb d hxd hnd)
  obtain ⟨e,he⟩ : ∃ e : H.ConnectedComponent, ∀ c, c ≠ e → G.IsClique (D c : Set α) := by
    by_cases h : ∃ e, ¬ G.IsClique (D e : Set α)
    · obtain ⟨e,he⟩ := h
      exact ⟨e,fun c hce => Classical.byContradiction fun hcg => hce (hbad c e hcg he)⟩
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
      exact ⟨e,fun c _ => Classical.byContradiction fun hcg => h ⟨c,hcg⟩⟩
  apply MinimumCut.stitch (X e) (D e) (by rw [hcol']; omega)
  · intro a ha b hb hab
    let R := fun (x : ↥S) c => c ∈ M x
    have hrow' (x) : (univ.filter (R x)).card = vertexConnectivity G := by
      have h : univ.filter (R x) = M x := by ext; simp [R]
      rw [h,hrow]
    have hpass (c) (hce : c ≠ e) (x y : ↥S) (hx : R x c) (hy : R y c) (hxy : x ≠ y) :=
      MinimumCut.passage _ _ (he c hce) ((hout c).mono_right (hsub c))
        (hsee c) (hnb c) (hcut c) x.1 (mem_filter.mpr ⟨x.2,hx⟩) y.1
        (mem_filter.mpr ⟨y.2,hy⟩) (fun h => hxy (Subtype.ext h))
    obtain ⟨L,hl,hln,hlc,hlm,hla,hlb⟩ :=
      PrescribedCycle.lift (by omega) hsmall hn R (by intro x; convert hrow' x using 2; ext; simp)
        (by intro c; convert hcol c using 2; ext; simp [R]) e
        ⟨a,hsub e ha⟩ ⟨b,hsub e hb⟩ (fun h => hab (congrArg Subtype.val h))
        (mem_filter.mp ha).2 (mem_filter.mp hb).2 D hout hdis hpass
    refine ⟨L,hl,hln,hlc,fun v => ?_,hla,hlb⟩
    rw [hlm]
    constructor
    · rintro (hv | ⟨c,hc',hv⟩)
      · exact fun h => Finset.disjoint_left.mp (hout e) h hv
      · exact Finset.disjoint_left.mp (hdis c e hc') hv
    · intro hv
      by_cases hs' : v ∈ S
      · exact .inl hs'
      have hvm := (hmem (H.connectedComponentMk ⟨v,hs'⟩) v).mpr ⟨hs',rfl⟩
      exact .inr ⟨_,fun h => hv (h ▸ hvm),hvm⟩
  · have hcon : (G.induce (D e : Set α)).Connected := by
      let : Nonempty ↥(D e : Set α) := ⟨⟨_,(hne e).choose_spec⟩⟩
      constructor
      intro u v
      obtain ⟨hu,he1⟩ := (hmem e _).mp u.2
      obtain ⟨hv,he2⟩ := (hmem e _).mp v.2
      obtain ⟨p⟩ := ConnectedComponent.exact (he1.trans he2.symm)
      have hreach : ∀ {a b : ↥((S : Set α)ᶜ)}, H.Walk a b →
          ∀ ha : a.1 ∈ D e, ∃ hb : b.1 ∈ D e, (G.induce (D e : Set α)).Reachable
            ⟨a.1,ha⟩ ⟨b.1,hb⟩ := by
        intro a b q
        induction q with
        | nil => exact fun h => ⟨h,Reachable.refl _⟩
        | @cons a z b ha _ ih =>
          intro h
          have hz := (hnb e _ h _ ha).resolve_right (fun h => z.2 (hsub e h))
          obtain ⟨hb,hr⟩ := ih hz
          exact ⟨hb,(Adj.reachable (show (G.induce (D e : Set α)).Adj ⟨a.1,h⟩ ⟨z.1,hz⟩ from ha)).trans hr⟩
      exact (hreach p u.2).choose_spec
    refine ak3_b_le_two_path_cover hk (hne e) hcon (hcol' e) ((hout e).mono_right (hsub e)) (hnb e)
      (by rw [← hcol' e]; exact hcut e) (hsee e) ?_
    intro a ha T ht htree
    have ham := (mem_filter.mp ha).2
    have has := hsub e ha
    have hle := universal_branch_weight_bound G hκ S a has
    let w := compBranchWeight G S a
    have hT : T.card ≤ w e := by
      unfold w compBranchWeight
      apply le_csSup _ (show ∃ U : Finset α, U.card = T.card ∧ _ from
        ⟨T,rfl,fun v hv => (hmem e _).mp (ht hv),htree⟩)
      exact ⟨Fintype.card α,fun n ⟨U,hu,_⟩ => hu ▸ card_le_univ U⟩
    have hpos : ∀ c ∈ (compNbhd G S a).erase e, 1 ≤ w c := by
      intro c hc
      obtain ⟨u,hu,hau⟩ := hsee c a (mem_filter.mpr ⟨has,mem_of_mem_erase hc⟩)
      unfold w compBranchWeight
      apply le_csSup _ (show ∃ U : Finset α, U.card = 1 ∧ _ from
        ⟨{u},card_singleton _,fun v hv => (hmem c v).mp ((mem_singleton.mp hv).symm ▸ hu),
          isTree_induce_star _ _ (by simpa using hau) (by
            intro b hb d hd hbd
            exact (hbd ((mem_singleton.mp hb).trans (mem_singleton.mp hd).symm)).elim)⟩)
      exact ⟨Fintype.card α,fun n ⟨U,hu',_⟩ => hu' ▸ card_le_univ U⟩
    have hsum := sum_le_sum hpos
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem ham,show (compNbhd G S a).card = vertexConnectivity G from hrow ⟨a,has⟩] at hsum
    change ∑ c ∈ compNbhd G S a, w c ≤ _ at hle
    rw [← add_sum_erase _ w ham] at hle
    omega

/-- At a minimum cut with k components, the k attachments of each
component allow every pair of distinct cut vertices as terminals for
a clique. The possible non-clique supplies at most two end paths. -/
theorem wow199_traceable_of_minimum_cut_equality {α : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (hs : S.card = vertexConnectivity G)
    (hc : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card) :
    HasHamiltonianPath G := by
  apply wow199_traceable_of_cut_no_full_row G hκ hk S (by omega) hc
  intro x _
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have h := card_le_univ (compNbhd G S x)
  rwa [← Nat.card_eq_fintype_card,hc,hs] at h

end WOW199
