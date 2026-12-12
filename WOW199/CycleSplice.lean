/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.MinimumCut
public import WOW199.Expansion

/-!
# Joining a spanning cycle and a complementary path

A rotation of a path keeps one endpoint and exposes a new one.
If the path cannot be joined to the cycle, all exposed endpoints are
separated from the cycle. At the smallest possible endpoint count they
form an independent set, contradicting expansion.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
namespace CycleSplice
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {B : Finset α}

omit [DecidableEq α] in
private def starts (G : SimpleGraph α) (B : Finset α) (x : α) : Prop :=
  ∃ (P : List α) (h : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
    (∀ v, v ∈ P ↔ v ∈ B) ∧ P.head h = x

omit [DecidableEq α] in
private lemma mem {x : α} (h : starts G B x) : x ∈ B := by
  obtain ⟨P,hp,_,_,hm,rfl⟩ := h
  exact (hm _).mp (List.head_mem hp)

private lemma of_walk {x y : ↥(B : Set α)}
    {p : (G.induce (B : Set α)).Walk x y} (h : p.IsHamiltonian) : starts G B x.1 := by
  let e : (G.induce (B : Set α)) →g G := ⟨Subtype.val,fun h => h⟩
  refine ⟨(p.map e).support,(p.map e).support_ne_nil,?_,(p.map e).isChain_adj_support,?_,?_⟩
  · rw [Walk.support_map]
    exact h.isPath.support_nodup.map (show Function.Injective e from Subtype.val_injective)
  · intro v
    rw [Walk.support_map,List.mem_map]
    constructor
    · rintro ⟨u,_,rfl⟩
      exact u.2
    · exact fun hv => ⟨⟨v,hv⟩,h.mem_support _,rfl⟩
  · exact (p.map e).head_support

private lemma cycle (h : (G.induce (B : Set α)).IsHamiltonian) (x : α) (hx : x ∈ B) :
    starts G B x := by
  let v : ↥(B : Set α) := ⟨x,hx⟩
  rcases subsingleton_or_nontrivial ↥(B : Set α) with h1 | h2
  · exact of_walk (Walk.IsHamiltonian.of_subsingleton (p := Walk.nil (u := v)))
  · obtain ⟨p,hp⟩ := h.exists_isHamiltonianCycle v
    exact of_walk hp.isHamiltonian_dropLast

omit [DecidableEq α] in
private lemma start_any {P : List α} (hp : P ≠ []) (hn : P.Nodup) (hc : P.IsChain G.Adj)
    (hm : ∀ v, v ∈ P ↔ v ∈ B) (ha : G.Adj (P.head hp) (P.getLast hp)) :
    ∀ v ∈ B, starts G B v := by
  intro v hv
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ((hm _).mpr hv)
  obtain ⟨hl,hr,_⟩ := List.isChain_append.mp hc
  refine ⟨(v :: R) ++ L,by simp,List.perm_append_comm.nodup_iff.mpr hn,?_,?_,rfl⟩
  · apply MinimumCut.append_chain hr hl
    intro _ hL
    rw [List.head_append_of_ne_nil hL,List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
    exact ha.symm
  · exact fun u => List.perm_append_comm.mem_iff.trans (hm u)

variable [Fintype α] [Nontrivial α]

/-- A nonempty vertex set F separated from a nonempty set A by B ∖ F
forces that difference to have at least κ vertices. -/
private lemma cut {F : Finset α} (hne : F.Nonempty) (hf : F ⊆ B)
    (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ F, ∀ v, G.Adj u v → v ∈ B) :
    vertexConnectivity G ≤ (B \ F).card := by
  apply vertexConnectivity_le_of_not_connected_compl
  intro h
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := hout
  obtain ⟨p⟩ := h ⟨x,fun he => (mem_sdiff.mp he).2 hx⟩ ⟨y,fun he => hy (mem_sdiff.mp he).1⟩
  let S := B \ F
  have stay : ∀ {u v : ↥((S : Set α)ᶜ)}, (G.induce ((S : Set α)ᶜ)).Walk u v →
      u.1 ∈ F → v.1 ∈ F := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons u v w ha _ ih =>
      intro hu
      apply ih
      by_contra hn
      exact v.2 (mem_sdiff.mpr ⟨hnb u.1 hu v.1 ha,hn⟩)
  exact hy (hf (stay p hx))

private lemma endpoints (E : Finset α) (he : ∀ v, v ∈ E ↔ starts G B v)
    (hne : E ≠ B) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (x : α) (hx : x ∈ E) :
    open scoped Classical in
    vertexConnectivity G ≤ ((E.erase x).filter (fun y => ¬ G.Adj x y)).card := by
  classical
  obtain ⟨Q,hq,hqn,hqc,hqm,hqx⟩ := (he x).mp hx
  let P := Q.reverse
  have hp : P ≠ [] := by simpa [P] using hq
  have hn : P.Nodup := List.nodup_reverse.mpr hqn
  have hc : P.IsChain G.Adj := List.isChain_reverse.mpr (hqc.imp fun _ _ h => h.symm)
  have hm (v) : v ∈ P ↔ v ∈ B := List.mem_reverse.trans (hqm v)
  have hlast : P.getLast hp = x := by unfold P; rw [List.getLast_reverse,hqx]
  let a := P.head hp
  have hae : a ∈ E := (he _).mpr ⟨P,hp,hn,hc,hm,rfl⟩
  let N := univ.filter (G.Adj a)
  have hNs : N ⊆ B := fun v hv => hnb a hae v (mem_filter.mp hv).2
  have hk : vertexConnectivity G ≤ N.card := by
    have ha : a ∉ N := fun h => (mem_filter.mp h).2.ne rfl
    have hs : ({a} : Finset α) ⊆ insert a N := singleton_subset_iff.mpr (mem_insert_self _ _)
    obtain ⟨v,hv⟩ := hout
    have hh := cut (G := G) (singleton_nonempty a) hs
      ⟨v,fun h => hv (insert_subset (mem ((he a).mp hae)) hNs h)⟩
      (fun u hu w hw => mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp hu) ▸ hw⟩))
    rwa [show insert a N \ {a} = N by
      ext v
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind] at hh
  have hex (y : α) (hy : y ∈ N) : ∃ i, ∃ hi : i < P.length, P[i] = y :=
    List.mem_iff_getElem.mp ((hm y).mpr (hNs hy))
  choose i hi hiy using hex
  have hpos (y : α) (hy : y ∈ N) : 0 < i y hy := by
    by_contra! h
    have heq : a = y := by
      unfold a
      rw [List.head_eq_getElem,← hiy y hy]
      exact hn.getElem_inj_iff.mpr (by omega)
    exact (mem_filter.mp hy).2.ne heq
  let next (y : α) (hy : y ∈ N) := P[i y hy - 1]'(by have := hi y hy; omega)
  apply hk.trans
  apply card_le_card_of_injOn (fun y => if hy : y ∈ N then next y hy else y)
  · intro y hy
    change y ∈ N at hy
    simp only [dite_eq_left hy,mem_coe,mem_filter,mem_erase]
    let j := i y hy
    have hj : j < P.length := hi _ _
    have hj' : 0 < j := hpos _ _
    have hl : P.take j ≠ [] := by simp [List.ne_nil_iff_length_pos]; omega
    have hr : P.drop j ≠ [] := by simp; omega
    let L := (P.take j).reverse ++ P.drop j
    have hle : L ≠ [] := by simp [L,hr]
    have hper : L.Perm P := (List.Perm.append_right _ (List.reverse_perm _)).trans
      (List.take_append_drop _ _ ▸ List.Perm.refl _)
    have hhead : L.head hle = next y hy := by
      unfold L
      rw [List.head_append_of_ne_nil (by simpa using hl),List.head_reverse,
        List.getLast_eq_getElem,List.getElem_take]
      unfold next
      exact hn.getElem_inj_iff.mpr (by rw [List.length_take_of_le hj.le])
    have hend : L.getLast hle = x := by
      unfold L
      rw [List.getLast_append_of_ne_nil _ hr,List.getLast_drop,hlast]
    have hlc : L.IsChain G.Adj := by
      apply MinimumCut.append_chain (List.isChain_reverse.mpr ((hc.take j).imp fun _ _ h => h.symm))
        (hc.drop j)
      intro _ _
      rw [List.getLast_reverse,List.head_take,List.head_drop]
      change G.Adj a P[i y hy]
      rw [hiy]
      exact (mem_filter.mp hy).2
    have hlm := fun v => hper.mem_iff.trans (hm v)
    have hln := hper.nodup_iff.mpr hn
    refine ⟨⟨?_,(he _).mpr ⟨L,hle,hln,hlc,hlm,hhead⟩⟩,?_⟩
    · rw [← hlast,List.getLast_eq_getElem]
      unfold next
      exact fun h => by have := hn.getElem_inj_iff.mp h; unfold j at *; omega
    · intro h
      have hall := start_any hle hln hlc hlm (by rw [hhead,hend]; exact h.symm)
      exact hne (Subset.antisymm (fun v hv => mem ((he v).mp hv))
        (fun v hv => (he v).mpr (hall v hv)))
  · intro y hy z hz h
    change y ∈ N at hy
    change z ∈ N at hz
    simp only [dite_eq_left hy,dite_eq_left hz,next] at h
    have hi' := hn.getElem_inj_iff.mp h
    have hy' := hpos _ hy
    have hz' := hpos _ hz
    exact (hiy y hy).symm.trans ((hn.getElem_inj_iff.mpr (by omega)).trans (hiy z hz))

private lemma separation (hconn : G.Connected) (hno : ¬ HasHamiltonianPath G)
    (A B : Finset α) (hdis : Disjoint A B) (hcov : A ∪ B = univ)
    (ha : (G.induce (A : Set α)).IsHamiltonian)
    (hb : HasHamiltonianPath (G.induce (B : Set α))) :
    ∃ E : Finset α, E.Nonempty ∧ E ⊂ B ∧ (∀ v, v ∈ E ↔ starts G B v) ∧
      (∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) ∧ vertexConnectivity G ≤ (B \ E).card := by
  classical
  let E := B.filter (starts G B)
  have he (v : α) : v ∈ E ↔ starts G B v :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem h,h⟩⟩
  obtain ⟨x,_,_,hpath⟩ := hb
  have hne : E.Nonempty := ⟨x.1,(he _).mpr (of_walk hpath)⟩
  obtain ⟨a⟩ := ha.nonempty
  have hout : ∃ v, v ∉ B := ⟨a.1,disjoint_left.mp hdis a.2⟩
  have hnb (u) (hu : u ∈ E) (v) (huv : G.Adj u v) : v ∈ B := by
    by_contra hv
    have hvA := (mem_union.mp (hcov.symm ▸ mem_univ v : v ∈ A ∪ B)).resolve_right hv
    obtain ⟨P,hp,hpn,hpc,hpm,hpu⟩ := (he u).mp hu
    obtain ⟨Q,hq,hqn,hqc,hqm,hqv⟩ := cycle ha v hvA
    apply hno
    apply hasHamiltonianPath_of_chain (P.reverse ++ Q)
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_reverse.mpr hpn,hqn,?_⟩
      intro i hi j hj hij
      subst j
      exact disjoint_left.mp hdis ((hqm i).mp hj) ((hpm i).mp (List.mem_reverse.mp hi))
    · apply MinimumCut.append_chain (List.isChain_reverse.mpr (hpc.imp fun _ _ h => h.symm)) hqc
      intro _ _
      rw [List.getLast_reverse,hpu,hqv]
      exact huv
    · intro v
      rw [List.mem_append,List.mem_reverse,hpm,hqm,or_comm,← mem_union,hcov]
      exact mem_univ v
  have hcut := cut hne (filter_subset _ _) hout hnb
  have h1 := one_le_vertexConnectivity_of_connected hconn
  refine ⟨E,hne,⟨filter_subset _ _,?_⟩,he,hnb,hcut⟩
  intro hbe
  rw [sdiff_eq_empty_iff_subset.mpr hbe,card_empty] at hcut
  omega

end CycleSplice

/-- In a connected graph two disjoint cycles covering all vertices can
always be joined into a Hamiltonian path. This also allows singleton parts. -/
theorem traceable_of_two_hamiltonian_parts {α : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) (hconn : G.Connected)
    (A B : Finset α) (hdis : Disjoint A B) (hcov : A ∪ B = univ)
    (ha : (G.induce (A : Set α)).IsHamiltonian)
    (hb : (G.induce (B : Set α)).IsHamiltonian) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨v⟩ := hb.nonempty
  have hp : HasHamiltonianPath (G.induce (B : Set α)) := by
    rcases subsingleton_or_nontrivial ↥(B : Set α) with h | h
    · exact ⟨v,v,.nil,Walk.IsHamiltonian.of_subsingleton⟩
    · obtain ⟨_,hc⟩ := hb.exists_isHamiltonianCycle v
      exact ⟨_,_,_,hc.isHamiltonian_dropLast⟩
  by_contra hno
  obtain ⟨E,_,hs,he,_⟩ := CycleSplice.separation hconn hno A B hdis hcov ha hp
  exact hs.2 fun w hw => (he w).mpr (CycleSplice.cycle hb w hw)

/-- If one part is Hamiltonian and the other has a spanning path of order
at most 2κ+1, a WOW graph has a Hamiltonian path. -/
theorem wow199_traceable_of_cycle_and_path {α : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (A B : Finset α) (hdis : Disjoint A B) (hcov : A ∪ B = univ)
    (ha : (G.induce (A : Set α)).IsHamiltonian)
    (hb : HasHamiltonianPath (G.induce (B : Set α)))
    (hsize : B.card ≤ 2*vertexConnectivity G + 1) :
    HasHamiltonianPath G := by
  classical
  by_contra hno
  obtain ⟨E,hne,hs,he,hnb,hsep⟩ := CycleSplice.separation hconn hno A B hdis hcov ha hb
  obtain ⟨a⟩ := ha.nonempty
  have hout : ∃ v, v ∉ B := ⟨a.1,disjoint_left.mp hdis a.2⟩
  have hsum := card_sdiff_add_card_eq_card hs.1
  have hlo (x : α) (hx : x ∈ E) :=
    CycleSplice.endpoints E he (ne_of_ssubset hs) hout hnb x hx
  obtain ⟨x,hx⟩ := hne
  have hge := (hlo x hx).trans (card_filter_le _ _)
  rw [card_erase_of_mem hx] at hge
  have hk := one_le_vertexConnectivity_of_connected hconn
  have hi (u) (hu : u ∈ E) (v) (hv : v ∈ E) (h : G.Adj u v) : False := by
    have hfull := eq_of_subset_of_card_le (filter_subset (fun y => ¬ G.Adj u y) (E.erase u))
      ((show (E.erase u).card ≤ vertexConnectivity G by rw [card_erase_of_mem hu]; omega).trans
        (hlo u hu))
    have hv' := mem_erase.mpr ⟨h.ne.symm,hv⟩
    rw [← hfull] at hv'
    exact (mem_filter.mp hv').2 h
  have hl := (wow199_independent_expansion G hconn hκ hno E (B \ E) ⟨x,hx⟩ disjoint_sdiff
    (fun u hu v h => mem_sdiff.mpr ⟨hnb u hu v h,fun hv => hi u hu v hv h⟩)).1
  omega

end WOW199
