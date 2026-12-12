/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightRotations
public import WOW199.JoinBound

/-!
# A fixed endpoint has at least κ + 1 possible partners

If a traceable proper set has no possible endpoint adjacent to its
complement, the two-rotation argument rules out a tight set of partners.
It applies in particular to the vertex set of a longest path.
-/

@[expose] public section
namespace WOW199.Rotation
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {B F E : Finset α} {x : α} {n : ℕ}

omit [DecidableEq α] in
lemma of_start (h : CycleSplice.starts G B x) : ∃ n, Nonempty (Path G B x n) := by
  obtain ⟨Q,hq,hqn,hqc,hqm,hqx⟩ := h
  let P := Q.reverse
  have hp : P ≠ [] := by simpa [P] using hq
  have hn : P.Nodup := List.nodup_reverse.mpr hqn
  have hc : P.IsChain G.Adj := List.isChain_reverse.mpr (hqc.imp fun _ _ h => h.symm)
  have hm (v) : v ∈ P ↔ v ∈ B := List.mem_reverse.trans (hqm v)
  have hlast : P.getLast hp = x := by unfold P; rw [List.getLast_reverse,hqx]
  have hl := List.length_pos_of_ne_nil hp
  let f := fun i : ℕ => if h : i < P.length then P[i] else x
  have hf {i} (h : i < P.length) : f i = P[i] := dite_eq_left h
  refine ⟨P.length-1,⟨⟨f,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i j hi hj he
    rw [hf (by omega),hf (by omega)] at he
    exact hn.getElem_inj_iff.mp he
  · intro i hi
    rw [hf (by omega)]
    exact (hm _).mp (List.getElem_mem _)
  · intro y hy
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((hm _).mpr hy)
    exact ⟨i,by omega,(hf hi).trans he⟩
  · rwa [hf (by omega),← List.getLast_eq_getElem hp]
  · intro i hi
    rw [hf (by omega),hf (by omega)]
    exact List.isChain_iff_getElem.mp hc i (by omega)

omit [DecidableEq α] in
lemma Path.as_list (p : Path G B x n) :
    ∃ (L : List α) (h : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ v, v ∈ L ↔ v ∈ B) ∧ L.head h = p.v 0 ∧ L.getLast h = x := by
  let L := List.ofFn (fun i : Fin (n+1) => p.v i.val)
  have hl : L.length = n+1 := List.length_ofFn
  have hv {i} (hi : i < L.length) : L[i] = p.v i := by unfold L; rw [List.getElem_ofFn]
  have hp : L ≠ [] := by simp [List.ne_nil_iff_length_pos,hl]
  refine ⟨L,hp,?_,?_,?_,?_,?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j he
    change L[i.val] = L[j.val] at he
    rw [hv,hv] at he
    exact Fin.ext (p.inj (by omega) (by omega) he)
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [hv,hv]
    exact p.step i (by omega)
  · intro y
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [hv]
      exact p.mem i (by omega)
    · intro hy
      obtain ⟨i,hi,rfl⟩ := p.onto y hy
      exact ⟨i,by omega,hv _⟩
  · rw [List.head_eq_getElem,hv]
  · rw [List.getLast_eq_getElem,hv,hl,Nat.add_sub_cancel,p.last]

variable [Fintype α] [Nontrivial α]

lemma Tight.no_internal (s : Tight G B x n (vertexConnectivity G) F)
    (p : Path G B x n) (hout : ∃ v, v ∉ B) :
    Disjoint F (univ.filter (G.Adj (p.v 0))) := by
  let N := univ.filter (G.Adj (p.v 0))
  have hn : N ⊆ B := fun v hv => s.inside _ (s.allow p) v (mem_filter.mp hv).2
  have hu : F ∪ N ⊆ B := union_subset s.sub hn
  have hne : F.Nonempty := ⟨_,s.allow p⟩
  obtain ⟨v,hv⟩ := hout
  have he (y) (hy : y ∈ F) (z) (e : G.Adj y z) : z ∈ F ∪ N := by
    by_cases hz : z ∈ F
    · exact mem_union_left _ hz
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,s.external p hy hz e⟩)
  have hk := CycleSplice.cut hne (show F ⊆ F ∪ N from subset_union_left)
    ⟨v,fun h => hv (hu h)⟩ he
  have hc : N.card = F.card := (s.count p).1
  have hs : (F ∪ N) \ F ⊆ N := by
    intro y hy
    exact (mem_union.mp (mem_sdiff.mp hy).1).resolve_left (mem_sdiff.mp hy).2
  have heq := eq_of_subset_of_card_le hs (hc.le.trans (s.bound.trans hk))
  exact disjoint_left.mpr fun y h hy => (mem_sdiff.mp (heq.symm ▸ (show y ∈ N from hy))).2 h

theorem Tight.contradiction (s : Tight G B x n (vertexConnectivity G) F)
    (p : Path G B x n) (hout : ∃ v, v ∉ B)
    (hconn : G.Connected) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) : False := by
  let N := univ.filter (G.Adj (p.v 0))
  have hn : N ⊆ B := fun v hv => s.inside _ (s.allow p) v (mem_filter.mp hv).2
  have hu : F ∪ N ⊆ B := union_subset s.sub hn
  have hne : F.Nonempty := ⟨_,s.allow p⟩
  have he (u) (h : u ∈ F) (v) (e : G.Adj u v) : v ∈ N := by
    obtain ⟨i,hi,rfl⟩ := p.onto u (s.sub h)
    have ht := s.before_end p hi h
    let q := p.rotate ht ((s.count p).2.2 i ht h)
    have hq : q.v 0 = p.v i := by change p.v (rev i 0) = _; simp [rev]
    have hv : v ∉ F := fun h => disjoint_left.mp (s.no_internal q hout) h
      (mem_filter.mpr ⟨mem_univ _,by rwa [hq]⟩)
    exact mem_filter.mpr ⟨mem_univ _,s.external p h hv e⟩
  have hcover := (wow199_independent_expansion G hconn hκ hno F N hne
    (s.no_internal p hout) he).2 (s.count p).1.symm
  obtain ⟨v,hv⟩ := hout
  exact hv (hu (hcover.symm ▸ mem_univ v))

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
lemma Path.endpoint (p : Path G B x n) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hs : E ⊂ B) : p.v 0 ∈ E ∧ p.v 0 ≠ x ∧ ¬G.Adj x (p.v 0) := by
  obtain ⟨L,hl,hnd,hc,hm,hh,ht⟩ := p.as_list
  have h := (he _).mpr ⟨L,hl,hnd,hc,hm,hh⟩
  refine ⟨h,?_,?_⟩
  · intro h0
    have e := p.inj (Nat.zero_le n) le_rfl (h0.trans p.last.symm)
    apply hs.2
    intro y hy
    obtain ⟨j,hj,rfl⟩ := p.onto y hy
    rwa [show j = 0 by omega]
  · intro hadj
    have hall := CycleSplice.start_any hl hnd hc hm (by rw [hh,ht]; exact hadj.symm)
    exact hs.2 fun v hv => (he v).mpr (hall v hv)

/-- With x fixed at the end, count the vertices that can be first. -/
noncomputable def partners (G : SimpleGraph α) (B : Finset α) (x : α) : Finset α :=
  B.filter (fun y => ∃ n, ∃ p : Path G B x n, p.v 0 = y)

theorem fixed_endpoint (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hs : E ⊂ B) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hx : x ∈ E) :
    vertexConnectivity G + 1 ≤ (partners G B x).card ∧
      partners G B x ⊆ (E.erase x).filter (fun y => ¬ G.Adj x y) := by
  have hsub : partners G B x ⊆ (E.erase x).filter (fun y => ¬ G.Adj x y) := by
    intro y hy
    obtain ⟨_,m,p,rfl⟩ := mem_filter.mp hy
    obtain ⟨h,h',h''⟩ := p.endpoint he hs
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h',h⟩,h''⟩
  refine ⟨?_,hsub⟩
  by_contra! hb
  obtain ⟨n,⟨p⟩⟩ := of_start ((he x).mp hx)
  have s : Tight G B x n (vertexConnectivity G) (partners G B x) :=
    ⟨hk,by omega,fun q => mem_filter.mpr ⟨q.mem 0 (Nat.zero_le _),n,q,rfl⟩,
      filter_subset _ _,fun h => (mem_erase.mp (mem_filter.mp (hsub h)).1).1 rfl,
      fun u h => hnb u (mem_erase.mp (mem_filter.mp (hsub h)).1).2,
      fun u _ => IndependentClosure.min_degree G u⟩
  exact s.contradiction p hout hconn hκ hno

/-- The available endpoints and the remaining vertices in a confined
path satisfy two independent lower bounds. Equality in the first forces
strict expansion on the other side. -/
theorem confined (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) :
    vertexConnectivity G + 2 ≤ E.card ∧ vertexConnectivity G ≤ (B \ E).card ∧
    (E.card = vertexConnectivity G + 2 → E.card < (B \ E).card) ∧
    2 * vertexConnectivity G + 3 ≤ B.card := by
  have hsub : E ⊆ B := fun u h => CycleSplice.mem ((he u).mp h)
  have hcut := CycleSplice.cut hne hsub hout hnb
  have hs : E ⊂ B := by
    refine ⟨hsub,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hcut
    omega
  have hl (x : α) (hx : x ∈ E) : vertexConnectivity G + 1 ≤
      ((E.erase x).filter (fun y => ¬ G.Adj x y)).card := by
    obtain ⟨h1,h2⟩ := fixed_endpoint hconn hκ hk hno he hs hout hnb hx
    exact h1.trans (card_le_card h2)
  obtain ⟨x,hx⟩ := hne
  have hge := (hl x hx).trans (card_filter_le _ _)
  rw [card_erase_of_mem hx] at hge
  have hsum := card_sdiff_add_card_eq_card hsub
  have ht (h : E.card = vertexConnectivity G + 2) : E.card < (B \ E).card := by
    have hcross (u) (hu : u ∈ E) (v) (hv : G.Adj u v) : v ∈ B \ E := by
      refine mem_sdiff.mpr ⟨hnb u hu v hv,fun he' => ?_⟩
      have heq := eq_of_subset_of_card_le
        (filter_subset (fun y => ¬ G.Adj u y) (E.erase u))
        ((show (E.erase u).card ≤ vertexConnectivity G + 1 by
          rw [card_erase_of_mem hu]; omega).trans (hl u hu))
      have hmem : v ∈ E.erase u := mem_erase.mpr ⟨hv.ne.symm,he'⟩
      rw [← heq] at hmem
      exact (mem_filter.mp hmem).2 hv
    obtain ⟨hle,heq⟩ := wow199_independent_expansion G hconn hκ hno E (B \ E)
      ⟨x,hx⟩ disjoint_sdiff hcross
    refine hle.lt_of_ne fun h => ?_
    obtain ⟨v,hv⟩ := hout
    exact hv (union_subset hsub sdiff_subset ((heq h).symm ▸ mem_univ v))
  exact ⟨by omega,hcut,ht,by omega⟩

end WOW199.Rotation
