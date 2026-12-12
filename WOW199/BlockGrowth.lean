/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EndpointMatching
public import WOW199.FactorComponents

/-!
# Growing a path by whole parts of a partition

Each vertex names the part containing it. The part must admit a spanning
path starting at any of its vertices. In particular, a 2-factor gives
such a partition. After each extension the entire path can be rearranged.
-/

@[expose] public section
namespace WOW199.Blocks
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G F : SimpleGraph α} {D : α → Finset α}
    {S T U : Finset α} {u v : α}

structure Partition (G : SimpleGraph α) (D : α → Finset α) : Prop where
  self : ∀ v, v ∈ D v
  same : ∀ u v, u ∈ D v → D u = D v
  start : ∀ v, CycleSplice.starts G (D v) v

def Whole (D : α → Finset α) (S : Finset α) : Prop :=
  ∀ v ∈ S, D v ⊆ S

lemma Partition.whole (p : Partition G D) (v : α) : Whole D (D v) :=
  fun u h => (p.same u v h).subset

lemma Partition.disjoint (p : Partition G D) (hs : Whole D S) (hv : v ∉ S) :
    Disjoint S (D v) := by
  refine disjoint_left.mpr fun w hw hw' => hv (hs w hw ?_)
  rw [p.same w v hw']
  exact p.self _

variable [DecidableEq α]

lemma Whole.union (hs : Whole D S) (ht : Whole D T) : Whole D (S ∪ T) := by
  intro v h
  exact (mem_union.mp h).elim (fun hu => (hs v hu).trans subset_union_left)
    (fun hu => (ht v hu).trans subset_union_right)

/-- Join two paths at the indicated ends. The output has a free end. -/
lemma splice (hs : CycleSplice.starts G S u) (ht : CycleSplice.starts G T v)
    (hd : Disjoint S T) (e : G.Adj u v) : ∃ w, CycleSplice.starts G (S ∪ T) w := by
  obtain ⟨L,hl,hn,hc,hm,rfl⟩ := hs
  obtain ⟨R,hr,hn',hc',hm',rfl⟩ := ht
  have hp : L.reverse ++ R ≠ [] := by simp [hr]
  refine ⟨_,L.reverse ++ R,hp,?_,?_,?_,rfl⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_reverse.mpr hn,hn',?_⟩
    intro x hx y hy he
    subst y
    exact disjoint_left.mp hd ((hm _).mp (List.mem_reverse.mp hx)) ((hm' _).mp hy)
  · apply MinimumCut.append_chain (List.isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)) hc'
    intro _ _
    rw [List.getLast_reverse]
    exact e
  · intro y
    simp only [List.mem_append,List.mem_reverse,hm,hm',mem_union]

/-- A record of successive additions of whole parts. Each step chooses a
spanning path of the current union and attaches one more part at an end. -/
inductive Grows (G : SimpleGraph α) (D : α → Finset α) (S : Finset α) : Finset α → Prop
  | base : Grows G D S S
  | step {T : Finset α} {u v : α} : Grows G D S T → CycleSplice.starts G T u →
      G.Adj u v → v ∉ T → Grows G D S (T ∪ D v)

lemma Grows.invariant (p : Partition G D) (hs : Whole D S)
    (ht : ∃ w, CycleSplice.starts G S w) (h : Grows G D S T) :
    S ⊆ T ∧ Whole D T ∧ ∃ w, CycleSplice.starts G T w := by
  induction h with
  | base => exact ⟨Subset.rfl,hs,ht⟩
  | @step T u v _ hu e hv ih =>
    exact ⟨ih.1.trans subset_union_left,ih.2.1.union (p.whole v),
      splice hu (p.start v) (p.disjoint ih.2.1 hv) e⟩

variable [Fintype α]

theorem maximal (p : Partition G D) (S : Finset α) :
    ∃ T, Grows G D S T ∧ (∀ u, CycleSplice.starts G T u → ∀ v, G.Adj u v → v ∈ T) := by
  obtain ⟨T,hT,hmax⟩ := exists_max_image (univ.filter (Grows G D S)) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,Grows.base⟩⟩
  have ht := (mem_filter.mp hT).2
  refine ⟨T,ht,?_⟩
  intro u hu v e
  by_contra hv
  have h := hmax _ (mem_filter.mpr ⟨mem_univ _,ht.step hu e hv⟩)
  have heq := eq_of_subset_of_card_le (show T ⊆ T ∪ D v from subset_union_left) h
  exact hv (heq.symm ▸ mem_union_right T (p.self v))

/-- An omitted part leaves a large complement. Among vertices avoiding
the part, some nonempty subset induces minimum complement degree κ+1. -/
def Obstruction (G : SimpleGraph α) (C : Finset α) : Prop :=
  2 * vertexConnectivity G + 4 + C.card ≤ Fintype.card α ∧
  ∃ E : Finset α, E.Nonempty ∧ Disjoint E C ∧ (∀ u ∈ E, ∀ v ∈ C, ¬G.Adj u v) ∧
    ∀ u ∈ E, vertexConnectivity G + 1 ≤ ((E.erase u).filter (fun v => ¬G.Adj u v)).card

variable [Nontrivial α]

/-- Any prescribed traceable union can be enlarged one part at a time.
In a putative counterexample the process stops at a proper union T.
One common set E witnesses the obstructions for *all* omitted parts. -/
theorem stopped (p : Partition G D) (hs : Whole D S)
    (ht : ∃ w, CycleSplice.starts G S w) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) :
    ∃ T E : Finset α, Grows G D S T ∧ S ⊆ T ∧ Whole D T ∧ T ≠ univ ∧
      (∀ u, u ∈ E ↔ CycleSplice.starts G T u) ∧ E.Nonempty ∧ E ⊂ T ∧
      (∀ u ∈ E, ∀ v, G.Adj u v → v ∈ T) ∧ 2 * vertexConnectivity G + 4 ≤ T.card ∧
      (∀ u ∈ E, vertexConnectivity G + 1 ≤ ((E.erase u).filter (fun v => ¬G.Adj u v)).card) ∧
      (∀ v, v ∉ T → Obstruction G (D v)) := by
  obtain ⟨T,hg,hclosed⟩ := maximal p S
  obtain ⟨hsub,hwhole,w,hw⟩ := hg.invariant p hs ht
  let E := T.filter (CycleSplice.starts G T)
  have he (u) : u ∈ E ↔ CycleSplice.starts G T u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  have hne : E.Nonempty := ⟨w,(he w).mpr hw⟩
  have hnb (u) (hu : u ∈ E) := hclosed u ((he u).mp hu)
  have hproper : T ≠ univ := by
    intro heq
    obtain ⟨L,_,hn,hc,hm,_⟩ := hw
    exact hno (hasHamiltonianPath_of_chain L hn hc fun u => (hm u).mpr (heq.symm ▸ mem_univ _))
  have hout : ∃ v, v ∉ T := by
    by_contra! h
    exact hproper (eq_univ_of_forall h)
  have hcut := CycleSplice.cut hne (show E ⊆ T from filter_subset _ _) hout hnb
  have hst : E ⊂ T := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hcut
    omega
  have hsum := Rotation.confined_order hconn hκ hk hno he hne hout hnb
  have hdeg (u) (hu : u ∈ E) : vertexConnectivity G + 1 ≤
      ((E.erase u).filter (fun v => ¬G.Adj u v)).card := by
    obtain ⟨hl,hu'⟩ := Rotation.fixed_endpoint hconn hκ (by omega) hno he hst hout hnb hu
    exact hl.trans (card_le_card hu')
  refine ⟨T,E,hg,hsub,hwhole,hproper,he,hne,hst,hnb,hsum,hdeg,?_⟩
  intro v hv
  have hd := p.disjoint hwhole hv
  have hle := card_le_univ (T ∪ D v)
  rw [card_union_of_disjoint hd] at hle
  exact ⟨by omega,E,hne,hd.mono_left hst.1,
    fun u hu y hy e => disjoint_left.mp hd (hnb u hu y e) hy,hdeg⟩

/-- A complement-degree condition on the vertices avoiding C. The
condition is k-degeneracy in the complement of their induced graph. -/
def AvoidanceBound (G : SimpleGraph α) (C : Finset α) : Prop :=
  ∀ E : Finset α, E.Nonempty → Disjoint E C → (∀ u ∈ E, ∀ v ∈ C, ¬G.Adj u v) →
    ∃ u ∈ E, ((E.erase u).filter (fun v => ¬G.Adj u v)).card ≤ vertexConnectivity G

noncomputable def avoiding (G : SimpleGraph α) (C : Finset α) :=
  (univ \ C).filter (fun u => ∀ v ∈ C, ¬G.Adj u v)

omit [Nontrivial α] in
lemma avoidance_of_card {C : Finset α}
    (h : (avoiding G C).card ≤ vertexConnectivity G + 1) : AvoidanceBound G C := by
  intro E hne hd hn
  obtain ⟨u,hu⟩ := hne
  have hs : E ⊆ avoiding G C := fun v hv => mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hv⟩,hn v hv⟩
  have := (card_le_card hs).trans h
  refine ⟨u,hu,le_trans (card_filter_le _ _) ?_⟩
  rw [card_erase_of_mem hu]
  omega

omit [Nontrivial α] in
lemma Obstruction.not_bound {C : Finset α} (h : Obstruction G C) : ¬ AvoidanceBound G C := by
  obtain ⟨_,E,hne,hd,hn,hdeg⟩ := h
  intro hc
  obtain ⟨u,hu,hlo⟩ := hc E hne hd hn
  exact Nat.not_succ_le_self _ ((hdeg u hu).trans hlo)

omit [Nontrivial α] in
lemma Obstruction.many {C : Finset α} (h : Obstruction G C) :
    vertexConnectivity G + 2 ≤ (avoiding G C).card := by
  by_contra! hs
  exact h.not_bound (avoidance_of_card (by omega))

/-- No restriction on the number of parts. An initial path through all
exceptional parts suffices, and may also use other whole parts. -/
theorem traceable (p : Partition G D) (hs : Whole D S)
    (ht : ∃ w, CycleSplice.starts G S w) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (ho : ∀ v, v ∉ S → ¬ Obstruction G (D v)) : HasHamiltonianPath G := by
  by_contra hno
  obtain ⟨T,_,_,hsub,_,hproper,_,_,_,_,_,_,h⟩ := stopped p hs ht hconn hκ hk hno
  exact hproper (eq_univ_of_forall fun v => by
    by_contra hv
    exact ho v (fun h => hv (hsub h)) (h v hv))

/-- Even two adjacent parts can be chosen as the initial path. Hence
every edge leaves an obstructing part disjoint from both its ends' parts. -/
theorem obstruction_away_from_edge (p : Partition G D) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (e : G.Adj u v) :
    ∃ w, w ∉ D u ∪ D v ∧ Obstruction G (D w) := by
  have ht : ∃ x, CycleSplice.starts G (D u ∪ D v) x := by
    by_cases h : v ∈ D u
    · rw [p.same v u h,union_idempotent]
      exact ⟨u,p.start u⟩
    exact splice (p.start u) (p.start v) (p.disjoint (p.whole u) h) e
  by_contra! h
  exact hno (traceable p ((p.whole u).union (p.whole v)) ht hconn hκ hk h)

/-- A 2-factor supplies the partition into cycles. -/
noncomputable def part (F : SimpleGraph α) (v : α) : Finset α :=
  univ.filter (fun u => F.connectedComponentMk u = F.connectedComponentMk v)

omit [DecidableEq α] [Nontrivial α] in
@[simp] lemma mem_part : u ∈ part F v ↔ F.connectedComponentMk u = F.connectedComponentMk v :=
  by simp [part]

omit [Nontrivial α] in
theorem of_factor (hf : F ≤ G) (h2 : ∀ v, Nat.card (F.neighborSet v) = 2) :
    Partition G (part F) where
  self v := mem_part.mpr rfl
  same u v h := by ext w; rw [mem_part,mem_part,mem_part.mp h]
  start v := CycleSplice.cycle (two_factor_component_hamiltonian hf h2
    (F.connectedComponentMk v) (part F v) (fun _ => mem_part)) v (mem_part.mpr rfl)

end WOW199.Blocks

namespace WOW199.Blocks
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {A B C : Finset α}

/-- An edge between Hamiltonian parts yields a path through their union. -/
lemma hamiltonian_part [Fintype α] (ha : (G.induce (A : Set α)).IsHamiltonian)
    (h : Disjoint A B) (hc : (G.induce (B : Set α)).IsHamiltonian)
    (e : ∃ u ∈ A, ∃ v ∈ B, G.Adj u v) : ∃ w, CycleSplice.starts G (A ∪ B) w := by
  obtain ⟨u,hu,v,hv,he⟩ := e
  exact splice (CycleSplice.cycle ha u hu) (CycleSplice.cycle hc v hv) h he

/-- Transfer a path given by its list of vertices to the induced graph. -/
lemma induce_path (h : ∃ w, CycleSplice.starts G A w) :
    HasHamiltonianPath (G.induce (A : Set α)) := by
  obtain ⟨w,hw⟩ := h
  let : Nonempty ↥(A : Set α) := ⟨w,CycleSplice.mem hw⟩
  obtain ⟨L,hne,hnd,hc,hm,_⟩ := hw
  let P : List ↥(A : Set α) := L.attachWith (fun v => v ∈ (A : Set α)) (fun v h => (hm v).mp h)
  have hmap : P.map Subtype.val = L := by simp [P]
  apply hasHamiltonianPath_of_chain P
  · exact List.Nodup.of_map (f := Subtype.val) (hmap.symm ▸ hnd)
  · change P.IsChain (fun u v => G.Adj u.val v.val)
    rw [← List.isChain_map]
    rwa [hmap]
  · intro v
    exact (List.mem_attachWith _ _).mpr ((hm _).mpr v.2)

end WOW199.Blocks
