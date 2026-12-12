/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EndpointPrefix

/-!
# Components of the endpoint graph

If every endpoint component is a clique, the variable-prefix argument
gives at least κ + 1 components. The exterior supplies at least one
further component after deleting all non-endpoints of the path.
-/

@[expose] public section
namespace WOW199.Rotation
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {B E I : Finset α}
    {x : α} {n : ℕ}

/-- Every connected component induced by E is a clique. -/
def Clustered (G : SimpleGraph α) (E : Finset α) : Prop :=
  ∀ u ∈ E, ∀ v ∈ E, ∀ w ∈ E, G.Adj u v → G.Adj v w → u = w ∨ G.Adj u w

def Sparse (G : SimpleGraph α) (E : Finset α) : Prop :=
  ∀ u ∈ E, ∀ v ∈ E, ∀ w ∈ E, G.Adj u v → G.Adj u w → v = w

lemma Clustered.piece (hm : Clustered G E) {u : α} (hu : u ∈ E) :
    ∃ C : Finset α, EndpointClique G E C ∧ u ∈ C := by
  let C := E.filter fun v => u = v ∨ G.Adj u v
  refine ⟨C,⟨filter_subset _ _,?_,?_⟩,mem_filter.mpr ⟨hu,.inl rfl⟩⟩
  · intro v hv w hw hne
    obtain ⟨hv',h1⟩ := mem_filter.mp hv
    obtain ⟨hw',h2⟩ := mem_filter.mp hw
    rcases h1 with rfl|h1 <;> rcases h2 with rfl|h2
    · exact (hne rfl).elim
    · exact h2
    · exact h1.symm
    · exact (hm _ hv' _ hu _ hw' h1.symm h2).resolve_left hne
  · intro v hv w hw e
    obtain ⟨hv',h1⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hw,?_⟩
    rcases h1 with rfl|h1
    · exact .inr e
    · exact hm _ hu _ hv' _ hw h1 e

variable [Fintype α] [Nontrivial α]

omit [Nontrivial α] in
/-- The members of I lie in distinct components after deleting B ∖ E.
At least one further component contains a vertex outside B. -/
lemma Clustered.separated (hm : Clustered G E) (hs : E ⊆ B) (hout : ∃ v, v ∉ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (his : I ⊆ E) (hi : G.IsIndepSet (I : Set α)) :
    I.card < Nat.card (G.induce (((B \ E : Finset α) : Set α)ᶜ)).ConnectedComponent := by
  let S := B \ E
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let j : ↥I → ↥((S : Set α)ᶜ) := fun u => ⟨u.1,fun h => (mem_sdiff.mp h).2 (his u.2)⟩
  let f := fun u => H.connectedComponentMk (j u)
  have walk (u : ↥I) {a b : ↥((S : Set α)ᶜ)} (p : H.Walk a b)
      (ha : a.1 ∈ E ∧ (u.1 = a.1 ∨ G.Adj u.1 a.1)) :
      b.1 ∈ E ∧ (u.1 = b.1 ∨ G.Adj u.1 b.1) := by
    induction p with
    | nil => exact ha
    | @cons y w v e p ih =>
      have hw : w.1 ∈ E := by
        by_contra h
        exact w.2 (mem_sdiff.mpr ⟨hnb y.1 ha.1 w.1 e,h⟩)
      apply ih
      refine ⟨hw,?_⟩
      rcases ha.2 with h | h
      · exact Or.inr (h.symm ▸ (show G.Adj y.1 w.1 from e))
      · exact hm _ (his u.2) _ ha.1 _ hw h e
  have stay (u : ↥I) {v : ↥((S : Set α)ᶜ)} (he : f u = H.connectedComponentMk v) :
      v.1 ∈ E ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1) := by
    obtain ⟨p⟩ := ConnectedComponent.exact he
    exact walk u p ⟨his u.2,Or.inl rfl⟩
  have hinj : Function.Injective f := by
    intro u v he
    rcases (stay u (v := j v) he).2 with h | h
    · exact Subtype.ext h
    · exact (hi u.2 v.2 h.ne h).elim
  have hle := Fintype.card_le_of_injective f hinj
  have hlt : Fintype.card ↥I < Fintype.card H.ConnectedComponent := by
    refine hle.lt_of_ne fun e => ?_
    have hsur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,e⟩
    obtain ⟨v,hv⟩ := hout
    let w : ↥((S : Set α)ᶜ) := ⟨v,fun h => hv (mem_sdiff.mp h).1⟩
    obtain ⟨u,hu⟩ := hsur.2 (H.connectedComponentMk w)
    exact hv (hs (stay u (v := w) hu).1)
  rw [Fintype.card_coe] at hlt
  rw [← Nat.card_eq_fintype_card] at hlt
  exact hlt

theorem Clustered.components (hm : Clustered G E)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hs : E ⊂ B) (hout : ∃ v, v ∉ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) :
    vertexConnectivity G + 2 ≤ Nat.card (G.induce (((B \ E : Finset α) : Set α)ᶜ)).ConnectedComponent := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨C,hC,hac⟩ := hm.piece ha
  obtain ⟨I,hI,hi,hsize,_⟩ := hC.independent ⟨a,hac⟩ he hout hnb hs
  exact Nat.succ_le_of_lt (hsize.trans_lt (hm.separated hs.1 hout hnb hI hi))

theorem sparse_components (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hc : E.card ≤ vertexConnectivity G + 3) :
    vertexConnectivity G + 2 ≤ Nat.card (G.induce (((B \ E : Finset α) : Set α)ᶜ)).ConnectedComponent := by
  have hsub : E ⊆ B := fun u h => CycleSplice.mem ((he u).mp h)
  have hcut := CycleSplice.cut hne hsub hout hnb
  have hs : E ⊂ B := by
    refine ⟨hsub,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hcut
    omega
  have hm : Sparse G E := by
    intro u hu v hv w hw e e'
    obtain ⟨h1,h2⟩ := fixed_endpoint hconn hκ (by omega) hno he hs hout hnb hu
    have h3 := h1.trans (card_le_card h2)
    have h4 := card_filter_add_card_filter_not (s := E.erase u) (fun y => ¬ G.Adj u y)
    have h5 := card_erase_of_mem hu
    have h6 : ((E.erase u).filter (fun y => ¬ ¬ G.Adj u y)).card ≤ 1 := by omega
    exact card_le_one.mp h6 v (mem_filter.mpr ⟨mem_erase.mpr ⟨e.ne.symm,hv⟩,not_not.mpr e⟩)
      w (mem_filter.mpr ⟨mem_erase.mpr ⟨e'.ne.symm,hw⟩,not_not.mpr e'⟩)
  have hm' : Clustered G E := fun u hu v hv w hw e f =>
    .inl (hm _ hv _ hu _ hw e.symm f)
  exact hm'.components he hne hs hout hnb

theorem sparse_bound (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hc : E.card ≤ vertexConnectivity G + 3) :
    vertexConnectivity G + 2 ≤ (B \ E).card := by
  have hsub : E ⊆ B := fun u h => CycleSplice.mem ((he u).mp h)
  have hcut := CycleSplice.cut hne hsub hout hnb
  exact (sparse_components hconn hκ hk hno he hne hout hnb hc).trans
    (wow199_one_tough_of_not_traceable G hconn hκ hno _ (card_pos.mp (by omega)))

theorem confined_order (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) :
    2 * vertexConnectivity G + 4 ≤ B.card := by
  have hsub : E ⊆ B := fun u h => CycleSplice.mem ((he u).mp h)
  have := card_sdiff_add_card_eq_card hsub
  obtain ⟨h1,h2,h3,_⟩ := confined hconn hκ (by omega) hno he hne hout hnb
  have := sparse_bound hconn hκ hk hno he hne hout hnb
  omega

end WOW199.Rotation

namespace WOW199
open SimpleGraph Finset

/-- A nontraceable graph has a path whose possible endpoints have
no neighbors outside its vertex set. -/
theorem exists_confined
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hno : ¬ HasHamiltonianPath G) :
    ∃ B E : Finset α, (∀ v, v ∈ E ↔ CycleSplice.starts G B v) ∧
      E.Nonempty ∧ (∃ v, v ∉ B) ∧ (∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  have ha : CycleSplice.starts G {a} a :=
    ⟨[a],by simp,by simp,by simp,by simp,rfl⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image (univ.filter (fun B : Finset α =>
    ∃ u, CycleSplice.starts G B u)) Finset.card
    ⟨{a},mem_filter.mpr ⟨mem_univ _,a,ha⟩⟩
  obtain ⟨x,hx⟩ := (mem_filter.mp hB).2
  let E := B.filter (CycleSplice.starts G B)
  have he (u : α) : u ∈ E ↔ CycleSplice.starts G B u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  have hne : E.Nonempty := ⟨x,(he x).mpr hx⟩
  have hnb (u) (hu : u ∈ E) (v) (e : G.Adj u v) : v ∈ B := by
    by_contra hv
    obtain ⟨P,hp,hnd,hc,hm,rfl⟩ := (he u).mp hu
    have hh : CycleSplice.starts G (insert v B) v := by
      refine ⟨v :: P,by simp,List.nodup_cons.mpr ⟨fun h => hv ((hm v).mp h),hnd⟩,
        ?_,fun w => by simp [hm],rfl⟩
      cases P with
      | nil => exact (hp rfl).elim
      | cons a l => exact List.isChain_cons_cons.mpr ⟨e.symm,hc⟩
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,v,hh⟩)
    rw [card_insert_of_notMem hv] at this
    omega
  obtain ⟨P,hp,hnd,hc,hm,_⟩ := hx
  have hout : ∃ v, v ∉ B := by
    by_contra! h
    exact hno (hasHamiltonianPath_of_chain P hnd hc (fun v => (hm v).mpr (h v)))
  exact ⟨B,E,he,hne,hout,hnb⟩

/-- Any nontraceable WOW graph of connectivity at least four contains a
path of order at least 2κ+4. All longest paths satisfy this lower bound. -/
theorem wow199_long_path_of_not_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G) :
    ∃ P : List α, P.Nodup ∧ P.IsChain G.Adj ∧ 2 * vertexConnectivity G + 4 ≤ P.length := by
  obtain ⟨B,E,he,hne,hout,hnb⟩ := exists_confined G hno
  obtain ⟨u,hu⟩ := hne
  obtain ⟨P,_,hnd,hc,hm,_⟩ := (he u).mp hu
  refine ⟨P,hnd,hc,?_⟩
  rw [← List.toFinset_card_of_nodup hnd,show P.toFinset = B by ext v; simp [hm]]
  exact Rotation.confined_order hconn hκ hk hno he ⟨u,hu⟩ hout hnb

end WOW199
