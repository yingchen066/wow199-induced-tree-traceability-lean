/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.FixedEndpoint

/-!
# Endpoint sets of maximum degree one

When the possible endpoints induce only a matching and isolated vertices,
one round of rotations supplies an independent set representing distinct
components behind the cut. If any endpoint is isolated, one more vertex
can be included.
-/

@[expose] public section
namespace WOW199.Rotation
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {B E I : Finset α}
    {x : α} {n : ℕ}

def Sparse (G : SimpleGraph α) (E : Finset α) : Prop :=
  ∀ u ∈ E, ∀ v ∈ E, ∀ w ∈ E, G.Adj u v → G.Adj u w → v = w

omit [DecidableEq α] in
private lemma pivot_mem (p : Path G B x n) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hs : E ⊂ B) {i : ℕ} (hi : i ∈ p.pivots) :
    p.v i ∈ E ∧ p.v i ≠ x ∧ ¬G.Adj x (p.v i) := by
  have h := (p.rotate (mem_range.mp (mem_filter.mp hi).1)
    (mem_filter.mp hi).2).endpoint he hs
  change p.v (rev i 0) ∈ E ∧ p.v (rev i 0) ≠ x ∧ ¬G.Adj x (p.v (rev i 0)) at h
  simpa [rev] using h

/- If two exposed vertices are adjacent, pivoting at the later one
and then through the earlier one exposes the earlier one's successor.
In a matching that earlier vertex must have been the original start. -/
omit [DecidableEq α] in
private lemma conflict (p : Path G B x n) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hs : E ⊂ B) (hm : Sparse G E) {i j} (hi : i ∈ p.pivots) (hj : j ∈ p.pivots)
    (hij : i < j) (ha : G.Adj (p.v i) (p.v j)) : p.v i = p.v 0 := by
  have hj' : j < n := mem_range.mp (mem_filter.mp hj).1
  let q := p.rotate hj' (mem_filter.mp hj).2
  have hq : G.Adj (q.v 0) (q.v (j-i-1+1)) := by
    change G.Adj (p.v (rev j 0)) (p.v (rev j (j-i-1+1)))
    rw [show rev j 0 = j by simp [rev],
      show rev j (j-i-1+1) = i by unfold rev; split <;> omega]
    exact ha.symm
  have h := (pivot_mem q he hs (i := j-i-1)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩)).1
  change p.v (rev j (j-i-1)) ∈ E at h
  rw [show rev j (j-i-1) = i+1 by unfold rev; split <;> omega] at h
  exact hm _ h _ (pivot_mem p he hs hi).1 _ (p.endpoint he hs).1
    (p.step i (by omega)).symm (mem_filter.mp hi).2.symm

variable [Fintype α] [Nontrivial α]

private lemma representatives (p : Path G B x n)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v) (hs : E ⊂ B) (hm : Sparse G E)
    (hx : x ∈ E) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) :
    ∃ I : Finset α, I ⊆ E ∧ G.IsIndepSet (I : Set α) ∧ vertexConnectivity G ≤ I.card ∧
      ((∀ v ∈ E, ¬G.Adj (p.v 0) v) → vertexConnectivity G + 1 ≤ I.card) := by
  let Q := p.pivots.image p.v
  let R := if ∀ v ∈ E, ¬G.Adj (p.v 0) v then Q else Q.erase (p.v 0)
  have hQ : vertexConnectivity G ≤ Q.card := by
    unfold Q
    rw [p.pivot_count (hnb _ (p.endpoint he hs).1)]
    exact IndependentClosure.min_degree G _
  have hR : R ⊆ Q := by unfold R; split; exact Subset.rfl; exact erase_subset _ _
  have hp (u) (hu : u ∈ R) : u ∈ E ∧ u ≠ x ∧ ¬G.Adj x u := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp (hR hu)
    exact pivot_mem p he hs h
  have hc {i j} (hi : i ∈ p.pivots) (hj : j ∈ p.pivots)
      (hu : p.v i ∈ R) (hij : i < j) (ha : G.Adj (p.v i) (p.v j)) : False := by
    have h := conflict p he hs hm hi hj hij ha
    unfold R at hu
    split at hu
    · rename_i hz
      exact hz _ (pivot_mem p he hs hj).1 (h ▸ ha)
    · exact (mem_erase.mp hu).1 h
  have hx' : x ∉ R := fun h => (hp x h).2.1 rfl
  refine ⟨insert x R,insert_subset hx (fun u hu => (hp u hu).1),?_,?_,?_⟩
  · intro u hu v hv _ h
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_insert.mp hv with rfl | hv
      · exact h.ne rfl
      · exact (hp _ hv).2.2 h
    rcases mem_insert.mp hv with rfl | hv
    · exact (hp _ hu).2.2 h.symm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hR hu)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hR hv)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hc hi hj hu hij h
    · exact h.ne rfl
    · exact hc hj hi hv hij h.symm
  · rw [card_insert_of_notMem hx']
    have : Q.card ≤ (Q.erase (p.v 0)).card + 1 := by
      by_cases h : p.v 0 ∈ Q
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    unfold R
    split <;> omega
  · intro h
    rw [card_insert_of_notMem hx']
    unfold R
    rw [ite_eq_left h]
    omega

/-- The members of I lie in distinct components after deleting B ∖ E.
At least one further component contains a vertex outside B. -/
private lemma separated (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (hm : Sparse G E) (hs : E ⊆ B) (hout : ∃ v, v ∉ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (his : I ⊆ E) (hi : G.IsIndepSet (I : Set α)) (hpos : 0 < (B \ E).card) :
    I.card < (B \ E).card := by
  let S := B \ E
  let H := G.induce ((S : Set α)ᶜ)
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno S (card_pos.mp hpos)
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
      · exact Or.inl (hm _ ha.1 _ (his u.2) _ hw h.symm e)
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
  change Nat.card H.ConnectedComponent ≤ S.card at ht
  rw [Nat.card_eq_fintype_card] at ht
  have hlt : Fintype.card ↥I < Fintype.card H.ConnectedComponent := by
    refine hle.lt_of_ne fun e => ?_
    have hsur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,e⟩
    obtain ⟨v,hv⟩ := hout
    let w : ↥((S : Set α)ᶜ) := ⟨v,fun h => hv (mem_sdiff.mp h).1⟩
    obtain ⟨u,hu⟩ := hsur.2 (H.connectedComponentMk w)
    exact hv (hs (stay u (v := w) hu).1)
  rw [Fintype.card_coe] at hlt
  exact hlt.trans_le ht

omit [DecidableEq α] [Fintype α] [Nontrivial α] in
def Path.back (p : Path G B x n) : Path G B (p.v 0) n where
  v i := p.v (n-i)
  inj := by
    intro i j hi hj h
    have := p.inj (Nat.sub_le _ _) (Nat.sub_le _ _) h
    omega
  mem := fun i _ => p.mem _ (Nat.sub_le _ _)
  onto := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := p.onto y hy
    exact ⟨n-i,Nat.sub_le _ _,by rw [show n-(n-i) = i by omega]⟩
  last := by simp
  step := by
    intro i hi
    rw [show n-i = n-(i+1)+1 by omega]
    exact (p.step _ (by omega)).symm

omit [Fintype α] [Nontrivial α] in
private lemma isolated (hm : Sparse G E) (hi : G.IsIndepSet (I : Set α)) (hs : I ⊆ E)
    (hc : E.card < 2*I.card) : ∃ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v := by
  by_contra! h
  choose f hf he using h
  have hle : I.card ≤ (E \ I).card := by
    apply card_le_card_of_injOn (fun u => if hu : u ∈ E then f u hu else u)
    · intro u hu
      change u ∈ I at hu
      simp only [dite_eq_left (hs hu),mem_coe,mem_sdiff]
      have hx := he u (hs hu)
      exact ⟨hf u (hs hu),fun hv => hi hu hv hx.ne hx⟩
    · intro u hu v hv e
      simp only [dite_eq_left (hs hu),dite_eq_left (hs hv)] at e
      have hx := (he v (hs hv)).symm
      rw [← e] at hx
      exact hm _ (hf _ (hs hu)) _ (hs hu) _ (hs hv) (he _ (hs hu)).symm hx
  have := card_sdiff_add_card_eq_card hs
  omega

theorem sparse_bound (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hc : E.card ≤ vertexConnectivity G + 3) :
    vertexConnectivity G + 2 ≤ (B \ E).card := by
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
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,⟨p⟩⟩ := of_start ((he x).mp hx)
  obtain ⟨I,hsI,hi,hkI,_⟩ := representatives p he hs hm hx hnb
  obtain ⟨a,ha,ha'⟩ := isolated hm hi hsI (by omega)
  obtain ⟨m,⟨q⟩⟩ := of_start ((he a).mp ha)
  obtain ⟨J,hsJ,hj,_,hlarge⟩ := representatives q.back he hs hm (q.endpoint he hs).1 hnb
  have heq : q.back.v 0 = a := by change q.v (m-0) = a; simpa using q.last
  have := hlarge (by rw [heq]; exact ha')
  have := separated hconn hκ hno hm hsub hout hnb hsJ hj (by omega)
  omega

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

/-- Any nontraceable WOW graph of connectivity at least four contains a
path of order at least 2κ+4. All longest paths satisfy this lower bound. -/
theorem wow199_long_path_of_not_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G) :
    ∃ P : List α, P.Nodup ∧ P.IsChain G.Adj ∧ 2 * vertexConnectivity G + 4 ≤ P.length := by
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
  refine ⟨P,hnd,hc,?_⟩
  rw [← List.toFinset_card_of_nodup hnd,show P.toFinset = B by ext v; simp [hm]]
  exact Rotation.confined_order hconn hκ hk hno he hne hout hnb

end WOW199
