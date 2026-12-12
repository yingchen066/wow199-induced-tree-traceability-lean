/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ThreeParts
public import WOW199.EndpointExterior

/-!
# Order restrictions on a 2-factor with three cycles

Test each possible middle part. If no part is long enough to separate
the others, all pairs are adjacent. Each pair then gives a confined path
on its union, and adding the three lower bounds counts each vertex twice.
-/

@[expose] public section
namespace WOW199.ThreeParts
open SimpleGraph Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
  {G F : SimpleGraph α} {L M R : Finset α}

lemma alternative_bound (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (hl : (G.induce (L : Set α)).IsHamiltonian) (hm : (G.induce (M : Set α)).IsHamiltonian)
    (hr : (G.induce (R : Set α)).IsHamiltonian)
    (hlm : Disjoint L M) (hrm : Disjoint R M) (hlr : Disjoint L R)
    (hc : L ∪ M ∪ R = univ) :
    2 * vertexConnectivity G + 2 ≤ M.card ∨
      pathOrderBound (vertexConnectivity G) ≤ L.card + R.card := by
  by_cases h : ∀ u ∈ L, ∀ v ∈ R, ¬G.Adj u v
  · have s : Chain G L M R := ⟨hl,hm,hr,hlm,hrm,hlr,hc,h⟩
    exact Or.inl (s.middle_bound hconn hκ (by omega) hno)
  push Not at h
  have hp := Blocks.induce_path (Blocks.hamiltonian_part hl hlr hr h)
  have hd : Disjoint M (L ∪ R) := disjoint_union_right.mpr ⟨hlm.symm,hrm.symm⟩
  have hcov : M ∪ (L ∪ R) = univ := by rw [show M ∪ (L ∪ R) = L ∪ M ∪ R by ac_rfl,hc]
  obtain ⟨E,hne,_,he,hnb,_⟩ := CycleSplice.separation hconn hno M (L ∪ R) hd hcov hm hp
  obtain ⟨v⟩ := hm.nonempty
  have hout : ∃ v, v ∉ L ∪ R := ⟨v.1,disjoint_left.mp hd v.2⟩
  have hh := Rotation.confined_length hconn hκ hk hno he hne hout hnb
  rw [card_union_of_disjoint hlr] at hh
  exact Or.inr hh

theorem order_bound (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (hl : (G.induce (L : Set α)).IsHamiltonian) (hm : (G.induce (M : Set α)).IsHamiltonian)
    (hr : (G.induce (R : Set α)).IsHamiltonian)
    (hlm : Disjoint L M) (hrm : Disjoint R M) (hlr : Disjoint L R)
    (hc : L ∪ M ∪ R = univ) :
    3 * pathOrderBound (vertexConnectivity G) ≤ 2 * Fintype.card α ∨
      2 * vertexConnectivity G + 2 ≤ max L.card (max M.card R.card) := by
  have h1 := alternative_bound hconn hκ hk hno hl hm hr hlm hrm hlr hc
  have h2 := alternative_bound hconn hκ hk hno hm hl hr hlm.symm hlr.symm hrm.symm
    (by rw [union_comm M L,hc])
  have h3 := alternative_bound hconn hκ hk hno hl hr hm hlr hrm.symm hlm
    (by rw [show L ∪ R ∪ M = L ∪ M ∪ R by ac_rfl,hc])
  have hsum : Fintype.card α = L.card + M.card + R.card := by
    rw [← card_univ,← hc,card_union_of_disjoint
      (disjoint_union_left.mpr ⟨hlr,hrm.symm⟩),card_union_of_disjoint hlm]
  omega

theorem factor_bound (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (hf : F ≤ G)
    (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (hc : Nat.card F.ConnectedComponent = 3) :
    3 * pathOrderBound (vertexConnectivity G) ≤ 2 * Fintype.card α ∨
      ∃ v, 2 * vertexConnectivity G + 2 ≤ (Blocks.part F v).card := by
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have hcard : (univ : Finset F.ConnectedComponent).card = 3 := by
    rwa [card_univ,← Nat.card_eq_fintype_card]
  obtain ⟨a,b,c,hab,hac,hbc,hall⟩ := card_eq_three.mp hcard
  obtain ⟨x,rfl⟩ := Quot.exists_rep a
  obtain ⟨y,rfl⟩ := Quot.exists_rep b
  obtain ⟨z,rfl⟩ := Quot.exists_rep c
  change (univ : Finset F.ConnectedComponent) =
    {F.connectedComponentMk x,F.connectedComponentMk y,F.connectedComponentMk z} at hall
  let D := Blocks.part F
  have hmem (u v : α) : u ∈ D v ↔ F.connectedComponentMk u = F.connectedComponentMk v :=
    Blocks.mem_part
  have hham (v : α) := two_factor_component_hamiltonian hf h2 (F.connectedComponentMk v) (D v)
    (fun u => hmem u v)
  have dis {u v : α} (h : F.connectedComponentMk u ≠ F.connectedComponentMk v) :
      Disjoint (D u) (D v) :=
    Finset.disjoint_left.mpr fun w hu hv => h (((hmem w u).mp hu).symm.trans ((hmem w v).mp hv))
  have hcov : D x ∪ D y ∪ D z = univ := by
    apply eq_univ_of_forall
    intro u
    have h := mem_univ (F.connectedComponentMk u)
    rw [hall,mem_insert,mem_insert,mem_singleton] at h
    rw [mem_union,mem_union,hmem,hmem,hmem,or_assoc]
    exact h
  have h := order_bound hconn hκ hk hno (hham x) (hham y) (hham z) (dis hab) (dis hbc.symm)
    (dis hac) hcov
  rcases h with h | h
  · exact Or.inl h
  · right
    rcases le_max_iff.mp h with h | h
    · exact ⟨x,h⟩
    rcases le_max_iff.mp h with h | h
    · exact ⟨y,h⟩
    exact ⟨z,h⟩

lemma alternative (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (hl : (G.induce (L : Set α)).IsHamiltonian) (hm : (G.induce (M : Set α)).IsHamiltonian)
    (hr : (G.induce (R : Set α)).IsHamiltonian)
    (hlm : Disjoint L M) (hrm : Disjoint R M) (hlr : Disjoint L R)
    (hc : L ∪ M ∪ R = univ) :
    2 * vertexConnectivity G + 2 ≤ M.card ∨
      2 * vertexConnectivity G + 4 ≤ L.card + R.card := by
  have := alternative_bound hconn hκ hk hno hl hm hr hlm hrm hlr hc
  have := pathOrderBound_le (vertexConnectivity G)
  omega

theorem order (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (hl : (G.induce (L : Set α)).IsHamiltonian) (hm : (G.induce (M : Set α)).IsHamiltonian)
    (hr : (G.induce (R : Set α)).IsHamiltonian)
    (hlm : Disjoint L M) (hrm : Disjoint R M) (hlr : Disjoint L R)
    (hc : L ∪ M ∪ R = univ) :
    3 * vertexConnectivity G + 6 ≤ Fintype.card α ∨
      2 * vertexConnectivity G + 2 ≤ max L.card (max M.card R.card) := by
  have := order_bound hconn hκ hk hno hl hm hr hlm hrm hlr hc
  have := pathOrderBound_le (vertexConnectivity G)
  omega

/-- A three-cycle factor in a counterexample below order 3κ+6 has
a cycle on at least 2κ+2 vertices. -/
theorem factor (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 4 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (hf : F ≤ G)
    (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (hc : Nat.card F.ConnectedComponent = 3) :
    3 * vertexConnectivity G + 6 ≤ Fintype.card α ∨
      ∃ v, 2 * vertexConnectivity G + 2 ≤ (Blocks.part F v).card := by
  rcases factor_bound hconn hκ hk hno hf h2 hc with h|h
  · have := pathOrderBound_le (vertexConnectivity G)
    exact .inl (by omega)
  · exact .inr h

end WOW199.ThreeParts
