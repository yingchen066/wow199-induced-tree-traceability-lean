/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.PrivateBranches

/-!
# Counting components without a branch of weight at most two

Let q count any collection of components whose contacts all have
weight at least three. At a full row x, the incidence estimate outside
its neighborhood can charge q in addition to the component count.
The branch estimate charges 2q. Together these estimates imply
c(G−S) + q ≤ |S| for every separating set with c(G−S) ≤ |S|.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
open scoped Classical

namespace BranchCount

private lemma charge {k d u z : ℕ} (hk : 4 ≤ k) (hd : d+2*z ≤ k+1)
    (hu : u ≤ d) (hhi : k ≤ d → 2*u ≤ k)
    (hlo : 0 < z → d+1 = k → 2*u+2 ≤ k) :
    (k-2)*d + 4*u + (k+2)*z ≤ (k+2)*(k-1) := by
  by_cases hh : d+z ≤ k-1
  · have hh' := Nat.mul_le_mul_left (k+2) hh
    zify [show 2 ≤ k by omega,show 1 ≤ k by omega] at hh' ⊢
    linarith
  by_cases hz : z = 0
  · have hi := hhi (by omega)
    have h₁ := Nat.mul_le_mul_left (k-2) hd
    subst z
    zify [show 2 ≤ k by omega,show 1 ≤ k by omega] at h₁ ⊢
    linarith
  have hz' : z = 1 := by omega
  have he : d+1 = k := by omega
  have hi := hlo (by omega) he
  subst z
  zify [show 2 ≤ k by omega,show 1 ≤ k by omega]
  nlinarith

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : X → Finset Y) (B : Finset Y) {k : ℕ}
    (hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card)
    (hw : ∀ x, (M x).card + 2*(B ∩ M x).card ≤ k+1)

include hc hw

lemma total :
    k*Fintype.card Y + 2*(k*B.card) ≤ (k+1)*Fintype.card X := by
  have h₁ : k*Fintype.card Y ≤ ∑ y, (M y).card := by
    rw [TightCut.total]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun c _ => hc c)
  have h₂ : k*B.card ≤ ∑ y, (B ∩ M y).card := by
    rw [TightCut.count_columns]
    simpa [mul_comm] using sum_le_sum (s := B) (fun c _ => hc c)
  have h₃ := sum_le_sum (s := univ) fun x _ => hw x
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at h₃
  linarith only [h₁,h₂,h₃]

lemma outside (hk : 4 ≤ k) (x : X) (hx : (M x).card = k+1)
    (hhi : ∀ y, k ≤ (M y).card → 2*(M y \ M x).card ≤ k)
    (hlo : ∀ y, 0 < (B ∩ M y).card → (M y).card+1 = k →
      2*(M y \ M x).card + 2 ≤ k) :
    (k+2)*(k*Fintype.card Y + k*B.card) ≤ (k+2)*((k-1)*Fintype.card X) + (4*k+2)*k := by
  let U := univ \ M x
  have htot : k*Fintype.card Y ≤ ∑ y, (M y).card := by
    rw [TightCut.total]
    simpa [mul_comm] using sum_le_sum (s := univ) fun c _ => hc c
  have hB : k*B.card ≤ ∑ y, (B ∩ M y).card := by
    rw [TightCut.count_columns]
    simpa [mul_comm] using sum_le_sum (s := B) fun c _ => hc c
  have hout : k*U.card ≤ ∑ y, (U ∩ M y).card := by
    rw [TightCut.count_columns]
    simpa [mul_comm] using sum_le_sum (s := U) fun c _ => hc c
  have hp (y : X) : (k-2)*(M y).card + 4*(U ∩ M y).card + (k+2)*(B ∩ M y).card +
      (if y = x then 2*k else 0) ≤ (k+2)*(k-1) := by
    rw [show U ∩ M y = M y \ M x by ext; simp [U,and_comm]]
    split
    · subst y
      have hz : (B ∩ M x).card = 0 := by have := hw x; omega
      rw [sdiff_self,bot_eq_empty,card_empty,hz,hx]
      zify [show 2 ≤ k by omega,show 1 ≤ k by omega]
      linarith
    · rw [add_zero]
      exact charge hk (hw y) (card_le_card sdiff_subset) (hhi y) (hlo y)
  have hs := sum_le_sum (s := univ) fun y _ => hp y
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,smul_eq_mul] at hs
  have hu : U.card+(k+1) = Fintype.card Y := by
    rw [← hx]
    simpa using card_sdiff_add_card_eq_card (subset_univ (M x))
  have h2 : k-2+2 = k := by omega
  linarith only [hs, Nat.mul_le_mul_left (k-2) htot, Nat.mul_le_mul_left 4 hout,
    Nat.mul_le_mul_left (k+2) hB,congrArg (4*k * ·) hu,congrArg (· * (k*Fintype.card Y)) h2]


omit hc hw [Fintype X] [Fintype Y] [DecidableEq Y] in
private lemma strict {s c q : ℕ} (hk : 4 ≤ k) (hcs : c < s)
    (ht : k*c + 2*(k*q) ≤ (k+1)*s)
    (hu : (k+2)*(k*c + k*q) ≤ (k+2)*((k-1)*s) + (4*k+2)*k) :
    c + q ≤ s := by
  by_contra! hn
  have hh : 2*s+4 ≤ 2*c+3*q := by omega
  have he : k-1+1 = k := by omega
  linarith only [hk, hu, Nat.mul_le_mul_left (k+2) ht, Nat.mul_le_mul_left ((k+2)*k) hh,
    congrArg (· * ((k+2)*s)) he]

end BranchCount

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- For any separating set leaving no more components than its size,
at most the difference can lack an incident branch of weight at most two. -/
theorem wow199_heavy_component_count (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hle : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card)
    (B : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hb : ∀ c ∈ B, ∀ x ∈ S, c ∈ compNbhd G S x → 3 ≤ compBranchWeight G S x c) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + B.card ≤ S.card := by
  set k := vertexConnectivity G
  rcases hle.eq_or_lt with he|hl
  · have hem : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨x,hx,_,hxc,hw⟩ := wow199_equality_cut_branch G hconn hκ hk S (by omega) he c
      have := hb _ hc _ hx hxc
      omega
    rw [hem,card_empty,add_zero,he]
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M := fun x : ↥S => compNbhd G S x.1
  have hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card := tight_column_degree G S hsep
  have hw : ∀ x, (M x).card + 2*(B ∩ M x).card ≤ k+1 := by
    intro x
    have hh : ∀ c ∈ M x, 1 + (if c ∈ B then 2 else 0) ≤ compBranchWeight G S x.1 c := by
      intro c hcx
      split
      · rename_i hc'
        exact hb c hc' x.1 x.2 hcx
      · exact Equality.branch_one hcx
    have hs := (sum_le_sum hh).trans (universal_branch_weight_bound G hκ S x.1 x.2)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← sum_filter,
      filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_comm _ 2] at hs
    exact hs
  have ht := BranchCount.total M B hc hw
  rw [Fintype.card_coe,← Nat.card_eq_fintype_card] at ht
  by_cases hsmall : ∀ x ∈ S, (compNbhd G S x).card ≤ k
  · have hu := wow199_component_bound_of_no_full_row G hconn hκ (by omega) S hsmall
    dsimp only at hu
    change k*Nat.card H.ConnectedComponent + 1 ≤ (k-1)*S.card + 2*k at hu
    change Nat.card H.ConnectedComponent + B.card ≤ S.card
    by_contra! hn
    have hq := Nat.mul_le_mul_left (2*k)
      (show S.card+1 ≤ Nat.card H.ConnectedComponent + B.card by omega)
    have he : k-1+1 = k := by omega
    linarith only [ht,hu,hq,congrArg (· * S.card) he]
  push Not at hsmall
  obtain ⟨a,ha,ha'⟩ := hsmall
  let x : ↥S := ⟨a,ha⟩
  have hx : (M x).card = k+1 := by
    have := hw x
    change k < (M x).card at ha'
    omega
  obtain ⟨hp,_,hd⟩ := componentNeighborhood_bounds G hconn (by omega : 1 ≤ k)
    (by omega) S (m := k+1) (fun v hv => by
      have := nonClique_component_nbhd_bound G hκ S v hv
      omega)
  have hnear : ∀ y, ¬ Disjoint (M x) (M y) →
      2*(M y \ M x).card + 1 ≤ (M y).card := by
    intro y hxy
    by_cases h : y = x
    · subst y
      rw [sdiff_self,bot_eq_empty,card_empty,hx]
      omega
    have hdiff : (M x \ M y).card + (M y \ M x).card ≤ k :=
      hp x.1 x.2 y.1 y.2 (fun he => h (Subtype.ext he.symm))
        (.inr (not_disjoint_iff.mp hxy |>.imp fun _ => mem_inter.mpr))
    have h₁ := card_inter_add_card_sdiff (M x) (M y)
    have h₂ := card_inter_add_card_sdiff (M y) (M x)
    rw [inter_comm] at h₂
    omega
  apply BranchCount.strict hk hl ht
  rw [← Fintype.card_coe (s := S),Nat.card_eq_fintype_card]
  apply BranchCount.outside M B hc hw hk x hx
  · intro y hy
    have hxy : ¬ Disjoint (M x) (M y) := by
      intro hg
      have hn : x.1 ≠ y.1 := by
        intro h
        have hem : M x = ∅ := disjoint_self.mp ((Subtype.ext h : x = y).symm ▸ hg)
        rw [hem,card_empty] at hx
        omega
      have hh : (M x).card + (M y).card ≤ k-1+(k+1) := hd _ x.2 _ y.2 hn hg
      omega
    have := hnear y hxy
    have := hw y
    omega
  · intro y hy hdeg
    have hxy : ¬ Disjoint (M x) (M y) := by
      intro hg
      obtain ⟨c,hc'⟩ := card_pos.mp hy
      obtain ⟨u,hu,hcu,hwt⟩ := disjoint_extreme_branch_one hconn hκ hk x.2 y.2 hx hdeg hg
        (mem_inter.mp hc').2
      have := hb c (mem_inter.mp hc').1 u hu hcu
      omega
    have := hnear y hxy
    omega

end WOW199
