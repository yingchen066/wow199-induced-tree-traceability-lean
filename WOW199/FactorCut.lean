/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ComponentBudget

/-!
# Cuts with few incidences per exceptional vertex

The exceptional vertices in a minimal obstruction to a 2-factor meet at
most one component apiece. A maximum row that sees a contact of a connected
exceptional set must see all of them. The equality case in the incidence
bound would then give a binary code violating the Plotkin bound.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
namespace FactorCut
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

/-- An equidistant family cannot share three fixed columns in this range. -/
private lemma code (k : ℕ) (hk : 4 ≤ k) (M : α → Finset β) (X : Finset α)
    (hx : k ≤ X.card+1) (hm : Fintype.card β+1 ≤ 2*k)
    (B : Finset β) (hb : 3 ≤ B.card)
    (hfix : ∀ x ∈ X, B ⊆ M x)
    (hd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → k ≤ 2*(M y \ M x).card) : False := by
  classical
  let U := univ \ B
  have hu : U.card+4 ≤ 2*k := by
    have := card_sdiff_add_card_eq_card (subset_univ B)
    rw [card_univ] at this
    unfold U; omega
  let D (x y : α) (c : β) := if c ∈ M y ∧ c ∉ M x then 1 else 0
  have hs (x : α) (h : x ∈ X) (y : α) :
      (M y \ M x).card = ∑ c ∈ U, D x y c := by
    have he : M y \ M x = U.filter (fun c => c ∈ M y ∧ c ∉ M x) := by
      ext c
      simp only [mem_sdiff,mem_filter,U,mem_univ]
      exact ⟨fun ⟨h1,h2⟩ => ⟨⟨trivial,fun h3 => h2 (hfix x h h3)⟩,h1,h2⟩,fun h => h.2⟩
    rw [he,card_filter]
  have hlo : X.card*((X.card-1)*k) ≤ ∑ x ∈ X, ∑ y ∈ X, 2*(M y \ M x).card := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x h
    have hl := sum_le_sum (s := X.erase x)
      (fun y hy => hd x h y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)
    rw [sum_const, smul_eq_mul,card_erase_of_mem h] at hl
    exact hl.trans (sum_le_sum_of_subset (erase_subset _ _))
  have he : (∑ x ∈ X, ∑ y ∈ X, 2*(M y \ M x).card) =
      ∑ c ∈ U, ∑ x ∈ X, ∑ y ∈ X, 2*D x y c := by
    rw [sum_comm (s := U)]
    apply sum_congr rfl
    intro x h
    rw [sum_comm (s := U)]
    exact sum_congr rfl fun y _ => by rw [hs x h y,mul_sum]
  rw [he] at hlo
  have hcol : ∀ c ∈ U, 2*(∑ x ∈ X, ∑ y ∈ X, 2*D x y c) ≤ X.card*X.card := by
    intro c _
    let L := X.filter fun y => c ∈ M y
    have he' : ∀ x ∈ X, (∑ y ∈ X, 2*D x y c) = if c ∈ M x then 0 else 2*L.card := by
      intro x _
      by_cases hh : c ∈ M x
      · simp [D,hh]
      · simp only [D,hh,not_false_eq_true,and_true,↓reduceIte,L,card_filter,mul_sum]
    rw [sum_congr rfl he', sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
    have hsum := card_filter_add_card_filter_not (s := X) (fun y => c ∈ M y)
    unfold L
    nlinarith [sq_nonneg ((X.filter (fun y => c ∈ M y)).card -
      ((X.filter (fun y => c ∉ M y)).card : ℤ))]
  have hhi := sum_le_sum hcol
  rw [← mul_sum,sum_const,smul_eq_mul] at hhi
  have hp : 0 < X.card := by omega
  have hh : 2*((X.card-1)*k) ≤ U.card*X.card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [hhi,hlo]
  zify [show 1 ≤ X.card by omega] at hh
  nlinarith

omit [DecidableEq α] in
private lemma count (S : Finset α) (M : α → Finset β) (U : Finset β) :
    (∑ x ∈ S, (M x \ (univ \ U)).card) = ∑ c ∈ U, (S.filter fun x => c ∈ M x).card := by
  classical
  simp only [show ∀ x, M x \ (univ \ U) = U ∩ M x by intro x; ext; simp [and_comm],
    ← filter_mem_eq_inter,card_filter]
  rw [sum_comm]

/-- A sharp incidence estimate when the exceptional vertices are sparse. -/
private lemma incidence (k b : ℕ) (hk : 4 ≤ k) (hb : 1 ≤ b)
    (S W : Finset α) (hw : W ⊆ S) (M : α → Finset β)
    (hrow : ∀ x ∈ S, (M x).card ≤ k+1)
    (hcol : ∀ c, k ≤ (S.filter fun x => c ∈ M x).card)
    (hfar : ∀ x ∈ S, ∀ y ∈ S, (M x).card = k+1 → Disjoint (M x) (M y) → (M y).card < k)
    (hnear : ∀ x ∈ S, ∀ y ∈ S, (M x).card = k+1 → ¬ Disjoint (M x) (M y) →
      2*(M y \ M x).card + 1 ≤ (M y).card)
    (hd : (∑ v ∈ W, (M v).card) ≤ 3*b)
    (hsmall : ∃ c, 1 ≤ (W.filter fun v => c ∈ M v).card ∧ (W.filter fun v => c ∈ M v).card ≤ b)
    (hthree : b = 1 → 3 ≤ (W.biUnion M).card)
    (hgroup : b = 1 → ∀ x ∈ S \ W, (M x).card = k+1 →
      ¬ Disjoint (W.biUnion M) (M x) → W.biUnion M ⊆ M x) :
    Fintype.card β ≤ (S \ W).card + b := by
  classical
  let R := S \ W
  let P := R.filter fun x => (M x).card = k+1
  let N := R \ P
  let B := W.biUnion M
  let d := ∑ v ∈ W, (M v).card
  let m := Fintype.card β
  have hpr : P ⊆ R := filter_subset _ _
  have hps : P ⊆ S := hpr.trans sdiff_subset
  have hp : ∀ x ∈ P, (M x).card = k+1 := fun _ hx => (mem_filter.mp hx).2
  have hns : N ⊆ S := sdiff_subset.trans sdiff_subset
  have hn : ∀ x ∈ N, (M x).card ≤ k := by
    intro x hx
    have hne : (M x).card ≠ k+1 := fun he =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    have := hrow x (hns hx)
    omega
  have hcard : N.card + P.card = R.card := card_sdiff_add_card_eq_card hpr
  change d ≤ _ at hd
  change m ≤ R.card + b
  by_contra! h
  have hinc (T : Finset β) :
      k*m ≤ k*T.card + (∑ y ∈ N, (M y \ T).card) +
         (∑ y ∈ P, (M y \ T).card) + (∑ y ∈ W, (M y \ T).card) := by
    have hl := sum_le_sum (s := univ \ T) (fun c _ => hcol c)
    rw [sum_const,smul_eq_mul,← count,show univ \ (univ \ T) = T by ext; simp,
      ← sum_sdiff hw,← sum_sdiff hpr] at hl
    have hc : (univ \ T).card + T.card = m := by
      rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    unfold N
    nlinarith only [hl,congrArg (k * ·) hc]
  have hall : k*m ≤ (∑ y ∈ N, (M y).card) + P.card*(k+1) + d := by
    have hl := hinc ∅
    simp only [card_empty,mul_zero,zero_add,sdiff_empty] at hl
    rw [sum_congr rfl hp, sum_const,smul_eq_mul] at hl
    exact hl
  have hneed : k*(b+1) ≤ P.card+d := by
    have hu := sum_le_sum hn
    rw [sum_const,smul_eq_mul] at hu
    linarith only [hall,hu,Nat.mul_le_mul_left k (show N.card+P.card+b+1 ≤ m by omega)]
  have hpos : 0 < P.card := by nlinarith only [hk,hb,hneed,hd]
  let L (x : α) := ∑ v ∈ W, (M v ∩ M x).card
  have hin (x : α) (hx : x ∈ P) :
      2*k*m + 4*N.card + k + 2*L x ≤
        2*k*(k+1) + 2*(k*N.card + (∑ y ∈ N, (k-(M y).card))) + P.card*k + 2*d := by
    have hw' : (∑ v ∈ W, (M v \ M x).card) + L x = d := by
      unfold L d
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => card_sdiff_add_card_inter _ _
    have hn' : ∀ y ∈ N, (M y \ M x).card+2 ≤ k + (k-(M y).card) := by
      intro y hy
      by_cases hdis : Disjoint (M x) (M y)
      · have := hfar _ (hps hx) _ (hns hy) (hp _ hx) hdis
        have := card_le_card (show (M y \ M x) ⊆ M y from sdiff_subset)
        omega
      · have := hnear _ (hps hx) _ (hns hy) (hp _ hx) hdis
        have := hn _ hy
        omega
    have hn'' := sum_le_sum hn'
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hn''
    have hp' : ∀ y ∈ P.erase x, 2*(M y \ M x).card ≤ k := by
      intro y hy
      have hpy := mem_of_mem_erase hy
      have hy' := hp _ hpy
      have hdis : ¬ Disjoint (M x) (M y) := fun he =>
        (show ¬ (M y).card < k by omega) (hfar _ (hps hx) _ (hps hpy) (hp _ hx) he)
      have := hnear _ (hps hx) _ (hps hpy) (hp _ hx) hdis
      omega
    have hp'' := sum_le_sum hp'
    rw [← mul_sum,sum_const,smul_eq_mul] at hp''
    have h1 := hinc (M x)
    rw [hp x hx, ← add_sum_erase _ _ hx,sdiff_self,bot_eq_empty,card_empty,zero_add] at h1
    nlinarith only [hw', hn'', hp'', h1, congrArg (· * k) (card_erase_add_one hx)]
  let E := ∑ y ∈ N, (k-(M y).card)
  have he : E + k*(b+1) ≤ P.card + d := by
    have heq : E + (∑ y ∈ N, (M y).card) = N.card*k := by
      unfold E
      rw [← sum_add_distrib, sum_congr rfl (fun y hy => Nat.sub_add_cancel (hn y hy)),sum_const,
        smul_eq_mul]
    linarith only [hall,heq,Nat.mul_le_mul_left k (show N.card+P.card+b+1 ≤ m by omega)]
  have hbound (x : α) (hx : x ∈ P) :
      4*N.card + 2*L x + (k-2)*E + (b-1)*k*(k-1) ≤ 6*b := by
    have h1 := hin x hx
    unfold E at *
    have h2 := Nat.mul_le_mul_left k he
    have h3 := Nat.mul_le_mul_left k (show N.card+P.card+b+1 ≤ m by omega)
    have h4 := Nat.mul_le_mul_left k hd
    zify [show 1 ≤ b by omega,show 1 ≤ k by omega,show 2 ≤ k by omega] at h1 h2 h3 h4 hd ⊢
    linarith only [h1,h2,h3,h4,hd]
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have hf := hbound x hx
  have hkb : 12 ≤ k*(k-1) := Nat.mul_le_mul (by omega : 4 ≤ k) (by omega : 3 ≤ k-1)
  have hh := Nat.mul_le_mul_left (b-1) hkb
  rw [← mul_assoc] at hh
  have hb2 : b ≤ 2 := by omega
  obtain ⟨c,hc,hc'⟩ := hsmall
  let X := P.filter fun v => c ∈ M v
  have hX : k ≤ X.card + N.card + b := by
    have filter_sdiff (U V : Finset α) :
        (U \ V).filter (fun v => c ∈ M v) =
          (U.filter (fun v => c ∈ M v)) \ (V.filter (fun v => c ∈ M v)) := by
      ext v
      simp only [mem_filter,mem_sdiff]
      tauto
    have h1 := hcol c
    rw [← card_sdiff_add_card_eq_card (filter_subset_filter (fun v => c ∈ M v) hw),
      ← filter_sdiff,← card_sdiff_add_card_eq_card
       (filter_subset_filter (fun v => c ∈ M v) hpr),← filter_sdiff] at h1
    have hu := card_filter_le N (fun v => c ∈ M v)
    unfold N at hu
    unfold X N
    omega
  have hn1 : N.card ≤ 1 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨hzP,hcz⟩ := mem_filter.mp hz
  obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < _ from hc)
  obtain ⟨hwW,hcw⟩ := mem_filter.mp hw'
  have hl : 1 ≤ L z := (show 1 ≤ (M w ∩ M z).card from
    card_pos.mpr ⟨c,mem_inter.mpr ⟨hcw,hcz⟩⟩).trans
      (single_le_sum (f := fun v => (M v ∩ M z).card) (fun _ _ => Nat.zero_le _) hwW)
  have hh' := hbound z hzP
  have hb1 : b = 1 := by omega
  subst b
  have hfix (v : α) (hv : v ∈ X) : B ⊆ M v := by
    obtain ⟨hvP,hcv⟩ := mem_filter.mp hv
    exact hgroup rfl v (hpr hvP) (hp v hvP)
      (not_disjoint_iff.mpr ⟨c,mem_biUnion.mpr ⟨w,hwW,hcw⟩,hcv⟩)
  have hd3 : d = 3 := le_antisymm hd ((hthree rfl).trans card_biUnion_le)
  have hL (v : α) (hv : v ∈ X) : L v = d := by
    exact sum_congr rfl fun u hu =>
      congrArg card (inter_eq_left.mpr (fun _ h => hfix v hv (mem_biUnion.mpr ⟨u,hu,h⟩)))
  rw [hL z hz] at hh'
  have hn0 : N.card = 0 := by omega
  have hne : N = ∅ := card_eq_zero.mp hn0
  have hmk : 2*k*m + k + 6 ≤ 2*k*(k+1) + P.card*k + 6 := by
    have hz' := hin z hzP
    rw [hL z hz,hd3,hne] at hz'
    simpa using hz'
  have hpc : P.card+3 = 2*k := by
    have h1 : P.card + 2 ≤ m := by omega
    nlinarith only [hk,hneed,hd3,hmk,h1]
  have hmc : m+1 ≤ 2*k := by nlinarith only [hmk,hpc,hk]
  refine code k hk M X (by omega) hmc B (hthree rfl) hfix ?_
  intro u hu v hv huv
  have huP := (mem_filter.mp hu).1
  have hvP := (mem_filter.mp hv).1
  have hw0 : ∑ w ∈ W, (M w \ M u).card = 0 := by
    apply sum_eq_zero
    intro t ht
    rw [sdiff_eq_empty_iff_subset.mpr (fun a ha => hfix u hu (mem_biUnion.mpr ⟨t,ht,ha⟩)),card_empty]
  have h1 := hinc (M u)
  rw [hne,sum_empty,hw0,add_zero,add_zero,hp _ huP,← add_sum_erase _ _ huP,
    sdiff_self,bot_eq_empty,card_empty,zero_add] at h1
  by_contra! hlt
  have hlt' : (∑ y ∈ P.erase u, 2*(M y \ M u).card) < ∑ _ ∈ P.erase u, k := by
    refine sum_lt_sum ?_ ⟨v,mem_erase.mpr ⟨huv.symm,hvP⟩,hlt⟩
    intro y hy
    have hyP := mem_of_mem_erase hy
    have hy' := hp _ hyP
    have hdis : ¬ Disjoint (M u) (M y) := fun he' =>
      (show ¬ (M y).card < k by omega) (hfar _ (hps huP) _ (hps hyP) (hp _ huP) he')
    have := hnear _ (hps huP) _ (hps hyP) (hp _ huP) hdis
    omega
  rw [← mul_sum,sum_const,smul_eq_mul] at hlt'
  linarith only [h1,hlt', congrArg (· * k) (card_erase_add_one huP), congrArg (· * k) hpc,
    Nat.mul_le_mul_left k (show P.card + 2 ≤ m by omega)]

end FactorCut

/-- A sharper form of the grouped component estimate for the sparse cuts
arising in the 2-factor criterion. For b = 1 the exceptional set is
connected, meets three components and each of its vertices sees at most one.
For larger b only the aggregate and one column bound are needed. -/
theorem factor_cut_bound {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (S W : Finset α) (hw : W ⊆ S)
    (b : ℕ) (hb : 1 ≤ b) (hd : (∑ w ∈ W, (compNbhd G S w).card) ≤ 3*b)
    (hsmall : open scoped Classical in ∃ c,
      1 ≤ (W.filter fun v => c ∈ compNbhd G S v).card ∧
      (W.filter fun v => c ∈ compNbhd G S v).card ≤ b)
    (hthree : open scoped Classical in b = 1 → 3 ≤ (W.biUnion (compNbhd G S)).card)
    (hcon : b = 1 → (G.induce (W : Set α)).Connected)
    (hthin : b = 1 → ∀ w ∈ W, (compNbhd G S w).card ≤ 1) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ (S \ W).card + b := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M := compNbhd G S
  set k := vertexConnectivity G
  have ht : largestInducedTreeSize G ≤ k+2 := by omega
  by_cases hsep : 2 ≤ Nat.card H.ConnectedComponent
  swap
  · change Nat.card H.ConnectedComponent ≤ _
    omega
  have hu : ∀ x ∈ S, (M x).card ≤ k+1 := by
    intro x hx
    have := nonClique_component_nbhd_bound G hκ S x hx
    unfold M
    omega
  obtain ⟨hnear,hna,hfar⟩ := componentNeighborhood_bounds G hconn (by omega : 1 ≤ k) ht S hu
  change Nat.card H.ConnectedComponent ≤ _
  rw [Nat.card_eq_fintype_card]
  refine FactorCut.incidence k b hk hb S W hw M hu ?_ ?_ ?_ hd hsmall hthree ?_
  · intro c
    apply (cgc_kappa_le_comp_deg G S hsep c).trans
    exact card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      mem_compNbhd.mpr (mem_filter.mp hx).2⟩)
  · intro x hx y hy hmax hdis
    have hne : x ≠ y := by
      intro he; subst y
      rw [disjoint_self.mp hdis,bot_eq_empty,card_empty] at hmax
      omega
    have hl : (M x).card + (M y).card ≤ k-1+(k+1) := hfar _ hx _ hy hne hdis
    omega
  · intro x hx y hy hmax hnd
    by_cases hxy : x = y
    · subst y
      simp only [sdiff_self,bot_eq_empty,card_empty]
      omega
    have hl : (M x \ M y).card + (M y \ M x).card ≤ k :=
      hnear x hx y hy hxy (.inr (not_disjoint_iff.mp hnd |>.imp fun _ => mem_inter.mpr))
    have hx' := card_sdiff_add_card_inter (M x) (M y)
    have hy' := card_sdiff_add_card_inter (M y) (M x)
    rw [inter_comm] at hy'
    omega
  intro he x hx hmax hhit
  obtain ⟨hxS,hxW⟩ := mem_sdiff.mp hx
  have hne (v) (hv : v ∈ W) : x ≠ v := fun h => hxW (h ▸ hv)
  have hadj (v) (hv : v ∈ W) (h : ¬ Disjoint (M x) (M v)) : G.Adj x v := by
    by_contra hno
    have hl : (M x \ M v).card + (M v \ M x).card ≤ k-1 :=
      hna x hxS v (hw hv) (hne v hv) hno (not_disjoint_iff.mp h |>.imp fun _ => mem_inter.mpr)
    have := card_sdiff_add_card_inter (M x) (M v)
    have h1 := (card_le_card (show M x ∩ M v ⊆ M v from inter_subset_right)).trans (hthin he v hv)
    omega
  have hstep (w v : α) (hw' : w ∈ W) (hv : v ∈ W)
      (hxw : G.Adj x w) (hwv : G.Adj w v) : G.Adj x v := by
    by_contra hno
    have hdis : Disjoint (M x) (M v) := Classical.byContradiction fun h => hno (hadj v hv h)
    have htree := chain_with_end_leaves_le_tree G S [x,w,v] (by simp)
      (by simp [hxS,hw hw',hw hv]) (by simp [hxw.ne,hwv.ne,hne _ hv])
      (by
        intro i hi
        simp only [List.length_cons,List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact .inl hxw
        · exact .inl hwv)
      (by
        intro i j hi hj hij
        simp only [List.length_cons,List.length_nil] at hj
        have hi0 : i = 0 := by omega
        have hj2 : j = 2 := by omega
        subst i j
        exact ⟨hno,fun _ h => disjoint_left.mp hdis (mem_compNbhd.mpr h.1) (mem_compNbhd.mpr h.2)⟩)
      (M x \ M w) ∅ (by simp)
      (fun _ hc => mem_compNbhd.mp (mem_sdiff.mp hc).1)
      (by
        intro c hc i hi hi' h
        simp only [List.length_cons,List.length_nil] at hi
        rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
        · exact (mem_sdiff.mp hc).2 (mem_compNbhd.mpr h)
        · exact disjoint_left.mp hdis (mem_sdiff.mp hc).1 (mem_compNbhd.mpr h))
      (by simp) (by simp)
    have hl : 3 + (M x \ M w).card + 0 ≤ k+2 := htree.1.trans ht
    have := card_sdiff_add_card_inter (M x) (M w)
    have h1 := (card_le_card (show M x ∩ M w ⊆ M w from inter_subset_right)).trans (hthin he w hw')
    omega
  have hwalk : ∀ {w v : ↥(W : Set α)}, (G.induce (W : Set α)).Walk w v →
      G.Adj x w.1 → G.Adj x v.1 := by
    intro w v p
    induction p with
    | nil => exact id
    | @cons w z v h _ ih => exact fun ha => ih (hstep _ _ w.2 z.2 ha h)
  obtain ⟨c,hc,hcx⟩ := not_disjoint_iff.mp hhit
  obtain ⟨w,hw',hcw⟩ := mem_biUnion.mp hc
  have hxw := hadj w hw' (not_disjoint_iff.mpr ⟨c,hcx,hcw⟩)
  intro a ha
  obtain ⟨v,hv,hav⟩ := mem_biUnion.mp ha
  obtain ⟨p⟩ := hcon he ⟨w,hw'⟩ ⟨v,hv⟩
  have hxv := hwalk p hxw
  have hl : (M x \ M v).card + (M v \ M x).card ≤ k :=
    hnear x hxS v (hw hv) (hne _ hv) (.inl hxv)
  have hdis : ¬ Disjoint (M x) (M v) := by
    intro h
    rw [sdiff_eq_self_of_disjoint h] at hl
    omega
  obtain ⟨j,hjx,hjv⟩ := not_disjoint_iff.mp hdis
  have heq := card_le_one_iff.mp (hthin he v hv) hjv hav
  exact heq ▸ hjx

end WOW199
