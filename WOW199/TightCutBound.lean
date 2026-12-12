/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.UniversalToughness

/-!
# Size of a tight cut

Rows are vertices of S, columns are components of G − S. If the number of
columns is one more than the number of rows, then |S| < 2κ. We compare
the columns missed by two different rows of maximum possible degree.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph

namespace TightCut

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

omit [Fintype Y] in
open scoped Classical in
theorem count_columns (M : X → Finset Y) (U : Finset Y) :
    ∑ x, (U ∩ M x).card = ∑ c ∈ U, (univ.filter fun x => c ∈ M x).card := by
  classical
  simp only [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]

open scoped Classical in
theorem total (M : X → Finset Y) :
    ∑ x, (M x).card = ∑ c, (univ.filter fun x => c ∈ M x).card := by
  simpa using count_columns M univ

open scoped Classical in
structure Large (M : X → Finset Y) (k r : ℕ) : Prop where
  pos : 1 ≤ k
  rows : Fintype.card X = 2*k+r
  cols : Fintype.card Y = 2*k+r+1
  lower : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card
  upper : ∀ x, (M x).card ≤ k+1
  far : ∀ x y, (M x).card = k+1 → Disjoint (M x) (M y) → (M y).card < k
  near : ∀ x y, (M x).card = k+1 → ¬ Disjoint (M x) (M y) →
    (M x \ M y).card + (M y \ M x).card ≤ k
  bridge : ∀ x y v, (M x).card = k+1 → Disjoint (M x) (M y) →
    ¬ Disjoint (M x) (M v) → ¬ Disjoint (M y) (M v) →
    (M y).card + 2 ≤ (M v).card

namespace Large

variable {M : X → Finset Y} {k r : ℕ} (h : Large M k r)

def cost (M : X → Finset Y) (k : ℕ) (v : X) := k+1 - (M v).card
noncomputable def big (M : X → Finset Y) (k : ℕ) := univ.filter fun v => (M v).card = k+1
open scoped Classical in
noncomputable def exc (M : X → Finset Y) (x : X) := univ.filter fun v => Disjoint (M x) (M v)
open scoped Classical in
noncomputable def bad (M : X → Finset Y) (k : ℕ) :=
  univ.filter fun v => ∃ x ∈ big M k, Disjoint (M x) (M v)

variable [DecidableEq X]

omit [Fintype Y] [DecidableEq Y] [DecidableEq X] in
@[simp] lemma in_big {v : X} : v ∈ big M k ↔ (M v).card = k+1 := by simp [big]
omit [Fintype Y] [DecidableEq X] in
@[simp] lemma in_exc {v x : X} : v ∈ exc M x ↔ Disjoint (M x) (M v) := by
  classical
  simp [exc]
omit [Fintype Y] [DecidableEq X] in
@[simp] lemma in_bad {v : X} : v ∈ bad M k ↔ ∃ x ∈ big M k, Disjoint (M x) (M v) := by
  classical
  simp [bad]

omit [Fintype Y] [DecidableEq X] in
lemma exc_sub {x : X} (hx : x ∈ big M k) : exc M x ⊆ bad M k :=
  fun _ hv => in_bad.mpr ⟨x, hx, in_exc.mp hv⟩

include h

omit [DecidableEq X] in
lemma bad_lt {v : X} (hv : v ∈ bad M k) : (M v).card < k := by
  obtain ⟨x,hx,hd⟩ := in_bad.mp hv
  exact h.far x v (in_big.mp hx) hd

omit [DecidableEq X] in
lemma budget : (∑ v, cost M k v) ≤ k+r := by
  have hl : (2*k+r+1)*k ≤ ∑ v, (M v).card := by
    rw [total]
    simpa [h.cols] using sum_le_sum (s := univ) (fun c _ => h.lower c)
  have he : (∑ v, cost M k v) + (∑ v, (M v).card) = (2*k+r)*(k+1) := by
    rw [← sum_add_distrib]
    simp [cost, Nat.sub_add_cancel (h.upper _), h.rows]
  nlinarith

lemma reserve : k + (bad M k).card ≤ (big M k).card := by
  have hpt : ∀ v : X, 1 + (if v ∈ bad M k then 1 else 0 : ℕ) ≤
      cost M k v + (if v ∈ big M k then 1 else 0 : ℕ) := by
    intro v
    unfold cost
    split
    · rename_i hv
      have := h.bad_lt hv
      omega
    · simp only [in_big]
      have := h.upper v
      split <;> omega
  have ht := sum_le_sum (s := univ) (fun v _ => hpt v)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ,
    sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, h.rows] at ht
  have := h.budget
  omega

omit [DecidableEq X] in
lemma diff {x v : X} (hx : x ∈ big M k) (hv : v ∉ exc M x) :
    2*(M v \ M x).card + cost M k v ≤ k := by
  have hp := h.near x v (in_big.mp hx) (mt in_exc.mpr hv)
  have h1 := card_sdiff_add_card_inter (M x) (M v)
  have h2 := card_sdiff_add_card_inter (M v) (M x)
  rw [inter_comm] at h2
  have := in_big.mp hx
  have := h.upper v
  unfold cost
  omega

/-- The columns outside each maximum row need at least k attachments apiece.
Ordinary rows supply at most k/2, and the pivot itself supplies none. -/
lemma demand {x : X} (hx : x ∈ big M k) :
    (r+1)*k + (exc M x).card*k + (∑ v ∈ univ \ exc M x, cost M k v)
      ≤ ∑ v ∈ exc M x, 2*(M v).card := by
  classical
  let U := univ \ M x
  have hU : U.card = k+r := by
    rw [show U = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ, h.cols,
      in_big.mp hx]
    omega
  have hl : (k+r)*k ≤ ∑ v, (U ∩ M v).card := by
    rw [count_columns]
    simpa [hU] using sum_le_sum (s := U) (fun c _ => h.lower c)
  let A := univ \ exc M x
  have hn : x ∈ A := by
    have := in_big.mp hx
    simp [A, disjoint_self]
    exact card_pos.mp (by omega) |>.ne_empty
  have hh : (∑ v ∈ A, 2*(U ∩ M v).card) + (∑ v ∈ A, cost M k v) + k ≤ A.card*k := by
    have ht : ∀ v ∈ A, 2*(U ∩ M v).card + cost M k v + (if v = x then k else 0) ≤ k := by
      intro v hv
      have hu : U ∩ M v = M v \ M x := by ext; simp [U, and_comm]
      rw [hu]
      split
      · subst v
        simp [cost, in_big.mp hx]
      · exact h.diff hx (mem_sdiff.mp hv).2
    simpa [sum_add_distrib, hn] using sum_le_sum ht
  have hu := sum_le_sum (s := exc M x)
    (fun v _ => Nat.mul_le_mul_left 2 (card_le_card (show U ∩ M v ⊆ M v from inter_subset_right)))
  have ha := sum_sdiff (s₁ := exc M x) (subset_univ _) (f := fun v => 2*(U ∩ M v).card)
  rw [← mul_sum (s := univ)] at ha
  have hcard : A.card + (exc M x).card = 2*k+r := by
    rw [← h.rows, ← card_univ, ← card_sdiff_add_card_eq_card (subset_univ (exc M x))]
  change (∑ v ∈ A, _) + _ = _ at ha
  change _ + (∑ v ∈ A, _) ≤ _
  nlinarith [congrArg (· * k) hcard]


lemma many {x : X} (hx : x ∈ big M k) : r+1 ≤ (exc M x).card := by
  have hu := sum_le_sum (s := exc M x) (f := fun v => 2*(M v).card)
    (g := fun _ => 2*k) fun v hv => by
      have := h.bad_lt (exc_sub hx hv)
      omega
  rw [sum_const, smul_eq_mul] at hu
  apply Nat.le_of_mul_le_mul_right _ h.pos
  have hd := (Nat.le_add_right _ _).trans (h.demand hx)
  nlinarith

lemma strict_many {x : X} (hx : x ∈ big M k) : r+2 ≤ (exc M x).card := by
  have hh := h.many hx
  have hu := sum_lt_sum_of_nonempty (s := exc M x) (f := fun v => 2*(M v).card)
    (g := fun _ => 2*k) (card_pos.mp (by omega)) fun v hv => by
      have := h.bad_lt (exc_sub hx hv)
      omega
  rw [sum_const, smul_eq_mul] at hu
  have hd := (Nat.le_add_right _ _).trans (h.demand hx)
  by_contra! hc
  nlinarith [show (exc M x).card = r+1 by omega]

lemma big_hits (c : Y) : ∃ z ∈ big M k, c ∈ M z := by
  have hres := h.reserve
  obtain ⟨x,hx⟩ := card_pos.mp (by have := h.pos; omega : 0 < (big M k).card)
  have hm := (h.many hx).trans (card_le_card (exc_sub hx))
  by_contra! hno
  have hs : Disjoint (big M k) (univ.filter fun v => c ∈ M v) :=
    disjoint_left.mpr fun v hv hc => hno v hv (mem_filter.mp hc).2
  have hu := card_le_univ (big M k ∪ (univ.filter fun v => c ∈ M v))
  rw [card_union_of_disjoint hs, h.rows] at hu
  have := h.lower c
  omega

/-- If x misses y and z is a maximum row meeting y, a row v disjoint from
z of degree at most |M y| cannot meet both x and y. -/
lemma two_pivots {x y z : X} {w : ℕ} (hx : x ∈ big M k) (hy : y ∈ exc M x)
    (hw : (M y).card + w = k) (hz : z ∈ big M k) (hyz : y ∉ exc M z)
    (hmax : ∀ v ∈ bad M k, (M v).card ≤ (M y).card)
    {v : X} (hv : v ∈ exc M z) :
    2*(M v).card ≤ k+2*r+2*w ∧ (v ∈ exc M x → 2*(M v).card + 1 ≤ k+2*r+w) := by
  have hxy := in_exc.mp hy
  have hlt := h.bad_lt (exc_sub hx hy)
  have hz' := in_big.mp hz
  have hx' := in_big.mp hx
  have he : ∀ t : X, v ∈ exc M t →
      (M v).card + (M t \ M z).card + (M z).card ≤ 2*k+r+1 := by
    intro t ht
    have h1 : Disjoint (M v) (M t \ M z) :=
      (in_exc.mp ht).symm.mono_right sdiff_subset
    have h2 : Disjoint (M v ∪ (M t \ M z)) (M z) :=
      disjoint_union_left.mpr ⟨(in_exc.mp hv).symm, sdiff_disjoint⟩
    have hl := card_le_univ ((M v ∪ (M t \ M z)) ∪ M z)
    rwa [card_union_of_disjoint h2, card_union_of_disjoint h1, h.cols] at hl
  -- Use the *other* row's complement when v misses one of x,y.
  have hdx : x ∉ exc M z := by
    intro hzx
    have := h.bad_lt (exc_sub hz hzx)
    omega
  have lx := h.diff hz hdx
  have ly := h.diff hz hyz
  unfold cost at lx ly
  have hdn : (M z ∩ M x).card + (M z ∩ M y).card ≤ k+1 := by
    have hd : Disjoint (M z ∩ M x) (M z ∩ M y) := hxy.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, ← hz']
    exact card_le_card inter_subset_left
  have hmx := hmax v (exc_sub hz hv)
  have h1 := card_sdiff_add_card_inter (M x) (M z)
  have h2 := card_sdiff_add_card_inter (M y) (M z)
  rw [inter_comm] at h1 h2
  by_cases hvx : v ∈ exc M x
  · have h3 := he x hvx
    omega
  · have hvy : v ∈ exc M y := by
      by_contra hvy
      have := h.bridge x y v hx' hxy (mt in_exc.mpr hvx) (mt in_exc.mpr hvy)
      omega
    have h3 := he y hvy
    refine ⟨?_, fun hvx' => (hvx hvx').elim⟩
    omega

omit [DecidableEq X] in
lemma column_extra (c : Y) :
    (univ.filter fun v => c ∈ M v).card + (∑ v, cost M k v) ≤ 2*k+r := by
  classical
  let d := fun c : Y => (univ.filter fun v => c ∈ M v).card
  have ht : (∑ v, cost M k v) + (∑ c, d c) = (2*k+r)*(k+1) := by
    unfold d
    rw [← total, ← sum_add_distrib]
    simp [cost, Nat.sub_add_cancel (h.upper _), h.rows]
  have hl := sum_le_sum (s := univ.erase c) (fun i _ => h.lower i)
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, h.cols,
    Nat.add_sub_cancel] at hl
  rw [← add_sum_erase _ d (mem_univ c)] at ht
  change _ ≤ ∑ i ∈ _, d i at hl
  change d c + _ ≤ _
  nlinarith

/-- A row of degree k−1 missed by at least one maximum row has a column
common to all maximum rows missing it. -/
lemma common {y : X} (hydeg : (M y).card + 1 = k)
    (hk : 2 ≤ k) :
    ∃ c, ∀ x ∈ big M k, y ∈ exc M x → c ∈ M x := by
  obtain ⟨d,hd⟩ := card_pos.mp (by omega : 0 < (M y).card)
  obtain ⟨z,hz,hdz⟩ := h.big_hits d
  have hzy : y ∉ exc M z := fun hyz => disjoint_left.mp (in_exc.mp hyz) hdz hd
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (M z \ M y).card by
    have ht := card_sdiff_add_card_inter (M z) (M y)
    have hu := card_le_card (show M z ∩ M y ⊆ M y from inter_subset_right)
    have := in_big.mp hz
    omega)
  refine ⟨c, fun x hx hxy => ?_⟩
  have hzx : x ∉ exc M z := by
    intro h'
    have := h.bad_lt (exc_sub hz h')
    have := in_big.mp hx
    omega
  have hxz := h.diff hz hzx
  have hyz := h.diff hz hzy
  unfold cost at hxz hyz
  have hx' := in_big.mp hx
  have hz' := in_big.mp hz
  have hs : M z ∩ M x ⊆ M z \ M y := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp hi).1, disjoint_left.mp (in_exc.mp hxy) (mem_inter.mp hi).2⟩
  have he : M z ∩ M x = M z \ M y := by
    apply eq_of_subset_of_card_le hs
    have h1 := card_sdiff_add_card_inter (M x) (M z)
    have h2 := card_sdiff_add_card_inter (M y) (M z)
    have h3 := card_sdiff_add_card_inter (M z) (M y)
    rw [inter_comm] at h1 h2
    omega
  exact (mem_inter.mp (he.symm ▸ hc : c ∈ M z ∩ M x)).2

lemma small_r (hk : 2 ≤ k) : 2*r + 4 < k := by
  classical
  by_contra! hk'
  let P := big M k
  let B := bad M k
  let D := ∑ v, cost M k v
  have hp : k+B.card ≤ P.card := h.reserve
  have hp0 : 0 < P.card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hp0
  have hl : r+2 ≤ B.card := (h.strict_many hz).trans (card_le_card (exc_sub hz))
  have hD : D ≤ k+r := h.budget
  let E := k+r-D
  have he : D+E = k+r := by omega
  have hbudget : k+E+B.card ≤ P.card := by
    have hpt : ∀ v : X, 1 + (if v ∈ B then 1 else 0 : ℕ) ≤
        cost M k v + (if v ∈ P then 1 else 0 : ℕ) := by
      intro v
      by_cases hv : v ∈ B
      · have := h.bad_lt hv
        rw [ite_eq_left hv]
        unfold cost
        omega
      · rw [ite_eq_right hv]
        simp only [P, in_big, cost]
        have := h.upper v
        split <;> omega
    have ht := sum_le_sum (s := univ) (fun v _ => hpt v)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ,
      sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, h.rows] at ht
    unfold D at he
    omega
  let F := fun y => P.filter fun x => y ∈ exc M x
  have hF : ∀ y ∈ B, 3*(F y).card ≤ P.card * cost M k y + E := by
    intro y hy
    have hy' := h.bad_lt hy
    by_cases hd : (M y).card + 1 = k
    · obtain ⟨c,hc⟩ := h.common hd hk
      have hs : F y ⊆ univ.filter fun v => c ∈ M v := by
        intro v hv
        exact mem_filter.mpr ⟨mem_univ _, hc v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩
      have hcol : (univ.filter fun v => c ∈ M v).card + D ≤ 2*k+r := h.column_extra c
      rw [show cost M k y = 2 by unfold cost; omega]
      have := card_le_card hs
      omega
    · have hcost : 3 ≤ cost M k y := by unfold cost; omega
      have hs : (F y).card ≤ P.card := card_le_card (filter_subset _ _)
      nlinarith
  have hdc : ∑ y ∈ B, (F y).card = ∑ x ∈ P, (exc M x).card := by
    unfold F
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (exc_sub hx)]
  have hlb := sum_le_sum (s := P) (fun x hx => h.strict_many hx)
  rw [sum_const, smul_eq_mul, ← hdc] at hlb
  have hub := sum_le_sum hF
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hub
  have hsub : ∑ y ∈ B, cost M k y ≤ D := sum_le_sum_of_subset (subset_univ _)
  have hfinal : 3*(P.card*(r+2)) ≤ P.card*(k+r) := by
    have hpb : B.card ≤ P.card := by omega
    nlinarith only [hlb, hub, Nat.mul_le_mul_left P.card hsub, Nat.mul_le_mul_right E hpb,
      congrArg (P.card * ·) he]
  nlinarith


omit h in
private lemma numeric {k r w b : ℕ} (hr : 1 ≤ r) (hw : 2 ≤ w)
    (hb : r+1 ≤ b) (hb' : b*(w+1) ≤ k+r)
    (hd : (r+1)*k + (r+1)*(w+1) ≤ b*(2*r+2*w)) : False := by
  have hk : 2*r ≤ k := by nlinarith
  have hh : (r+1)*(k+w+1)*(w+1) ≤ (k+r)*(2*r+2*w) := by
    nlinarith only [Nat.mul_le_mul_right (w+1) hd, Nat.mul_le_mul_right (2*r+2*w) hb']
  have he : (r+1)*(k+w+1)*(w+1) + 2*r*(r+w) =
      (k+r)*(2*r+2*w) + (w-1)*(r-1)*k + (r+1)*(w+1)^2 := by
    zify [show 1 ≤ w by omega, hr]
    ring
  have hg : 2*r*(r-1) ≤ (w-1)*(r-1)*k := by
    have : 2*r ≤ (w-1)*k := by nlinarith [show 1 ≤ w-1 by omega]
    nlinarith only [Nat.mul_le_mul_right (r-1) this]
  have ht : (r+1)*(2*w+2) ≤ (r+1)*(w+1)^2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith only [he, hh, hg, ht, congrArg (2*r * ·) (Nat.sub_add_cancel hr)]

lemma impossible : False := by
  have hk := h.pos
  classical
  let B := bad M k
  have hres := h.reserve
  obtain ⟨x₀,hx₀⟩ := card_pos.mp (by omega : 0 < (big M k).card)
  have hB : r+1 ≤ B.card := (h.many hx₀).trans (card_le_card (exc_sub hx₀))
  obtain ⟨y,hy,hmax⟩ := exists_max_image B (fun v => (M v).card) (card_pos.mp (by omega))
  obtain ⟨x,hx,hxy⟩ := in_bad.mp hy
  have hxy' := in_exc.mpr hxy
  have hlt := h.bad_lt hy
  let w := k - (M y).card
  have hw : (M y).card + w = k := by unfold w; omega
  have hwpos : 1 ≤ w := by omega
  have hypos : 0 < (M y).card := by
    by_contra! hzero
    have he := sum_le_sum (s := exc M x) (f := fun v => 2*(M v).card) (g := fun _ => 0)
      fun v hv => by have := hmax v (exc_sub hx hv); omega
    simp only [sum_const_zero] at he
    have hd := h.demand hx
    have : 0 < (r+1)*k := Nat.mul_pos (by omega) hk
    omega
  obtain ⟨c,hc⟩ := card_pos.mp hypos
  obtain ⟨z,hz,hcz⟩ := h.big_hits c
  have hyz : y ∉ exc M z := fun h' => disjoint_left.mp (in_exc.mp h') hcz hc
  have hpair := fun v (hv : v ∈ exc M z) => h.two_pivots hx hxy' hw hz hyz hmax hv
  let Z := exc M z
  have hcost : ∀ v ∈ B, w+1 ≤ cost M k v := by
    intro v hv
    have := hmax v hv
    unfold cost
    omega
  have hcY : w+1 ≤ ∑ v ∈ univ \ Z, cost M k v :=
    (hcost y hy).trans (single_le_sum (f := cost M k) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hyz⟩))
  have hbud : w+1 + (∑ v ∈ Z, cost M k v) ≤ k+r :=
    (add_le_add_left hcY _).trans (by rw [sum_sdiff (subset_univ _)]; exact h.budget)
  have hd : (r+1)*k + Z.card*k + (w+1) ≤ ∑ v ∈ Z, 2*(M v).card :=
    (Nat.add_le_add_left hcY _).trans (h.demand hz)
  by_cases hr : r = 0
  · have hZ : Z.card ≤ 2 := by
      by_contra! h3
      have hh : ∀ v ∈ Z, k+4 ≤ 3*cost M k v + (w+1) := by
        intro v hv
        have := (hpair v hv).1
        have hv' := hmax v (exc_sub hz hv)
        unfold cost
        omega
      have ht := sum_le_sum hh
      rw [sum_const, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, smul_eq_mul] at ht
      nlinarith [Nat.mul_le_mul_right (k+4-(w+1)) (show 3 ≤ Z.card by omega),
        congrArg (Z.card * ·) (Nat.sub_add_cancel (show w+1 ≤ k+4 by omega))]
    have hu : ∀ v ∈ Z, 2*(2*(M v).card) ≤ 3*k := by
      intro v hv
      have := (hpair v hv).1
      have hv' := hmax v (exc_sub hz hv)
      omega
    have ht := sum_le_sum hu
    rw [← mul_sum, sum_const, smul_eq_mul] at ht
    nlinarith
  have hs := h.small_r (by omega)
  by_cases hw1 : w = 1
  · have hu : ∀ v ∈ Z, 2*(M v).card ≤ k+2*(r+1) := by
      intro v hv
      have := (hpair v hv).1
      omega
    have ht := sum_le_sum hu
    rw [sum_const, smul_eq_mul] at ht
    have hZ : k ≤ 2*Z.card := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
      nlinarith
    have hg : ∀ v ∈ Z, 3 ≤ cost M k v := by
      intro v hv
      have := hu v hv
      unfold cost
      omega
    have hh := sum_le_sum hg
    rw [sum_const, smul_eq_mul] at hh
    omega
  -- For positive r and w ≥ 2, charge every exception of x an additional w+1.
  have ht : ∀ v ∈ B, (if v ∈ Z then 2*(M v).card else 0) +
      (if v ∈ exc M x then w+1 else 0) ≤
      (if v ∈ Z then k else 0) + (2*r+2*w) := by
    intro v _
    by_cases hv : v ∈ Z
    · obtain ⟨h1,h2⟩ := hpair v hv
      simp only [hv, ↓reduceIte]
      split
      · rename_i hxv
        have := h2 hxv
        omega
      · omega
    · simp only [hv, ↓reduceIte]
      split <;> omega
  have ht' := sum_le_sum ht
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (show Z ⊆ B from exc_sub hz), inter_eq_right.mpr (show exc M x ⊆ B from exc_sub hx),
    sum_const, smul_eq_mul] at ht'
  have hb' : B.card*(w+1) ≤ k+r := by
    have hl := (sum_le_sum hcost).trans ((sum_le_sum_of_subset (subset_univ _)).trans h.budget)
    simpa using hl
  exact numeric (by omega) (by omega) hB hb' (by
    have := Nat.mul_le_mul_right (w+1) (h.many hx)
    nlinarith only [this, hd, ht', hwpos])

end Large
end TightCut


/-- In the component incidence system, a row meeting two disjoint rows
must cover enough of their union to prevent a long induced tree. -/
theorem tightCut_bridge {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {S : Finset α} {k : ℕ}
    (ht : largestInducedTreeSize G ≤ k+2)
    {x y v : α} (hx : x ∈ S) (hy : y ∈ S) (hv : v ∈ S)
    (hmax : (compNbhd G S x).card = k+1)
    (hxy : Disjoint (compNbhd G S x) (compNbhd G S y))
    (hn : ¬ G.Adj x y)
    (hxv : ¬ Disjoint (compNbhd G S x) (compNbhd G S v))
    (hyv : ¬ Disjoint (compNbhd G S y) (compNbhd G S v)) :
    (compNbhd G S y).card + 2 ≤ (compNbhd G S v).card := by
  classical
  let M := compNbhd G S
  have hxne : x ≠ y := by
    intro he; subst y
    have := disjoint_self.mp hxy
    exact hxv (by rw [this]; exact disjoint_bot_left)
  have hxvne : x ≠ v := by intro he; subst v; exact hyv hxy.symm
  have hyvne : y ≠ v := by intro he; subst v; exact hxv hxy
  let L := M x \ M v
  let R := M y \ M v
  have ht' := chain_with_end_leaves_le_tree G S [x,v,y] (by simp)
    (by simp [hx,hy,hv]) (by simp [hxne,hxvne,hyvne.symm])
    (by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · obtain ⟨c,h1,h2⟩ := not_disjoint_iff.mp hxv
        exact .inr ⟨c,mem_compNbhd.mp h1,mem_compNbhd.mp h2⟩
      · obtain ⟨c,h1,h2⟩ := not_disjoint_iff.mp hyv
        exact .inr ⟨c,mem_compNbhd.mp h2,mem_compNbhd.mp h1⟩)
    (by
      intro i j hi hj hij
      simp only [List.length_cons, List.length_nil] at hj
      have hi0 : i = 0 := by omega
      have hj2 : j = 2 := by omega
      subst i j
      exact ⟨hn, fun _ h => disjoint_left.mp hxy (mem_compNbhd.mpr h.1) (mem_compNbhd.mpr h.2)⟩)
    L R (hxy.mono sdiff_subset sdiff_subset)
    (fun _ hc => mem_compNbhd.mp (mem_sdiff.mp hc).1)
    (by
      intro c hc i hi hi' h
      simp only [List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact (mem_sdiff.mp hc).2 (mem_compNbhd.mpr h)
      · exact disjoint_left.mp hxy (mem_sdiff.mp hc).1 (mem_compNbhd.mpr h))
    (fun _ hc => mem_compNbhd.mp (mem_sdiff.mp hc).1)
    (by
      intro c hc i hi hi' h
      simp only [List.length_cons, List.length_nil] at hi'
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact disjoint_left.mp hxy (mem_compNbhd.mpr h) (mem_sdiff.mp hc).1
      · exact (mem_sdiff.mp hc).2 (mem_compNbhd.mpr h))
  have hl : 3 + L.card + R.card ≤ k+2 := ht'.1.trans ht
  have hU : (M x ∩ M v).card + (M y ∩ M v).card ≤ (M v).card := by
    rw [← card_union_of_disjoint (hxy.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right]
    exact card_le_card inter_subset_right
  have h1 : L.card + (M x ∩ M v).card = (M x).card := card_sdiff_add_card_inter _ _
  have h2 : R.card + (M y ∩ M v).card = (M y).card := card_sdiff_add_card_inter _ _
  change (M x).card = k+1 at hmax
  change (M y).card + 2 ≤ (M v).card
  omega

end WOW199
