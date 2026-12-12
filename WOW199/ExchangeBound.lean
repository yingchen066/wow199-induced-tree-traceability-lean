/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.PackingExchange

/-!
# Counting after moving triples

Use all anchors for one incidence count, then only unused anchors for a
second count. The latter limits the number of weak centers. These bounds
force the required packing when 2r ≤ k+1 and the independence number
is at least k+4.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset AnchoredPaths
namespace IndependentClosure

private lemma centers_le {i k r c h b w : ℕ}
    (hs : h+b+w = k+r) (hi : i+c = k+r)
    (hk : 2*r ≤ k+1) (hw : c+2 ≤ w)
    (hinc : i*k ≤ h*(k+1)+b*r+w*r) :
    b ≤ c := by
  by_contra! h
  have hl : 2*c+3 ≤ b+w := by omega
  have h₁ : (2*c+3)*(k+1)+(b+w)*r ≤ (b+w)*(k+1)+(2*c+3)*r := by
    nlinarith only [hl,show r ≤ k+1 by omega]
  have h₂ := congrArg (fun z => z*k) (hi.trans hs.symm)
  have h₃ := Nat.mul_le_mul_left (c+2) hk
  linarith only [hinc,h₁,h₂,h₃,hs]

/-- With f unused anchors, every weak center and every unused center
has at most one neighbor among them. -/
private lemma weak_bound {i k r c h b w a p u f : ℕ}
    (hs : h+b+w = k+r) (hi : i+c = k+r)
    (hk : 2*r ≤ k+1) (hw : c+2 ≤ w) (ha : i = k+a) (ha4 : 4 ≤ a)
    (hb : b ≤ c) (hp : b = p+u) (hf : f+2*b = i)
    (hinc : f*k ≤ (h+p)*f+u+w) (t : ℕ) (ht : u+1 = a+t) :
    u+8*t ≤ p := by
  have hf' : 11 ≤ f := by omega
  have h1 : f*(t+1) ≤ r+1+t := by
    have hh : (c+2)*f+w ≤ w*f+c+2 := by
      nlinarith only [hw,show 1 ≤ f by omega]
    have he := congrArg (fun z => z*f) (show h+p+t+1+w = k+c+2 by omega)
    linarith only [hh,he,hinc,show u+c+2 = r+1+t by omega]
  rw [Nat.mul_add,mul_one] at h1
  have := Nat.mul_le_mul_right t hf'
  omega

private lemma after_exchange {i k r c h b w a p u f d : ℕ}
    (hs : h+b+w = k+r) (hi : i+c = k+r)
    (hk : 2*r ≤ k+1) (hw : c+2 ≤ w) (ha : i = k+a) (ha4 : 4 ≤ a)
    (hp : b = p+u) (hf : f+2*b = i) (hd : d ≤ r) (hd' : d ≤ 2*u+1)
    (hall : i*k ≤ h*(k+1)+b*r+w*r)
    (hfree : f*k ≤ (h+p)*f+u+w)
    (href : i*k ≤ h*(k+1)+p*r+u*(2*b+1)+w*d) :
    False := by
  have hb := centers_le hs hi hk hw hall
  have h1 : (c+2)*(k+1) + w*d ≤ w*(k+1) + (c+2)*d := by
    nlinarith only [hw,show d ≤ k+1 by omega]
  have h2 : r*p+r+2*a*u ≤ (2*b+5)*u+1 := by
    have he := congrArg (fun z => z*k) (hi.trans hs.symm)
    have hpu := congrArg (fun z => z*k) hp
    have h3 := Nat.mul_le_mul_left (c+2) hd'
    have h4 := Nat.mul_le_mul_left (p+u+1) hk
    have h5 := congrArg (fun z => z*u) (show r = a+c by omega)
    linarith only [he,hpu,h3,h4,h5,h1,href,hp,hs]
  have hpu := congrArg (fun z => z*u) hp
  by_cases h : u+2 ≤ a
  · linarith only [hpu,h2,Nat.mul_le_mul_left p (show 2*u ≤ r by omega),
      Nat.mul_le_mul_left u h,show u+2 ≤ r by omega]
  let t := u+1-a
  have ht : u+1 = a+t := by unfold t; omega
  have he := weak_bound hs hi hk hw ha ha4 hb hp hf hfree t ht
  have h3 : u*(2*t+3) ≤ p*(r-2*u) := Nat.mul_le_mul (by omega) (by omega)
  have h4 := congrArg (fun z => z*p) (show r-2*u+2*u = r by omega)
  linarith only [hpu,h2,h3,h4,congrArg (fun z => z*u) ht,show 2 ≤ r by omega]

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
  {I S L R T : Finset α} {k r c : ℕ}

open scoped Classical in
private lemma four_groups {U : Finset α} (hl : L ⊆ S) (hr : R ⊆ L) (hu : U ⊆ R)
    (f : α → ℕ) {a b d e : ℕ} (h₁ : ∀ x ∈ S, f x ≤ a) (h₂ : ∀ x ∈ R, f x ≤ b)
    (h₃ : ∀ x ∈ U, f x ≤ d) (h₄ : ∀ x ∈ L \ R, f x ≤ e) :
    ∑ x ∈ S, f x ≤ (S \ L).card*a + (R \ U).card*b + U.card*d + (L \ R).card*e := by
  have hH : ∑ x ∈ S \ L, f x ≤ (S \ L).card*a := by
    simpa using sum_le_sum (s := S \ L) (fun x hx => h₁ _ (mem_sdiff.mp hx).1)
  have hP : ∑ x ∈ R \ U, f x ≤ (R \ U).card*b := by
    simpa using sum_le_sum (s := R \ U) (fun x hx => h₂ _ (mem_sdiff.mp hx).1)
  have hU : ∑ x ∈ U, f x ≤ U.card*d := by simpa using sum_le_sum h₃
  have hW : ∑ x ∈ L \ R, f x ≤ (L \ R).card*e := by simpa using sum_le_sum h₄
  rw [← sum_sdiff hl,← sum_sdiff hr,← sum_sdiff hu]
  omega

open scoped Classical in
private lemma grow (hs : S.card = k+r) (hc : S.card = I.card+c)
    (hl : L ⊆ S) (hr : ∀ x ∈ L, (I.filter (G.Adj x)).card ≤ r)
    (hu : ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k+1)
    (hinc : ∀ F ⊆ I, F.card*k ≤ ∑ x ∈ S, (F.filter (G.Adj x)).card)
    (hk : 2*r ≤ k+1) (hi : k+4 ≤ I.card)
    (p : Packed G R T) (hR : R ⊆ L) (hT : T ⊆ I)
    (hw : c+2 ≤ (L \ R).card) :
    ∃ R' T', Packed G R' T' ∧ R' ⊆ L ∧ T' ⊆ I ∧ R'.card = R.card+1 := by
  classical
  by_contra! h
  let F := I \ T
  let U := weak G F R
  have hU : U ⊆ R := filter_subset _ _
  have hsize : F.card + 2*R.card = I.card := by
    rw [← p.size]; exact card_sdiff_add_card_eq_card hT
  have hsub (x) (hx : x ∈ U) : (F.filter (G.Adj x)).card ≤ 1 := (mem_filter.mp hx).2
  have ht (x) (hx : x ∈ U) : (I.filter (G.Adj x)).card ≤ 2*R.card+1 := by
    have hss : I.filter (G.Adj x) ⊆ T ∪ F.filter (G.Adj x) := by
      intro v hv
      obtain ⟨hvi,he⟩ := mem_filter.mp hv
      by_cases hvt : v ∈ T
      · exact mem_union_left _ hvt
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvi,hvt⟩,he⟩)
    exact (card_le_card hss).trans ((card_union_le _ _).trans (Nat.add_le_add p.size.le (hsub x hx)))
  let d := min r (2*U.card+1)
  have hno := no_extension p hR hT h
  have hsum : (S \ L).card + R.card + (L \ R).card = k+r := by
    have := card_sdiff_add_card_eq_card hl
    have := card_sdiff_add_card_eq_card hR
    omega
  have hpu : R.card = (R \ U).card + U.card := (card_sdiff_add_card_eq_card hU).symm
  refine after_exchange hsum (hc.symm.trans hs) hk hw (a := I.card-k) (by omega) (by omega)
    hpu hsize (d := d) (min_le_left _ _) (min_le_right _ _) ?_ ?_ ?_
  · have hh := (hinc I (Subset.refl I)).trans
      (four_groups hl hR hU _ hu (fun x hx => hr _ (hR hx)) (fun x hx => hr _ (hR (hU hx)))
        (fun x hx => hr _ (mem_sdiff.mp hx).1))
    rw [hpu,add_mul]
    omega
  · have hle (x) : (F.filter (G.Adj x)).card ≤ F.card := card_filter_le _ _
    have hh := (hinc F sdiff_subset).trans
      (four_groups hl hR hU _ (fun x _ => hle x) (fun x _ => hle x) hsub
        (fun x hx => (hno x hx).1))
    rw [add_mul] -- the strong centers and the complete rows
    simpa [mul_comm,mul_left_comm,mul_assoc,add_assoc] using hh
  · exact (hinc I (Subset.refl I)).trans
      (four_groups hl hR hU _ hu (fun x hx => hr _ (hR hx)) ht
        (fun x hx => le_min (hr _ (mem_sdiff.mp hx).1) (hno x hx).2))

open scoped Classical in
/-- Repacking earlier triples is allowed at each inductive step. -/
theorem pack_exchange (hs : S.card = k+r) (hc : S.card = I.card+c)
    (hl : L ⊆ S) (hr : ∀ x ∈ L, (I.filter (G.Adj x)).card ≤ r)
    (hu : ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k+1)
    (hinc : ∀ F ⊆ I, F.card*k ≤ ∑ x ∈ S, (F.filter (G.Adj x)).card)
    (hk : 2*r ≤ k+1) (hi : k+4 ≤ I.card) (q : ℕ) (hq : c+q+1 ≤ L.card) :
    ∃ R T, Packed G R T ∧ R ⊆ L ∧ T ⊆ I ∧ R.card = q := by
  classical
  induction q with
  | zero => exact ⟨∅,∅,.empty,empty_subset _,empty_subset _,rfl⟩
  | succ q ih =>
    obtain ⟨R,T,p,hR,hT,hcR⟩ := ih (by omega)
    rw [← hcR]
    exact grow hs hc hl hr hu hinc hk hi p hR hT (by
      rw [card_sdiff_of_subset hR]; omega)

end IndependentClosure
end WOW199
