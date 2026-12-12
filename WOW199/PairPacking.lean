/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.AnchoredPaths
public import WOW199.IndependentClosure

/-!
# Saving path components with disjoint triples

A packing with b centers uses 2b distinct anchors. Each triple joins two
rooted paths. Universal connections to a separate set H then suffice to
link the remaining paths whenever their number is |H|+1.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
namespace AnchoredPaths

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
  {R T I W H : Finset α} {t : α → List α}

/-- Vertex-disjoint two-edge paths with center set R and end set T.
The end set will be contained in an independent set disjoint from R. -/
inductive Packed (G : SimpleGraph α) : Finset α → Finset α → Prop
  | empty : Packed G ∅ ∅
  | add {R T : Finset α} {x a b : α} (p : Packed G R T)
      (hx : x ∉ R) (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
      (hxa : G.Adj x a) (hxb : G.Adj x b) :
      Packed G (insert x R) (insert a (insert b T))

lemma Packed.size (h : Packed G R T) : T.card = 2*R.card := by
  induction h with
  | empty => simp
  | add _ hx ha hb hab _ _ ih =>
    rw [card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem hb,
      card_insert_of_notMem hx,ih]
    omega

private def Family (G : SimpleGraph α) (P : List (List α)) : Prop :=
  (∀ L ∈ P, L ≠ [] ∧ L.IsChain G.Adj) ∧ P.flatten.Nodup

private lemma singles (h : From G I W t) (J : Finset α) (hj : J ⊆ I) :
    ∃ P : List (List α), P.length = J.card ∧ Family G P ∧
      ∀ v, v ∈ P.flatten ↔ ∃ a ∈ J, v ∈ a :: t a := by
  induction J using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [Family],by simp⟩
  | @insert a J ha ih =>
    obtain ⟨hai,hji⟩ := insert_subset_iff.mp hj
    obtain ⟨P,hp,⟨hc,hn⟩,hm⟩ := ih hji
    refine ⟨(a :: t a) :: P,by simp [ha,hp],⟨?_,?_⟩,?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL
      · exact ⟨List.cons_ne_nil _ _,h.chain a hai⟩
      · exact hc _ hL
    · rw [List.flatten_cons]
      refine List.nodup_append.mpr ⟨h.simple a hai,hn,?_⟩
      rintro x hx y hy rfl
      obtain ⟨b,hb,hxb⟩ := (hm _).mp hy
      exact ha ((h.unique a hai b (hji hb) x hx hxb) ▸ hb)
    · simp [hm,or_assoc]

private lemma paired (h : From G I W t) (p : Packed G R T) (hd : Disjoint R W)
    (J : Finset α) (ht : T ⊆ J) (hj : J ⊆ I) :
    ∃ P : List (List α), P.length + R.card = J.card ∧ Family G P ∧
      ∀ v, v ∈ P.flatten ↔ v ∈ R ∨ ∃ a ∈ J, v ∈ a :: t a := by
  induction p generalizing J with
  | empty =>
    obtain ⟨P,hp,hc,hm⟩ := singles h J hj
    exact ⟨P,by simpa, hc,by simp [hm]⟩
  | @add R T x a b p hx ha hb hab hxa hxb ih =>
    obtain ⟨haJ,h₁⟩ := insert_subset_iff.mp ht
    obtain ⟨hbJ,htJ⟩ := insert_subset_iff.mp h₁
    obtain ⟨hxW,hdR⟩ := disjoint_insert_left.mp hd
    let K := (J.erase a).erase b
    have hK : K ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
    have htK : T ⊆ K := fun v hv => mem_erase.mpr ⟨fun e => hb (e ▸ hv),
      mem_erase.mpr ⟨fun e => ha (e ▸ hv),htJ hv⟩⟩
    obtain ⟨P,hp,⟨hc,hn⟩,hm⟩ := ih hdR K htK (hK.trans hj)
    let Q := (a :: t a).reverse ++ x :: b :: t b
    have hQ (v) : v ∈ Q ↔ v ∈ a :: t a ∨ v = x ∨ v ∈ b :: t b :=
      by simp only [Q,List.mem_append,List.mem_reverse,List.mem_cons]
    have hai := hj haJ
    have hbi := hj hbJ
    refine ⟨Q :: P,?_,⟨?_,?_⟩,?_⟩
    · have hk : K.card = J.card - 1 - 1 := by
        rw [show K = _ from rfl,card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hbJ⟩),
          card_erase_of_mem haJ]
      have := card_pos.mpr (show (J.erase a).Nonempty from ⟨b,mem_erase.mpr ⟨hab.symm,hbJ⟩⟩)
      rw [card_erase_of_mem haJ] at this
      rw [List.length_cons,card_insert_of_notMem hx]
      omega
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL
      · refine ⟨by simp [Q],MinimumCut.append_chain
          (List.isChain_reverse.mpr ((h.chain _ hai).imp fun _ _ h => h.symm))
          (List.isChain_cons_cons.mpr ⟨hxb,h.chain _ hbi⟩) ?_⟩
        intro _ _
        rw [List.getLast_reverse]
        exact hxa.symm
      · exact hc _ hL
    · rw [List.flatten_cons]
      refine List.nodup_append.mpr ⟨?_,hn,?_⟩
      · refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (h.simple a hai),
          List.nodup_cons.mpr ⟨fun e => hxW (h.mem hbi e),h.simple _ hbi⟩,?_⟩
        rintro u hu v hv rfl
        have hu' := List.mem_reverse.mp hu
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hxW (h.mem hai hu')
        · exact hab (h.unique _ hai _ hbi _ hu' hv)
      · rintro v hv w hw rfl
        rcases (hm _).mp hw with hr | ⟨c,hcK,hvc⟩
        · rcases (hQ _).mp hv with hv | rfl | hv
          · exact disjoint_left.mp hdR hr (h.mem hai hv)
          · exact hx hr
          · exact disjoint_left.mp hdR hr (h.mem hbi hv)
        · have hci := hj (hK hcK)
          obtain ⟨hcb,hc'⟩ := mem_erase.mp hcK
          rcases (hQ _).mp hv with hv | rfl | hv
          · exact (mem_erase.mp hc').1 (h.unique _ hci _ hai _ hvc hv)
          · exact hxW (h.mem hci hvc)
          · exact hcb (h.unique _ hci _ hbi _ hvc hv)
    · intro v
      have hJ : J = insert a (insert b K) := by
        ext u; simp only [K,mem_erase,mem_insert]; grind
      rw [List.flatten_cons,List.mem_append,hQ,hm,hJ]
      rw [exists_mem_insert,exists_mem_insert,mem_insert]
      tauto

private lemma stitch (G : SimpleGraph α) (H : Finset α) (P : List (List α))
    (hc : Family G P) (hlen : P.length = H.card+1)
    (hj : ∀ x ∈ H, ∀ v ∈ P.flatten, G.Adj x v) :
    ∃ Q : List α, ∃ hq : Q ≠ [], Q.head hq ∈ P.flatten ∧ Q.Nodup ∧
      Q.IsChain G.Adj ∧ (∀ v, v ∈ Q ↔ v ∈ H ∨ v ∈ P.flatten) := by
  induction H using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨L,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    obtain ⟨hl,hch⟩ := hc.1 L (by simp)
    exact ⟨L,hl,by simp,by simpa using hc.2,hch,by simp⟩
  | @insert x H hx ih =>
    rw [card_insert_of_notMem hx] at hlen
    cases P with
    | nil => simp at hlen
    | cons L P =>
      obtain ⟨hl,hch⟩ := hc.1 _ (List.mem_cons_self ..)
      obtain ⟨hln,hpn,hdis⟩ := List.nodup_append.mp hc.2
      have hp : Family G P :=
        ⟨fun _ h => hc.1 _ (List.mem_cons_of_mem _ h),hpn⟩
      have hx' := hj x (mem_insert_self ..)
      obtain ⟨Q,hq,hhead,hn,hcQ,hm⟩ := ih P hp (Nat.succ.inj hlen)
        (fun y hy _ hv => hj y (mem_insert_of_mem hy) _ (List.mem_append_right L hv))
      refine ⟨L ++ x :: Q,by simp,?_,?_,?_,?_⟩
      · rw [List.head_append_of_ne_nil hl]
        exact List.mem_append_left _ (List.head_mem hl)
      · apply List.nodup_append.mpr
        have hnx : x ∉ Q := fun h => (hx' _ (List.mem_append_right L
          (((hm x).mp h).resolve_left hx))).ne rfl
        refine ⟨hln,List.nodup_cons.mpr ⟨hnx,hn⟩,?_⟩
        rintro v hv w hw rfl
        have hv' : v ∈ (L :: P).flatten := List.mem_append_left _ hv
        rcases List.mem_cons.mp hw with rfl | h
        · exact (hx' _ hv').ne rfl
        rcases (hm _).mp h with h | h
        · exact (hj _ (mem_insert_of_mem h) _ hv').ne rfl
        · exact hdis _ hv _ h rfl
      · apply MinimumCut.append_chain hch (List.isChain_cons.mpr ⟨?_,hcQ⟩)
        · intro _ _
          exact (hx' _ (List.mem_append_left P.flatten (List.getLast_mem hl))).symm
        · intro v hv
          rw [List.head?_eq_some_head hq] at hv
          exact hx' _ (List.mem_append_right L (Option.some.inj hv ▸ hhead))
      · intro v
        simp only [List.mem_append,List.mem_cons,hm,mem_insert,List.flatten_cons]
        tauto

variable [Fintype α] [Nonempty α]

/-- The edges inside H are arbitrary. Each center in R saves one separator. -/
theorem traceable_of_packed_join (hi : G.IsIndepSet (I : Set α))
    (hmax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (p : Packed G R T) (ht : T ⊆ I) (hr : R ⊆ W)
    (hw : Disjoint W I) (hpart : H ∪ (I ∪ W) = univ)
    (hj : ∀ x ∈ H, ∀ y ∈ I ∪ W, G.Adj x y)
    (hs : H.card + 1 + R.card = I.card) :
    HasHamiltonianPath G := by
  obtain ⟨t,h⟩ := anchored_cover hi hmax (hw.mono_left (sdiff_subset (t := R)))
  have hd : Disjoint R (I ∪ (W \ R)) :=
    disjoint_union_right.mpr ⟨hw.mono_left hr,disjoint_sdiff⟩
  obtain ⟨P,hp,hc,hm⟩ := paired h p hd I ht (Subset.refl _)
  have he (v) : v ∈ P.flatten ↔ v ∈ I ∪ W := by
    rw [hm,← h.cover,mem_union,mem_union,mem_sdiff]
    have : v ∈ R → v ∈ W := fun hv => hr hv
    tauto
  obtain ⟨Q,_,_,hn,hc',hQ⟩ := stitch G H P hc (by omega)
    (fun x hx v hv => hj x hx v ((he _).mp hv))
  exact hasHamiltonianPath_of_chain Q hn hc' fun v => by
    rw [hQ,he,← mem_union,hpart]
    exact mem_univ _

end AnchoredPaths
end WOW199
