/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LongestOutside

/-!
# Distances between contacts of an exterior component
-/

@[expose] public section
namespace WOW199.ExteriorPath
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {P L M N Q : List α} {R : Finset α} {d : ℕ}

def Contact (G : SimpleGraph α) (P : List α) (R : Finset α) (i : ℕ) : Prop :=
  ∃ hi : i < P.length, ∃ u ∈ R, G.Adj u P[i]

private lemma last_take (i : ℕ) (hi : i < P.length) (h : P.take (i+1) ≠ []) :
    (P.take (i+1)).getLast h = P[i] := by
  rw [List.getLast_take,Nat.add_sub_cancel,List.getElem?_eq_getElem hi]
  rfl

lemma compare (s : ExteriorPath G P R d) (he : L ++ (M ++ N) = P)
    (hm : ∀ u ∈ R, ∀ v ∈ M, ¬G.Adj u v)
    (hq : Q ≠ []) (hn : Q.Nodup) (hc : Q.IsChain G.Adj) (hs : ∀ u ∈ Q, u ∈ R)
    (left : ∀ h, G.Adj (Q.head hq) (L.getLast h))
    (right : ∀ h, G.Adj (Q.getLast hq) (N.head h)) :
    min R.card (Q.length+(d-2)) ≤ M.length := by
  have hp := s.chain
  rw [← he] at hp
  have h : (L ++ (Q ++ N)).IsChain G.Adj := by
    apply MinimumCut.append_chain hp.left_of_append
    · exact MinimumCut.append_chain hc hp.right_of_append.right_of_append (fun _ h => right h)
    intro h _
    rw [List.head_append_of_ne_nil hq]
    exact (left h).symm
  obtain ⟨hl,hh⟩ := s.exchange he hm hq hn hs h
  have := s.upper
  omega

variable {i j : ℕ}

theorem gap (s : ExteriorPath G P R d) (hi : i < P.length) (hj : j < P.length)
    (hij : i < j) (hem : ∀ l, i < l → l < j → ¬Contact G P R l)
    {u v : α} (hu : u ∈ R) (hv : v ∈ R) (e : G.Adj u P[i]) (f : G.Adj v P[j]) :
    i + min R.card (if u = v then d-1 else d) < j := by
  let width := j - (i+1)
  let M := (P.drop (i+1)).take width
  have he : P.take (i+1) ++ (M ++ P.drop j) = P := by
    have h := List.drop_take_append_drop P (i+1) width
    rw [show i+1+width=j by unfold width; omega] at h
    rw [show M ++ P.drop j = _ from h,List.take_append_drop]
  have hm : ∀ w ∈ R, ∀ a ∈ M, ¬G.Adj w a := by
    intro w hw a ha ew
    obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp ha
    have hd := hl.trans_le (List.length_take_le width _)
    unfold width at hd
    unfold M at ew
    rw [List.getElem_take,List.getElem_drop] at ew
    exact hem (i+1+l) (by omega) (by omega) ⟨by omega,w,hw,ew⟩
  obtain ⟨Q,hq,hn,hc,hs,eh,et⟩ := ak3_exists_chain_in_connected_set s.connected hu hv
  have ht := s.compare he hm hq hn hc hs (fun h => by rw [eh,last_take i hi]; exact e)
    (fun h => by rw [et,List.head_drop]; exact f)
  have hle := ht.trans (List.length_take_le width _)
  have hp := List.length_pos_of_ne_nil hq
  have hd := s.lower
  unfold width at hle
  split
  · omega
  · have : Q.length ≠ 1 := fun h => by
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp h
      simp at eh et
      exact ‹u ≠ v› (eh.symm.trans et)
    omega

theorem separate (s : ExteriorPath G P R d) (hi : Contact G P R i)
    (hj : Contact G P R j) (hij : i < j) :
    i + min R.card (d-1) < j := by
  have hd := s.lower
  have hd3 := s.upper
  have hno (a b : ℕ) (ha : Contact G P R a) (hb : Contact G P R b)
      (h : a+1 = b) : False := by
    obtain ⟨ha,u,hu,e⟩ := ha
    obtain ⟨hb,v,hv,f⟩ := hb
    have hg := s.gap ha hb (by omega) (by intros; omega) hu hv e f
    have := card_pos.mpr s.nonempty
    split at hg <;> omega
  by_contra! h
  have hem (l) (hl : i < l) (hl' : l < j) (hc : Contact G P R l) : False :=
    hno i l hi hc (by omega)
  obtain ⟨hi,u,hu,e⟩ := hi
  obtain ⟨hj,v,hv,f⟩ := hj
  have := s.gap hi hj hij hem hu hv e f
  split at this <;> omega

theorem unique (s : ExteriorPath G P R d) (hr : d ≤ R.card) (hi : i < P.length)
    (hj : i+d < P.length) {u v : α} (hu : u ∈ R) (hv : v ∈ R)
    (e : G.Adj u P[i]) (f : G.Adj v P[i+d]) : u = v := by
  have hd := s.lower
  have hem (l) (hl : i < l) (hl' : l < i+d) (hc : Contact G P R l) : False := by
    have := s.separate ⟨hi,u,hu,e⟩ hc hl
    omega
  have := s.gap hi hj (by omega) hem hu hv e f
  split at this
  · assumption
  · omega

/-- With at least two exterior vertices, start at the neighbor and
end at another vertex of R. This gives a margin of at least two. -/
theorem margins (s : ExteriorPath G P R d) (hr : 2 ≤ R.card) (h : Contact G P R i) :
    min R.card d ≤ i ∧ i + min R.card d < P.length := by
  have hd2 := s.lower
  obtain ⟨hi,u,hu,e⟩ := h
  obtain ⟨v,hv,hv'⟩ := exists_mem_ne (show 1 < R.card by omega) u
  obtain ⟨Q,hq,hn,hc,hs,eh,et⟩ := ak3_exists_chain_in_connected_set s.connected hu hv
  have hp := List.length_pos_of_ne_nil hq
  have hq' : Q.length ≠ 1 := fun h => by
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp h
    simp at eh et
    exact hv' (et.symm.trans eh)
  constructor
  · by_contra! h
    have hm : ∀ w ∈ R, ∀ a ∈ P.take i, ¬G.Adj w a := by
      intro w hw a ha ew
      obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp ha
      have hd := hl.trans_le (List.length_take_le i _)
      rw [List.getElem_take] at ew
      have := s.separate ⟨by omega,w,hw,ew⟩ ⟨hi,u,hu,e⟩ hd
      omega
    have ht := s.compare (L := []) (N := P.drop i) (Q := Q.reverse)
      (List.take_append_drop _ _) hm (by simpa) (by simpa using hn)
      (List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm))
      (fun v hv => hs v (List.mem_reverse.mp hv)) (by simp)
      (fun he => by rw [List.getLast_reverse,eh,List.head_drop]; exact e)
    rw [List.length_reverse,List.length_take] at ht
    omega
  · by_contra! h
    have hm : ∀ w ∈ R, ∀ a ∈ P.drop (i+1), ¬G.Adj w a := by
      intro w hw a ha ew
      obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.length_drop] at hl
      rw [List.getElem_drop] at ew
      have := s.separate ⟨hi,u,hu,e⟩ (j := i+1+l) ⟨by omega,w,hw,ew⟩ (by omega)
      omega
    have ht := s.compare (L := P.take (i+1)) (N := [])
      (by rw [List.append_nil,List.take_append_drop]) hm hq hn hc hs
      (fun he => by rw [eh,last_take i hi]; exact e) (by simp)
    rw [List.length_drop] at ht
    omega

end WOW199.ExteriorPath
