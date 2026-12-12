/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionTrees
public import WOW199.AllKappaStructuralBarriers

/-!
# Charging the markers to the path cover on the far side

Delete a separator containing the boundary from a path in the replacement.
Every marker is then a singleton. All other segments use original edges.
-/

@[expose] public section
namespace WOW199.Region
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C S U W : Finset α}

private lemma split_one (s : Region G C S) (hw : S ⊆ W)
    {L : List α} (hc : L.IsChain (frame G C S).Adj)
    (hn : ∀ v ∈ L, v ∉ W) (hm : ∃ v ∈ L, v ∈ C) :
    ∃ v ∈ C, L = [v] := by
  obtain ⟨v,hv,hvc⟩ := hm
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hv
  have ha : A = [] := by
    by_contra h
    have he := (List.isChain_append.mp hc).2.2 _ (List.getLast?_eq_some_getLast h)
      v (by simp)
    exact hn _ (List.mem_append_left _ (List.getLast_mem h)) (hw ((s.marker hvc).mp he.symm))
  subst A
  cases B with
  | nil => exact ⟨_,hvc,rfl⟩
  | cons b B =>
    have e : (frame G C S).Adj v b := (List.isChain_cons_cons.mp hc).1
    exact (hn b (by simp) (hw ((s.marker hvc).mp e))).elim

private lemma split_path (s : Region G C S) (hw : S ⊆ W) (hd : Disjoint C W)
    (L : List α) (hc : L.IsChain (frame G C S).Adj) :
    let A := ((↑(C ∪ W) : Set α)ᶜ)
    ∃ P : List (List ↥A), (∀ R ∈ P, R ≠ [] ∧ R.IsChain (G.induce A).Adj) ∧
      P.flatten.map Subtype.val = L.filter (fun v => decide (v ∉ C ∪ W)) ∧
      P.length + (L.filter (fun v => decide (v ∈ C))).length ≤
        (L.filter (fun v => decide (v ∈ W))).length+1 := by
  induction L using (measure List.length).wf.induction with
  | h L ih =>
    intro A
    by_cases h : ∃ v ∈ L, v ∈ W
    · obtain ⟨v,hv,hvw⟩ := h
      obtain ⟨B,D,rfl⟩ := List.append_of_mem hv
      obtain ⟨P,hP,he,hc1⟩ := ih B (show B.length < (B ++ v :: D).length by simp) hc.left_of_append
      obtain ⟨Q,hQ,hf,hc2⟩ := ih D (show D.length < (B ++ v :: D).length by simp; omega) hc.right_of_append.of_cons
      have hvc : v ∉ C := fun h => disjoint_left.mp hd h hvw
      refine ⟨P++Q,fun R hR => (List.mem_append.mp hR).elim (hP R) (hQ R),?_,?_⟩
      · rw [List.flatten_append,List.map_append,he,hf]
        simp [hvw]
      · simp [hvc,hvw]
        omega
    push Not at h
    have hn : L.filter (fun v => decide (v ∈ W)) = [] :=
      List.filter_eq_nil_iff.mpr (by intro v hv; simp [h v hv])
    by_cases h' : ∃ v ∈ L, v ∈ C
    · obtain ⟨v,hv,rfl⟩ := s.split_one hw hc h h'
      exact ⟨[],by simp,by simp [hv],by simp [hv,hn]⟩
    push Not at h'
    have all (v : α) (hv : v ∈ L) : v ∈ A := fun hh =>
      (mem_union.mp hh).elim (h' v hv) (h v hv)
    have he : L.filter (fun v => decide (v ∉ C ∪ W)) = L :=
      List.filter_eq_self.mpr (fun v hv => decide_eq_true (all v hv))
    have hn' : L.filter (fun v => decide (v ∈ C)) = [] :=
      List.filter_eq_nil_iff.mpr (by intro v hv; simp [h' v hv])
    by_cases hl : L = []
    · exact ⟨[],by simp,by simp [hl],by simp [hl]⟩
    let R := L.attachWith (· ∈ A) all
    have hv : R.map Subtype.val = L := List.attachWith_map_subtype_val all
    refine ⟨[R],?_,by simpa only [List.flatten_singleton,he] using hv,by simp [hn,hn']⟩
    intro Q hQ
    obtain rfl := List.mem_singleton.mp hQ
    refine ⟨fun h => hl (hv.symm.trans (by rw [h]; rfl)),?_⟩
    have h0 : L.IsChain G.Adj := by
      apply List.isChain_iff_getElem.mpr
      intro i hi
      have hi' : i < L.length := by omega
      have e := List.isChain_iff_getElem.mp hc i hi
      exact ((away (h' _ (List.getElem_mem hi')) (h' _ (List.getElem_mem hi))).mp e).resolve_right
        fun h0 => h _ (List.getElem_mem hi') (hw h0.2.1)
    rw [← hv,List.isChain_map] at h0
    exact h0

private lemma count_part {L : List α} (hn : L.Nodup) (he : ∀ v, v ∈ L ↔ v ∈ U)
    (D : Finset α) :
    (L.filter (fun v => decide (v ∈ D))).length = (U ∩ D).card := by
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext v
  simp [he]

variable [Fintype α]

/-- This estimate also permits removing extra vertices on the far side. -/
theorem path_cover (s : Region G C S) (hu : ∀ v ∉ C, v ∈ U)
    (ht : HasHamiltonianPath (reduced G C S U)) (hw : S ⊆ W) (hd : Disjoint C W) :
    pathCoverNumber (G.induce ((↑(C ∪ W) : Set α)ᶜ)) + (U ∩ C).card ≤ W.card+1 := by
  obtain ⟨_,_,p,hp⟩ := ht
  let L : List α := p.support.map Subtype.val
  have hn : L.Nodup := hp.isPath.support_nodup.map Subtype.val_injective
  have hc : L.IsChain (frame G C S).Adj := (List.isChain_map _).mpr p.isChain_adj_support
  have hm (v) : v ∈ L ↔ v ∈ U := by
    unfold L
    rw [List.mem_map]
    exact ⟨by rintro ⟨a,_,rfl⟩; exact a.2,fun h => ⟨⟨v,h⟩,hp.mem_support _,rfl⟩⟩
  obtain ⟨P,hP,he,hl⟩ := s.split_path hw hd L hc
  rw [count_part hn hm C,count_part hn hm W] at hl
  have hpc : IsPathCover (G.induce ((↑(C ∪ W) : Set α)ᶜ)) P := by
    refine ⟨hP,List.Nodup.of_map Subtype.val (by rw [he]; exact hn.filter _),?_⟩
    intro v
    have hv : v.val ∉ C ∪ W := v.2
    have h : v.val ∈ P.flatten.map Subtype.val := by
      rw [he]
      exact List.mem_filter.mpr ⟨(hm _).mpr (hu _ (fun a => hv (mem_union_left _ a))),
        decide_eq_true hv⟩
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    exact Subtype.ext e ▸ hu
  have hle : pathCoverNumber (G.induce ((↑(C ∪ W) : Set α)ᶜ)) ≤ P.length :=
    Nat.sInf_le ⟨P,hpc,rfl⟩
  have hc' : (U ∩ W).card ≤ W.card := card_le_card inter_subset_right
  omega

end WOW199.Region
