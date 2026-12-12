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

omit [DecidableEq α] in
private lemma split_one (ds : Disjoint C S) (hw : S ⊆ W)
    {L : List α} (hc : L.IsChain (frame G C S).Adj)
    (hn : ∀ v ∈ L, v ∉ W) (hm : ∃ v ∈ L, v ∈ C) :
    ∃ v ∈ C, L = [v] := by
  obtain ⟨v,hv,hvc⟩ := hm
  have mark {u} (e : (frame G C S).Adj v u) : u ∈ S := by
    rcases e.2 with h|h|h|h
    · exact (h.1 hvc).elim
    · exact h.2
    · exact h.2
    · exact (disjoint_left.mp ds hvc h.1).elim
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hv
  have ha : A = [] := by
    by_contra h
    have he := (List.isChain_append.mp hc).2.2 _ (List.getLast?_eq_some_getLast h)
      v (by simp)
    exact hn _ (List.mem_append_left _ (List.getLast_mem h)) (hw (mark he.symm))
  subst A
  cases B with
  | nil => exact ⟨_,hvc,rfl⟩
  | cons b B =>
    have e : (frame G C S).Adj v b := (List.isChain_cons_cons.mp hc).1
    exact (hn b (by simp) (hw (mark e))).elim

private lemma split_path (ds : Disjoint C S) (hw : S ⊆ W) (hd : Disjoint C W)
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
    · obtain ⟨v,hv,rfl⟩ := split_one ds hw hc h h'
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
  obtain ⟨P,hP,he,hl⟩ := split_path s.apart hw hd L hc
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

omit [Fintype α] in
/-- Cutting a path at a set of designated vertices preserves the
order of the surviving vertices within the concatenated pieces. -/
theorem pieces {L : List α} (hc : L.IsChain G.Adj) (W : Finset α) :
    ∃ P : List (List ↥((W : Set α)ᶜ)),
      (∀ R ∈ P, R ≠ [] ∧ R.IsChain (G.induce ((W : Set α)ᶜ)).Adj) ∧
      P.flatten.map Subtype.val = L.filter (fun v => decide (v ∉ W)) ∧
      P.length ≤ (L.filter (fun v => decide (v ∈ W))).length+1 := by
  have hf : L.IsChain (frame G ∅ ∅).Adj :=
    hc.imp fun _ _ e => ⟨e.ne,.inl ⟨by simp,by simp,e⟩⟩
  have aux := split_path (by simp) (empty_subset W) (by simp) L hf
  dsimp only at aux
  rw [Finset.empty_union] at aux
  obtain ⟨P,hP,he,hl⟩ := aux
  exact ⟨P,hP,he,by omega⟩

/-- The original list may also arise by concatenating several paths. -/
theorem cover_of_pieces {L : List α} (hn : L.Nodup)
    (hm : ∀ v ∉ W, v ∈ L) {P : List (List ↥((W : Set α)ᶜ))}
    (hp : ∀ R ∈ P, R ≠ [] ∧ R.IsChain (G.induce ((W : Set α)ᶜ)).Adj)
    (he : P.flatten.map Subtype.val = L.filter (fun v => decide (v ∉ W))) :
    pathCoverNumber (G.induce ((W : Set α)ᶜ)) ≤ P.length := by
  apply (pathCoverNumber_spec _).2
  refine ⟨hp,List.Nodup.of_map Subtype.val (by rw [he]; exact hn.filter _),?_⟩
  intro v
  have h : v.val ∈ P.flatten.map Subtype.val := by
    rw [he]
    exact List.mem_filter.mpr ⟨hm _ v.2,decide_eq_true v.2⟩
  obtain ⟨u,hu,e⟩ := List.mem_map.mp h
  exact Subtype.ext e ▸ hu

/-- Deleting a set of vertices from a graph with a spanning path
leaves a cover with at most one more path than vertices deleted. -/
theorem cover_after_deletion (hp : HasHamiltonianPath G) (W : Finset α) :
    pathCoverNumber (G.induce ((W : Set α)ᶜ)) ≤ W.card + 1 := by
  obtain ⟨_,_,p,ht⟩ := hp
  obtain ⟨P,hP,he,hl⟩ := pieces p.isChain_adj_support W
  have hn := ht.isPath.support_nodup
  have h := cover_of_pieces hn (fun _ _ => ht.mem_support _) hP he
  rw [count_part (U := univ) hn (fun v => iff_of_true (ht.mem_support v) (mem_univ v)) W,
    univ_inter] at hl
  exact h.trans hl

end WOW199.Region
