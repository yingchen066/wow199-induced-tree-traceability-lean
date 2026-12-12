/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.FixedEndpoint

/-!
# Pivots after a variable initial segment

Keep the suffix of a path fixed but allow different orderings of its
prefix. All predecessors of usable contacts outside the set of possible
endpoints are independent, even when different contacts need different
orderings. A clique component of the endpoint set supplies such a prefix.
-/

@[expose] public section

namespace WOW199.Rotation
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {B E C : Finset α}
    {x : α} {n r : ℕ}

omit [DecidableEq α] in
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

/-- A subset of possible endpoints that is a clique and has no edge
to any of the other possible endpoints. -/
structure EndpointClique (G : SimpleGraph α) (E C : Finset α) : Prop where
  sub : C ⊆ E
  clique : G.IsClique (C : Set α)
  closed : ∀ u ∈ C, ∀ v ∈ E, G.Adj u v → v ∈ C

omit [DecidableEq α] in
lemma Path.expose (p : Path G B x n) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hs : E ⊂ B) {i : ℕ} (hi : i < n) (ha : G.Adj (p.v 0) (p.v (i+1))) :
    p.v i ∈ E ∧ p.v i ≠ x ∧ ¬G.Adj x (p.v i) := by
  have h := (p.rotate hi ha).endpoint he hs
  change p.v (rev i 0) ∈ E ∧ p.v (rev i 0) ≠ x ∧ ¬G.Adj x (p.v (rev i 0)) at h
  simpa [rev] using h

omit [DecidableEq α] in
theorem EndpointClique.prefix (h : EndpointClique G E C) (p : Path G B x n)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v) (hs : E ⊂ B) (h0 : p.v 0 ∈ C) :
    ∃ r < n, ∀ i ≤ n, p.v i ∈ C ↔ i ≤ r := by
  have hstep (i) (hi : i < n) (hc : p.v (i+1) ∈ C) : p.v i ∈ C := by
    have ha : G.Adj (p.v 0) (p.v (i+1)) :=
      h.clique h0 hc fun e => Nat.succ_ne_zero i (p.inj (by omega) (by omega) e.symm)
    exact h.closed _ hc _ (p.expose he hs hi ha).1 (p.step i hi).symm
  have hx : p.v n ∉ C := by
    rw [p.last]
    intro hx
    have hp := p.endpoint he hs
    exact hp.2.2 (h.clique hx h0 hp.2.1.symm)
  let U := (range (n+1)).filter fun i => p.v i ∈ C
  have hu : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩⟩
  let r := U.max' hu
  obtain ⟨hr,hc⟩ := mem_filter.mp (show r ∈ U from max'_mem _ _)
  have hrn := mem_range.mp hr
  have hlt : r < n := lt_of_le_of_ne (by omega) (fun e => hx ((congrArg p.v e) ▸ hc))
  refine ⟨r,hlt,fun i hi => ⟨fun hmem =>
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hmem⟩),fun hir => ?_⟩⟩
  exact Nat.decreasingInduction (motive := fun j _ => p.v j ∈ C)
    (fun j hj hnext => hstep j (by omega) hnext) hc hir

/-- A later contact can be used after some reordering of the prefix
that leaves every vertex from index r in its original position. -/
def Path.usable (p : Path G B x n) (E : Finset α) (r i : ℕ) : Prop :=
  r ≤ i ∧ i < n ∧ p.v (i+1) ∉ E ∧
    ∃ q : Path G B x n, (∀ j, r ≤ j → q.v j = p.v j) ∧ G.Adj (q.v 0) (p.v (i+1))

omit [DecidableEq α] in
lemma Path.usable.endpoint {p : Path G B x n} {i : ℕ} (h : p.usable E r i)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v) (hs : E ⊂ B) :
    p.v i ∈ E ∧ p.v i ≠ x ∧ ¬G.Adj x (p.v i) := by
  obtain ⟨hi,hin,_,q,hq,ha⟩ := h
  rw [← hq i hi]
  exact q.expose he hs hin (by rw [hq (i+1) (by omega)]; exact ha)

omit [DecidableEq α] in
lemma Path.usable.nonadj {p : Path G B x n} {i j : ℕ}
    (hi : p.usable E r i) (hj : p.usable E r j) (hij : i < j)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v) (hs : E ⊂ B) :
    ¬G.Adj (p.v i) (p.v j) := by
  intro ha
  obtain ⟨hir,_,hout,_⟩ := hi
  obtain ⟨hjr,hjn,_,q,hq,hj⟩ := hj
  let t := q.rotate hjn (by rw [hq (j+1) (by omega)]; exact hj)
  have ht : G.Adj (t.v 0) (t.v (j-i-1+1)) := by
    change G.Adj (q.v (rev j 0)) (q.v (rev j (j-i-1+1)))
    rw [show rev j 0 = j by simp [rev],
      show rev j (j-i-1+1) = i by unfold rev; split <;> omega,hq _ hjr,hq _ hir]
    exact ha.symm
  have hm := (t.expose he hs (by omega) ht).1
  change q.v (rev j (j-i-1)) ∈ E at hm
  rw [show rev j (j-i-1) = i+1 by unfold rev; split <;> omega,hq _ (by omega)] at hm
  exact hout hm


/-- The starts available without changing the suffix after index r. -/
noncomputable def Path.initial (p : Path G B x n) (C : Finset α) (r : ℕ) : Finset α :=
  C.filter fun u => ∃ q : Path G B x n, q.v 0 = u ∧ ∀ j, r < j → q.v j = p.v j

omit [DecidableEq α] in
lemma EndpointClique.initial_cover (h : EndpointClique G E C) (p : Path G B x n)
    (hsub : E ⊆ B) (hr : r < n) (hp : ∀ i ≤ n, p.v i ∈ C ↔ i ≤ r) :
    (∀ u ∈ C, u ∉ p.initial C r → u = p.v r) ∧
      ((∃ u ∈ p.initial C r, G.Adj u (p.v (r+1))) → p.v r ∈ p.initial C r) := by
  have hc (i : ℕ) (hi : i ≤ r) := (hp i (by omega)).mpr hi
  have prep (i : ℕ) (hi : i < r) :
      ∃ q : Path G B x n, q.v 0 = p.v i ∧ ∀ j, r ≤ j → q.v j = p.v j := by
    have ha : G.Adj (p.v 0) (p.v (i+1)) :=
      h.clique (hc _ (by omega)) (hc _ hi)
        fun e => Nat.succ_ne_zero i (p.inj (by omega) (by omega) e.symm)
    refine ⟨p.rotate (by omega : i < n) ha,?_,fun j hj => ?_⟩
    · change p.v (rev i 0) = _
      simp [rev]
    · change p.v (rev i j) = _
      rw [rev,ite_eq_right (by omega)]
  have all : ∀ u ∈ C, ∃ i ≤ r, p.v i = u := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := p.onto u (hsub (h.sub hu))
    exact ⟨i,(hp i hi).mp hu,rfl⟩
  constructor
  · intro u hu hn
    obtain ⟨i,hi,rfl⟩ := all u hu
    rcases hi.eq_or_lt with e|hlt
    · rw [e]
    obtain ⟨q,hq,hq'⟩ := prep i hlt
    exact (hn (mem_filter.mpr ⟨hu,q,hq,fun j hj => hq' j hj.le⟩)).elim
  · rintro ⟨u,hu,ha⟩
    obtain ⟨i,hi,rfl⟩ := all u (mem_filter.mp hu).1
    rcases hi.eq_or_lt with e|hlt
    · rwa [e] at hu
    obtain ⟨q,hq,hq'⟩ := prep i hlt
    have hae : G.Adj (q.v 0) (q.v (r+1)) := by rw [hq,hq' _ (by omega)]; exact ha
    refine mem_filter.mpr ⟨hc r le_rfl, q.rotate hr hae, ?_,fun j hj => ?_⟩
    · change q.v (rev r 0) = _
      simpa [rev] using hq' r le_rfl
    · change q.v (rev r j) = _
      rw [rev,ite_eq_right (by omega),hq' j hj.le]


noncomputable def Path.later (p : Path G B x n) (E : Finset α) (r : ℕ) : Finset ℕ :=
  (range n).filter (p.usable E r)

variable [Fintype α] [Nontrivial α]

/-- Separate all starts reachable in the prefix from the exterior.
The last prefix vertex and the first suffix vertex never both cost a
place in the separator. -/
theorem EndpointClique.later_count (h : EndpointClique G E C) (p : Path G B x n)
    (hs : E ⊆ B) (hout : ∃ v, v ∉ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hr : r < n) (hp : ∀ i ≤ n, p.v i ∈ C ↔ i ≤ r) :
    vertexConnectivity G ≤ (p.later E (r+1)).card + 1 := by
  let A := p.initial C r
  let z := if p.v r ∈ A then p.v (r+1) else p.v r
  let U := p.later E (r+1)
  let T := insert z (U.image (fun i => p.v (i+1)))
  obtain ⟨hd,hl⟩ := h.initial_cover p hs hr hp
  have hA : A ⊆ C := filter_subset _ _
  have hAB := hA.trans (h.sub.trans hs)
  have h0 : A.Nonempty := ⟨p.v 0,mem_filter.mpr
    ⟨(hp 0 (by omega)).mpr (by omega),p,rfl,fun _ _ => rfl⟩⟩
  have ht : T ⊆ B := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · unfold z
      split <;> exact p.mem _ (by omega)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact p.mem _ (mem_range.mp (mem_filter.mp hi).1)
  have hcut : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∪ T := by
    intro u hu v ha
    by_cases hva : v ∈ A
    · exact mem_union_left _ hva
    refine mem_union_right _ (mem_insert.mpr ?_)
    by_cases hvc : v ∈ C
    · have he := hd v hvc hva
      left
      have hn : p.v r ∉ A := he ▸ hva
      rw [he,show z = p.v r from ite_eq_right hn]
    have hv : v ∉ E := fun hv => hvc (h.closed u (hA hu) v hv ha)
    obtain ⟨j,hj,rfl⟩ := p.onto v (hnb u (h.sub (hA hu)) v ha)
    have hgt : r < j := lt_of_not_ge (fun h' => hvc ((hp j hj).mpr h'))
    by_cases he : j = r+1
    · subst j
      exact .inl (ite_eq_left (show p.v r ∈ A from hl ⟨u,hu,ha⟩)).symm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨q,hq,hq'⟩ := (mem_filter.mp hu).2
    exact .inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),
      by omega,by omega,hv,q,hq',by rw [hq]; exact ha⟩,rfl⟩)
  obtain ⟨u,hu⟩ := hout
  have hh := CycleSplice.cut (G := G) (B := A ∪ T) h0 subset_union_left
    ⟨u,fun h => hu (union_subset hAB ht h)⟩ hcut
  have hsub : (A ∪ T) \ A ⊆ T :=
    fun _ hv => (mem_union.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2
  exact hh.trans ((card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le _)))

omit [Fintype α] [Nontrivial α] in
/-- Different orderings of the prefix are allowed for different contacts.
The exposed predecessors, together with the fixed end, are independent. -/
theorem Path.later_independent (p : Path G B x n)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v) (hs : E ⊂ B) (hx : x ∈ E) (r : ℕ) :
    ∃ I : Finset α, I ⊆ E ∧ G.IsIndepSet (I : Set α) ∧
      I.card = (p.later E r).card + 1 ∧ x ∈ I ∧
      ∀ u ∈ I, u = x ∨ ∃ i, r ≤ i ∧ i < n ∧ p.v i = u := by
  let U := p.later E r
  let Y := U.image p.v
  have hu (i) (hi : i ∈ U) := (mem_filter.mp hi).2
  have hh (u) (h : u ∈ Y) : u ∈ E ∧ u ≠ x ∧ ¬G.Adj x u := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hu _ hi).endpoint he hs
  have hx' : x ∉ Y := fun h => (hh _ h).2.1 rfl
  refine ⟨insert x Y,insert_subset hx (fun u h => (hh u h).1),?_,?_,
    mem_insert_self _ _,?_⟩
  · intro u ha v hb hne
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · exact (hne rfl).elim
    · exact (hh _ hb).2.2
    · exact fun hadj => (hh _ ha).2.2 hadj.symm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact (hu i hi).nonadj (hu j hj) hij he hs
    · exact (hne rfl).elim
    · exact fun h => (hu j hj).nonadj (hu i hi) hji he hs h.symm
  · have hy : Y.card = U.card := card_image_of_injOn
      (fun _ hi _ hj e => p.inj (hu _ hi).2.1.le (hu _ hj).2.1.le e)
    rw [card_insert_of_notMem hx',hy]
  · intro u ha
    rcases mem_insert.mp ha with rfl|ha
    · exact .inl rfl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact .inr ⟨i,(hu i hi).1,(hu i hi).2.1,rfl⟩


/-- A single clique component in the endpoint graph forces at least
κ + 1 independent endpoints. This assertion needs only connectivity
through the vertex cut bound. -/
theorem EndpointClique.independent (h : EndpointClique G E C) (hc : C.Nonempty)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hs : E ⊂ B) :
    ∃ I : Finset α, I ⊆ E ∧ G.IsIndepSet (I : Set α) ∧
      vertexConnectivity G + 1 ≤ I.card ∧ (I ∩ C).Nonempty := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨n,⟨q⟩⟩ := of_start ((he a).mp (h.sub ha))
  let p := q.back
  have hp : p.v 0 = a := by change q.v (n-0) = _; simpa using q.last
  obtain ⟨r,hr,hpr⟩ := h.prefix p he hs (by rw [hp]; exact ha)
  have hk := h.later_count p hs.1 hout hnb hr hpr
  obtain ⟨I,hI,hi,hsize,_,htail⟩ :=
    p.later_independent he hs (q.endpoint he hs).1 (r+1)
  have hd (u) (hu : u ∈ I) : u ∉ C := by
    rcases htail u hu with rfl|⟨i,hir,hin,rfl⟩
    · exact fun huc => (show ¬ n ≤ r by omega) ((hpr n le_rfl).mp (by rw [p.last]; exact huc))
    · exact fun huc => (show r < i from hir).not_ge ((hpr i hin.le).mp huc)
  have hn (u) (hu : u ∈ I) (ha' : G.Adj a u) : False :=
    hd u hu (h.closed a ha u (hI hu) ha')
  refine ⟨insert a I,insert_subset (h.sub ha) hI,?_,?_,⟨a,mem_inter.mpr ⟨mem_insert_self _ _,ha⟩⟩⟩
  · intro u hu v hv hne
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · exact (hne rfl).elim
    · exact hn _ hv'
    · exact fun ha' => hn _ hu' ha'.symm
    · exact hi hu' hv' hne
  · rw [card_insert_of_notMem (fun h => hd _ h ha),hsize]
    exact Nat.add_le_add_right hk 1

end WOW199.Rotation
