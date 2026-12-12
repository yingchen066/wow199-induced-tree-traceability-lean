/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.VisitWeights

/-!
# A counterexample with exact double visits

Enlarge all cliques of copies at once, preserving nontraceability.
A finite upper bound for each relevant multiplicity is provided by
the spanning walks in the original graph.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {w : α → ℕ}

/-- Each nonsimplicial vertex can be chosen as the unique repeated
vertex of a spanning walk, with exactly two occurrences. -/
def HasDoubleVisits (G : SimpleGraph α) : Prop :=
  ∀ x, ¬G.IsClique {y | G.Adj x y} →
    ∃ P : List α, P.IsChain G.Adj ∧ ∀ v, P.count v = if x = v then 2 else 1

namespace CriticalVisits

private lemma cap (ha : HasSpanningWalks G) (x : α) :
    ∃ m : ℕ, 1 ≤ m ∧ (G.IsClique {y | G.Adj x y} → m = 1) ∧ (¬G.IsClique {y | G.Adj x y} →
      VisitWeights G (fun y => if x = y then m else 1)) := by
  by_cases h : G.IsClique {y | G.Adj x y}
  · exact ⟨1,le_rfl,fun _ => rfl,fun hn => (hn h).elim⟩
  obtain ⟨L,hc,hm,hn⟩ := ha x h
  refine ⟨L.count x,List.count_pos_iff.mpr (hm x),fun he => (h he).elim,fun _ =>
    ⟨L,hc.imp (fun _ _ e => .inr e),fun y => ?_⟩⟩
  by_cases he : x = y
  · subst y; simp
  · simp [he,hn y (Ne.symm he)]

variable [Fintype α]

theorem fixed_weights [Nonempty α] (ha : HasSpanningWalks G) (hno : ¬HasHamiltonianPath G) :
    ∃ w : α → ℕ, (∀ v, 1 ≤ w v) ∧ (∀ x, G.IsClique {y | G.Adj x y} → w x = 1) ∧
      ¬VisitWeights G w ∧
      ∀ x, ¬G.IsClique {y | G.Adj x y} →
        VisitWeights G (fun y => w y + if x = y then 1 else 0) := by
  choose c h1 hs hc using cap ha
  let P := fun n : ℕ => ∃ w : α → ℕ, (∀ v, 1 ≤ w v) ∧ w ≤ c ∧
    ¬VisitWeights G w ∧ (∑ v, (c v - w v)) = n
  have hp : ∃ n, P n :=
    ⟨_,fun _ => 1,fun _ => le_rfl,h1,fun h => hno (VisitWeights.unit_iff.mp h),rfl⟩
  obtain ⟨w,hw,hle,hn,hcst⟩ := Nat.find_spec hp
  refine ⟨w,hw,fun x hx => le_antisymm ((hle x).trans_eq (hs x hx)) (hw x),hn,fun x hx => ?_⟩
  have hlt : w x < c x := by
    by_contra! h
    apply hn
    refine (hc x hx).mono (fun y => ?_) (fun y => ?_)
    · split
      · exact h1 _
      · exact le_rfl
    · dsimp only
      split
      · subst y; exact h
      · exact hw y
  let u := fun y => w y + if x = y then 1 else 0
  have hu (y) : w y ≤ u y := Nat.le_add_right _ _
  have hub : u ≤ c := by
    intro y
    by_cases hy : x = y
    · subst y; simpa [u] using (show w x + 1 ≤ c x from hlt)
    · simpa [u,hy] using hle y
  have hl : (∑ v, (c v - u v)) < Nat.find hp := by
    rw [← hcst]
    refine Finset.sum_lt_sum (fun y _ => Nat.sub_le_sub_left (hu y) _) ⟨x,mem_univ _,?_⟩
    exact Nat.sub_lt_sub_left hlt (by simp [u])
  by_contra h
  exact Nat.find_min hp hl ⟨u,fun y => (hw y).trans (hu y),hub,h,rfl⟩

theorem maximal_weights [Nonempty α] (ha : HasSpanningWalks G) (hno : ¬HasHamiltonianPath G) :
    ∃ w : α → ℕ, (∀ v, 1 ≤ w v) ∧ ¬VisitWeights G w ∧
      ∀ x, ¬G.IsClique {y | G.Adj x y} →
        VisitWeights G (fun y => w y + if x = y then 1 else 0) := by
  obtain ⟨w,hw,_,hn,hx⟩ := fixed_weights ha hno
  exact ⟨w,hw,hn,hx⟩

omit [Fintype α] [DecidableEq α] in
theorem clique_lift {z : Σ v, Fin (w v)} (hx : G.IsClique {y | G.Adj z.1 y}) :
    (cliqueBlowup G w).IsClique {a | (cliqueBlowup G w).Adj z a} := by
  intro a ha b hb hab
  refine ⟨hab,?_⟩
  have ea : z.1 = a.1 ∨ G.Adj z.1 a.1 := (show (cliqueBlowup G w).Adj z a from ha).2
  have eb : z.1 = b.1 ∨ G.Adj z.1 b.1 := (show (cliqueBlowup G w).Adj z b from hb).2
  rcases ea with ea|ea
  · rw [← ea]; exact eb
  rcases eb with eb|eb
  · rw [← eb]; exact .inr ea.symm
  exact or_iff_not_imp_left.mpr fun h => hx ea eb h

/-- Only nonsimplicial vertices need more than one copy. -/
theorem fixed_blowup [Nonempty α] (ha : HasSpanningWalks G) (hno : ¬HasHamiltonianPath G) :
    ∃ w : α → ℕ, (∀ v, 1 ≤ w v) ∧ (∀ x, G.IsClique {y | G.Adj x y} → w x = 1) ∧
      ¬HasHamiltonianPath (cliqueBlowup G w) ∧
      HasDoubleVisits (cliqueBlowup G w) := by
  obtain ⟨w,hw,hs,hn,hx⟩ := fixed_weights ha hno
  have h : ¬HasHamiltonianPath (cliqueBlowup G w) := fun he =>
    hn ((VisitWeights.blowup_iff hw).mpr he)
  exact ⟨w,hw,hs,h,fun z hz =>
    VisitWeights.extra_visit z h (hx z.1 (fun hc => hz (clique_lift hc)))⟩

theorem blowup [Nonempty α] (ha : HasSpanningWalks G) (hno : ¬HasHamiltonianPath G) :
    ∃ w : α → ℕ, (∀ v, 1 ≤ w v) ∧ ¬HasHamiltonianPath (cliqueBlowup G w) ∧
      HasDoubleVisits (cliqueBlowup G w) := by
  obtain ⟨w,hw,_,hn,hx⟩ := fixed_blowup ha hno
  exact ⟨w,hw,hn,hx⟩

end CriticalVisits


variable [Fintype α] [Nontrivial α]

omit [DecidableEq α] [Fintype α] in
theorem cliqueBlowup_nontrivial (hw : ∀ v, 1 ≤ w v) :
    Nontrivial (Σ v, Fin (w v)) :=
  Function.Injective.nontrivial (f := fun v : α => (⟨v,⟨0,hw v⟩⟩ : Σ v, Fin (w v)))
    (fun _ _ h => congrArg Sigma.fst h)

/-- A cut in a clique blow-up must completely remove the copies of
enough base vertices to separate the surviving labels. -/
theorem cliqueBlowup_connectivity (G : SimpleGraph α) (hw : ∀ v, 1 ≤ w v) :
    vertexConnectivity G ≤ vertexConnectivity (cliqueBlowup G w) := by
  let β := Σ v, Fin (w v)
  let H := cliqueBlowup G w
  let : Nontrivial β := cliqueBlowup_nontrivial hw
  let g : α → β := fun v => ⟨v,⟨0,hw v⟩⟩
  have hn := Fintype.card_le_of_injective g (fun _ _ h => congrArg Sigma.fst h)
  apply card_le_vertexConnectivity_of_forall_connected
    ((vertexConnectivity_le_card_sub_one G).trans (Nat.sub_le_sub_right hn 1))
  intro S hs
  let R := univ.filter fun v : α => ∀ i, (⟨v,i⟩ : β) ∈ S
  have hr : R ⊆ S.image Sigma.fst := by
    intro v hv
    exact mem_image.mpr ⟨g v,(mem_filter.mp hv).2 _,rfl⟩
  have hc := connected_induce_compl_of_card_lt_vertexConnectivity
    (((card_le_card hr).trans card_image_le).trans_lt hs)
  have choice (x : ↥((R : Set α)ᶜ)) : ∃ i, (⟨x.1,i⟩ : β) ∉ S := by
    by_contra! h
    exact x.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  choose i hi using choice
  let f : G.induce ((R : Set α)ᶜ) →g H.induce ((S : Set β)ᶜ) :=
    ⟨fun x => ⟨⟨x.1,i x⟩,hi x⟩,fun e => ⟨fun he => e.ne
      (Subtype.ext (congrArg Sigma.fst he)),.inr e⟩⟩
  let p (a : ↥((S : Set β)ᶜ)) : ↥((R : Set α)ᶜ) :=
    ⟨a.val.1,fun hr => a.2 ((mem_filter.mp hr).2 a.val.2)⟩
  have reach (a : ↥((S : Set β)ᶜ)) :
      (H.induce ((S : Set β)ᶜ)).Reachable a (f (p a)) := by
    by_cases he : a = f (p a)
    · exact he ▸ (show (H.induce ((S : Set β)ᶜ)).Reachable a a from .refl _)
    · exact Adj.reachable ⟨fun h => he (Subtype.ext h),.inl rfl⟩
  let : Nonempty ↥((S : Set β)ᶜ) := hc.nonempty.map f
  exact ⟨fun a b => (reach a).trans (((hc (p a) (p b)).map f).trans (reach b).symm)⟩

/-- The new graph may have more vertices. Its connectivity can only
increase, and the order of a largest induced tree can only decrease. -/
theorem nontraceable_critical_blowup (G : SimpleGraph α) (hconn : G.Connected)
    (hno : ¬HasHamiltonianPath G) :
    ∃ (H : SimpleGraph α) (w : α → ℕ), G ≤ H ∧ (∀ v, 1 ≤ w v) ∧
      vertexConnectivity G ≤ vertexConnectivity (cliqueBlowup H w) ∧
      largestInducedTreeSize (cliqueBlowup H w) ≤ largestInducedTreeSize G ∧
      ¬HasHamiltonianPath (cliqueBlowup H w) ∧ HasDoubleVisits (cliqueBlowup H w) := by
  obtain ⟨H,hg,ht,hk,hn,ha⟩ := nontraceable_local_extension G hno
  obtain ⟨w,hw,hno',hd⟩ := CriticalVisits.blowup ha hn
  exact ⟨H,w,hg,hw,hk.trans (cliqueBlowup_connectivity H hw),
    (cliqueBlowup_tree_eq H (hconn.mono hg) w hw).trans_le ht,hno',hd⟩

/-- Equivalence across all finite vertex types in a given universe.
No bound on order, independence number or connectivity is added. -/
theorem wow199_double_visit_reduction.{u} :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nontrivial V] (H : SimpleGraph V),
      H.Connected → largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      HasHamiltonianPath H) ↔
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nontrivial V] (H : SimpleGraph V),
      H.Connected → largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      HasDoubleVisits H → HasHamiltonianPath H) := by
  constructor
  · exact fun h _ _ _ _ H hc ht _ => h H hc ht
  intro h V _ _ _ H hc ht
  by_contra hn
  obtain ⟨K,w,_,hw,hk,ht',hno,hd⟩ := nontraceable_critical_blowup H hc hn
  let : Nontrivial (Σ v, Fin (w v)) := cliqueBlowup_nontrivial hw
  exact hno (h _ (connected_of_one_le_vertexConnectivity
    ((one_le_vertexConnectivity_of_connected hc).trans hk)) (by omega) hd)

end WOW199
