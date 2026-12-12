/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.MatchingLabels

/-!
# Reducing a 2-factor to perfect matching

Each vertex has two copies. Each edge has two darts joined by an edge.
A dart can match its reverse or either copy at its initial vertex.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset

/-- A spanning 2-regular subgraph, allowing arbitrarily many components. -/
def HasTwoFactor {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ F : SimpleGraph α, F ≤ G ∧ ∀ v, Nat.card (F.neighborSet v) = 2

namespace Factor
variable {α ι : Type*} (G : SimpleGraph α)

abbrev Nodes := (α × Bool) ⊕ G.Dart

def link : Nodes G → Nodes G → Prop
  | .inl _, .inl _ => False
  | .inl p, .inr d => p.1 = d.fst
  | .inr d, .inl p => p.1 = d.fst
  | .inr d, .inr e => d.symm = e

def gadget : SimpleGraph (Nodes G) where
  Adj := link G
  symm := by
    constructor
    rintro (p | d) (q | e) h
    · exact h.elim
    · exact h
    · exact h
    · change d.symm = e at h
      subst e
      exact d.symm_symm
  loopless := by
    constructor
    rintro (p | d)
    · exact id
    · exact d.symm_ne

variable {G}

theorem of_matching [Fintype α] {M : (gadget G).Subgraph} (h : M.IsPerfectMatching) :
    HasTwoFactor G := by
  classical
  have hm (v : α) (b : Bool) : ∃ d : G.Dart, M.Adj (.inl (v,b)) (.inr d) ∧ d.fst = v := by
    obtain ⟨p | d,ha,_⟩ := h.1 (h.2 (.inl (v,b)))
    · exact (show False from ha.adj_sub).elim
    · exact ⟨d,ha,(show v = d.fst from ha.adj_sub).symm⟩
  choose p hp hfst using hm
  have hinj (v : α) : Function.Injective (fun b => (p v b).snd) := by
    intro b c heq
    have he : p v b = p v c := Dart.ext _ _ (Prod.ext ((hfst v b).trans (hfst v c).symm) heq)
    have ha := hp v b
    rw [he] at ha
    exact congrArg Prod.snd (Sum.inl.inj (h.1.eq_of_adj_right ha (hp v c)))
  have hadj (v : α) (b) : G.Adj v (p v b).snd := by
    have := (p v b).adj
    rwa [hfst v b] at this
  let F : SimpleGraph α := {
    Adj := fun v w => ∃ b, (p v b).snd = w
    symm := by
      constructor
      rintro v _ ⟨b,rfl⟩
      obtain ⟨⟨u,c⟩ | e,ha,_⟩ := h.1 (h.2 (.inr (p v b).symm))
      · have hu : u = (p v b).snd := ha.adj_sub
        have he := Sum.inr.inj (h.1.eq_of_adj_left (hp u c) (ha.symm))
        subst u
        exact ⟨c,by rw [he]; exact hfst v b⟩
      · have he : (p v b).symm.symm = e := ha.adj_sub
        rw [Dart.symm_symm] at he
        subst e
        cases h.1.eq_of_adj_right (hp v b) ha
    loopless := by
      constructor
      rintro v ⟨b,hb⟩
      exact (hadj v b).ne hb.symm }
  refine ⟨F,?_,?_⟩
  · rintro v _ ⟨b,rfl⟩
    exact hadj v b
  · intro v
    have he : F.neighborFinset v = univ.image (fun b => (p v b).snd) := by
      ext w
      rw [mem_neighborFinset,mem_image]
      simp [F]
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
    rw [← card_neighborFinset_eq_degree,he,card_image_of_injective _ (hinj v),card_univ,
      Fintype.card_bool]

variable [Fintype α] [DecidableRel G.Adj] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : Nodes G → Option ι}

/-- A reduced obstruction chooses all or neither of a vertex's two copies.
It deletes all outgoing darts at the vertices of T and no others. -/
structure Pattern [DecidableEq α] (G : SimpleGraph α) (f : Nodes G → Option ι) (S U : Finset α)
    (g : α → ι) : Prop where
  sub : U ⊆ S
  copies : ∀ v b, f (.inl (v,b)) = none ↔ v ∈ S \ U
  darts : ∀ d : G.Dart, f (.inr d) = none ↔ d.fst ∉ S
  color : ∀ v ∈ U, ∀ b, f (.inl (v,b)) = some (g v)
  colorD : ∀ d : G.Dart, d.fst ∈ U → f (.inr d) = some (g d.fst)
  same : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → g u = g v

theorem pattern [DecidableEq α] (hdeg : ∀ v, ∃ w, G.Adj v w) (h : Reduced (gadget G) f) :
    ∃ (S U : Finset α) (g : α → ι), Pattern G f S U g := by
  classical
  let i := Classical.arbitrary ι
  let C (v : α) (b : Bool) := f (.inl (v,b))
  let D (d : G.Dart) := f (.inr d)
  have same (v b) (d : G.Dart) (he : v = d.fst) (hv : C v b ≠ none) (hd : D d ≠ none) :
      C v b = D d := ((h.agree _ _ (show (gadget G).Adj (.inl (v,b)) (.inr d) from he)).resolve_left
        hv).resolve_left hd
  have hc (v b b') (hb : C v b = none) : C v b' = none := by
    by_contra hn
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hn
    apply h.rich (.inl (v,b)) hb a a
    rintro (p | d) hd
    · exact (show False from hd).elim
    by_cases h0 : D d = none
    · exact .inl h0
    exact .inr (.inl ((same v b' d hd hn h0).symm.trans ha))
  have hd (d : G.Dart) (hdel : D d = none) :
      C d.fst false ≠ none ∧ ∀ e : G.Dart, e.fst = d.fst → D e = none := by
    have hbound : ∀ a, (∀ b, C d.fst b = none ∨ C d.fst b = some a) → False := by
      intro a ha
      apply h.rich (.inr d) hdel a ((D d.symm).getD i)
      rintro (⟨v,b⟩ | e) he
      · change v = d.fst at he
        subst v
        exact (ha b).imp_right Or.inl
      · change d.symm = e at he
        subst e
        change D d.symm = none ∨ _ ∨ D d.symm = some ((D d.symm).getD i)
        cases D d.symm <;> simp
    have hn : C d.fst false ≠ none := fun he => hbound i fun b => .inl (hc _ _ _ he)
    refine ⟨hn,fun e he => ?_⟩
    by_contra he'
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp he'
    exact hbound a fun b => or_iff_not_imp_left.mpr fun hv =>
      (same _ _ e he.symm hv he').trans ha
  let S := univ.filter fun v => ∀ d : G.Dart, d.fst = v → D d ≠ none
  let U := S.filter fun v => C v false ≠ none
  let g := fun v => (C v false).getD i
  have hv (v) (b) : C v b = none ↔ v ∈ S \ U := by
    constructor
    · intro h0
      have hh := hc _ _ false h0
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun d he hdel =>
        (hd d hdel).1 (he ▸ hh)⟩,fun hu => (mem_filter.mp hu).2 hh⟩
    · intro h0
      obtain ⟨hs,hu⟩ := mem_sdiff.mp h0
      exact hc _ false _ (Classical.byContradiction fun hn => hu (mem_filter.mpr ⟨hs,hn⟩))
  have hvd (d : G.Dart) : D d = none ↔ d.fst ∉ S := by
    refine ⟨fun he hs => (mem_filter.mp hs).2 d rfl he,fun hn => ?_⟩
    by_contra h0
    exact hn (mem_filter.mpr ⟨mem_univ _, fun e he he' => h0 ((hd e he').2 _ he.symm)⟩)
  have hu (v) (hvu : v ∈ U) (b) : C v b = some (g v) := by
    have hn := (mem_filter.mp hvu).2
    have hn' : C v b ≠ none := fun he => hn (hc _ _ _ he)
    have he : C v false = some (g v) := by
      unfold g
      cases h0 : C v false with
      | none => exact (hn h0).elim
      | some a => rfl
    obtain ⟨w,hw⟩ := hdeg v
    let d : G.Dart := ⟨(v,w),hw⟩
    have hnd := (mem_filter.mp (mem_filter.mp hvu).1).2 d rfl
    exact (same _ _ d rfl hn' hnd).trans ((same _ _ d rfl hn hnd).symm.trans he)
  have huD (d : G.Dart) (hdu : d.fst ∈ U) : D d = some (g d.fst) := by
    have hn := (mem_filter.mp hdu).2
    have hn' := (mem_filter.mp (mem_filter.mp hdu).1).2 d rfl
    exact (same _ _ d rfl hn hn').symm.trans (hu _ hdu _)
  refine ⟨S,U,g,filter_subset _ _,hv,hvd,hu,huD,?_⟩
  intro x hx y hy hxy
  let d : G.Dart := ⟨(x,y),hxy⟩
  have h1 := huD d hx
  have h2 : D d.symm = some (g y) := huD d.symm hy
  have ha := h.agree _ _ (show (gadget G).Adj (.inr d) (.inr d.symm) from rfl)
  change D d = none ∨ D d.symm = none ∨ D d = D d.symm at ha
  rw [h1,h2] at ha
  simpa using ha

end Factor
end WOW199
