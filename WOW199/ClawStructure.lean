/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Induced-Claw Structural Decomposition for Graphs with `tree(G) ≤ 4`

Given a finite graph `G` with `largestInducedTreeSize G ≤ 4` containing an induced claw
`K = {c; x, y, z}`, we partition `V(G) \ K` into 11 neighborhood buckets
(`Axy, Axz, Ayz, Cx, Cy, Cz, Bxy, Bxz, Byz, T, U`) and the distance-2 set `R = V(G) \ N[K]`.

We establish:
1. **Exact Bucket Join/Clique Table**: forbidden 1-neighbor buckets are empty;
   `A = Axy ∪ Axz ∪ Ayz` is a single clique; `Cx, Cy, Cz` are cliques;
   complete joins `Bxy ↔ Bxz ↔ Byz`, `Axy ↔ Cx, Cy, Bxz, Byz`, `Cx ↔ T, U`;
   forced non-edges `Axy ↔ Cz`, `Bxy ↔ Cz`; independence bound `α(Bxy) ≤ 2`.
2. **Distance-2 Module Theorem** (for `R`): `R` attaches only to `B = Bxy ∪ Bxz ∪ Byz`;
   every component `R_j` of `R` is a clique completely joined to `N(R_j) ⊆ B`;
   distinct components have pairwise disjoint neighborhoods; and any `u ∈ Bxy` with
   `r ∈ R, G.Adj u r` has completely forced adjacency (`[0]`/`[1]`/`[]`) to every bucket.
3. **Independent-4-Set Classification in `N[K]`**: if `R = ∅` and `α(G) ≥ 4`, then up to a
   permutation of `(x, y, z)`, there exist `a ∈ Axy` and distinct `b₁, b₂ ∈ Bxy` forming an
   independent triple `{a, b₁, b₂}`, forcing `Axz = Ayz = Bxz = Byz = ∅`, separating
   `Z = {z} ∪ Cz` by `S = {c} ∪ T ∪ U`, and forcing `α(T ∪ U) ≤ 2`.
4. **Multi-Bucket `R`-Attachment Bound (Subcase B3b)**: if `r ∈ R` sees both `Bxy` and `Bxz`,
   then `A = ∅`, `R` is a single clique complete to all of `B`, and `α(T ∪ U) ≤ 2`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Induced Claw Structure and Symmetries -/

/-- An induced claw `K = {c; x, y, z}` in `G`. -/
structure Claw {α : Type*} (G : SimpleGraph α) where
  c : α
  x : α
  y : α
  z : α
  hxy_ne : x ≠ y
  hxz_ne : x ≠ z
  hyz_ne : y ≠ z
  hcx : G.Adj c x
  hcy : G.Adj c y
  hcz : G.Adj c z
  hnxy : ¬G.Adj x y
  hnxz : ¬G.Adj x z
  hnyz : ¬G.Adj y z

namespace Claw

variable {α : Type*} {G : SimpleGraph α} (K : Claw G)

lemma hcx_ne : K.c ≠ K.x := K.hcx.ne
lemma hcy_ne : K.c ≠ K.y := K.hcy.ne
lemma hcz_ne : K.c ≠ K.z := K.hcz.ne

/-- Swap leaves `x` and `y`. -/
def swapXY : Claw G where
  c := K.c; x := K.y; y := K.x; z := K.z
  hxy_ne := K.hxy_ne.symm; hxz_ne := K.hyz_ne; hyz_ne := K.hxz_ne
  hcx := K.hcy; hcy := K.hcx; hcz := K.hcz
  hnxy := fun h => K.hnxy h.symm; hnxz := K.hnyz; hnyz := K.hnxz

/-- Swap leaves `x` and `z`. -/
def swapXZ : Claw G where
  c := K.c; x := K.z; y := K.y; z := K.x
  hxy_ne := K.hyz_ne.symm; hxz_ne := K.hxz_ne.symm; hyz_ne := K.hxy_ne.symm
  hcx := K.hcz; hcy := K.hcy; hcz := K.hcx
  hnxy := fun h => K.hnyz h.symm; hnxz := fun h => K.hnxz h.symm; hnyz := fun h => K.hnxy h.symm

/-- Swap leaves `y` and `z`. -/
def swapYZ : Claw G where
  c := K.c; x := K.x; y := K.z; z := K.y
  hxy_ne := K.hxz_ne; hxz_ne := K.hxy_ne; hyz_ne := K.hyz_ne.symm
  hcx := K.hcx; hcy := K.hcz; hcz := K.hcy
  hnxy := K.hnxz; hnxz := K.hnxy; hnyz := fun h => K.hnyz h.symm

/-- Cyclic permutation `(x, y, z) ↦ (y, z, x)`. -/
def rot : Claw G where
  c := K.c; x := K.y; y := K.z; z := K.x
  hxy_ne := K.hyz_ne; hxz_ne := K.hxy_ne.symm; hyz_ne := K.hxz_ne.symm
  hcx := K.hcy; hcy := K.hcz; hcz := K.hcx
  hnxy := K.hnyz; hnxz := fun h => K.hnxy h.symm; hnyz := fun h => K.hnxz h.symm

/-! ### Bucket Predicates -/

def inK (v : α) : Prop := v = K.c ∨ v = K.x ∨ v = K.y ∨ v = K.z

def isR (v : α) : Prop :=
  ¬K.inK v ∧ ¬G.Adj v K.c ∧ ¬G.Adj v K.x ∧ ¬G.Adj v K.y ∧ ¬G.Adj v K.z

def isAxy (v : α) : Prop := ¬G.Adj v K.c ∧ G.Adj v K.x ∧ G.Adj v K.y ∧ ¬G.Adj v K.z
def isAxz (v : α) : Prop := ¬G.Adj v K.c ∧ G.Adj v K.x ∧ ¬G.Adj v K.y ∧ G.Adj v K.z
def isAyz (v : α) : Prop := ¬G.Adj v K.c ∧ ¬G.Adj v K.x ∧ G.Adj v K.y ∧ G.Adj v K.z

def isCx (v : α) : Prop := G.Adj v K.c ∧ G.Adj v K.x ∧ ¬G.Adj v K.y ∧ ¬G.Adj v K.z
def isCy (v : α) : Prop := G.Adj v K.c ∧ ¬G.Adj v K.x ∧ G.Adj v K.y ∧ ¬G.Adj v K.z
def isCz (v : α) : Prop := G.Adj v K.c ∧ ¬G.Adj v K.x ∧ ¬G.Adj v K.y ∧ G.Adj v K.z

def isBxy (v : α) : Prop := G.Adj v K.c ∧ G.Adj v K.x ∧ G.Adj v K.y ∧ ¬G.Adj v K.z
def isBxz (v : α) : Prop := G.Adj v K.c ∧ G.Adj v K.x ∧ ¬G.Adj v K.y ∧ G.Adj v K.z
def isByz (v : α) : Prop := G.Adj v K.c ∧ ¬G.Adj v K.x ∧ G.Adj v K.y ∧ G.Adj v K.z

def isT (v : α) : Prop := v ≠ K.c ∧ ¬G.Adj v K.c ∧ G.Adj v K.x ∧ G.Adj v K.y ∧ G.Adj v K.z
def isU (v : α) : Prop := G.Adj v K.c ∧ G.Adj v K.x ∧ G.Adj v K.y ∧ G.Adj v K.z

def isA (v : α) : Prop := K.isAxy v ∨ K.isAxz v ∨ K.isAyz v
def isB (v : α) : Prop := K.isBxy v ∨ K.isBxz v ∨ K.isByz v

lemma not_inK_of_isAxy {v} (h : K.isAxy v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.2.2.2 K.hcz
  · exact h.2.1.ne rfl
  · exact h.2.2.1.ne rfl
  · exact K.hnxz h.2.1.symm

lemma not_inK_of_isAxz {v} (h : K.isAxz v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.2.2.1 K.hcy
  · exact h.2.1.ne rfl
  · exact K.hnxy h.2.1.symm
  · exact h.2.2.2.ne rfl

lemma not_inK_of_isAyz {v} (h : K.isAyz v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.2.1 K.hcx
  · exact K.hnxy h.2.2.1
  · exact h.2.2.1.ne rfl
  · exact h.2.2.2.ne rfl

lemma not_inK_of_isCx {v} (h : K.isCx v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact h.2.1.ne rfl
  · exact K.hnxy h.2.1.symm
  · exact K.hnxz h.2.1.symm

lemma not_inK_of_isCy {v} (h : K.isCy v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact K.hnxy h.2.2.1
  · exact h.2.2.1.ne rfl
  · exact K.hnyz h.2.2.1.symm

lemma not_inK_of_isCz {v} (h : K.isCz v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact K.hnxz h.2.2.2
  · exact K.hnyz h.2.2.2
  · exact h.2.2.2.ne rfl

lemma not_inK_of_isBxy {v} (h : K.isBxy v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact h.2.1.ne rfl
  · exact h.2.2.1.ne rfl
  · exact K.hnxz h.2.1.symm

lemma not_inK_of_isBxz {v} (h : K.isBxz v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact h.2.1.ne rfl
  · exact K.hnxy h.2.1.symm
  · exact h.2.2.2.ne rfl

lemma not_inK_of_isByz {v} (h : K.isByz v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact K.hnxy h.2.2.1
  · exact h.2.2.1.ne rfl
  · exact h.2.2.2.ne rfl

lemma not_inK_of_isT {v} (h : K.isT v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1 rfl
  · exact h.2.2.1.ne rfl
  · exact h.2.2.2.1.ne rfl
  · exact h.2.2.2.2.ne rfl

lemma not_inK_of_isU {v} (h : K.isU v) : ¬K.inK v := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1.ne rfl
  · exact h.2.1.ne rfl
  · exact h.2.2.1.ne rfl
  · exact h.2.2.2.ne rfl

end Claw

/-! ### Exact Local Obstructions when `largestInducedTreeSize G ≤ 4` -/

section TreeLeFour

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
variable (K : Claw G) (ht : largestInducedTreeSize G ≤ 4)
include ht

/-- No vertex outside `K` is adjacent solely to `c` (else `K_{1,4}` at `c`). -/
lemma Claw.no_only_c {u : α} (hu : ¬K.inK u) (huc : G.Adj u K.c)
    (hnx : ¬G.Adj u K.x) (hny : ¬G.Adj u K.y) (hnz : ¬G.Adj u K.z) : False :=
  no_k14_of_tree_le_four ht
    K.hxy_ne K.hxz_ne (fun h => hu (Or.inr (Or.inl h.symm)))
    K.hyz_ne (fun h => hu (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hu (Or.inr (Or.inr (Or.inr h.symm))))
    K.hcx K.hcy K.hcz huc.symm
    K.hnxy K.hnxz (fun h => hnx h.symm) K.hnyz (fun h => hny h.symm) (fun h => hnz h.symm)

/-- No vertex outside `K` is adjacent solely to `x` (else `fork(c; x-u, y, z)`). -/
lemma Claw.no_only_x {u : α} (hu : ¬K.inK u) (hnc : ¬G.Adj u K.c)
    (hux : G.Adj u K.x) (hny : ¬G.Adj u K.y) (hnz : ¬G.Adj u K.z) : False :=
  no_fork_of_tree_le_four ht
    K.hxy_ne K.hxz_ne K.hyz_ne
    (fun h => hu (Or.inl h.symm))
    (fun h => hu (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hu (Or.inr (Or.inr (Or.inr h.symm))))
    K.hcx K.hcy K.hcz hux.symm
    K.hnxy K.hnxz K.hnyz (fun h => hnc h.symm) (fun h => hny h.symm) (fun h => hnz h.symm)

/-- Exhaustive classification of every vertex `v : α` relative to `K` when `tree(G) ≤ 4`. -/
lemma Claw.classify (v : α) :
    K.inK v ∨ K.isR v ∨
    K.isAxy v ∨ K.isAxz v ∨ K.isAyz v ∨
    K.isCx v ∨ K.isCy v ∨ K.isCz v ∨
    K.isBxy v ∨ K.isBxz v ∨ K.isByz v ∨
    K.isT v ∨ K.isU v := by
  by_cases hK : K.inK v
  · exact Or.inl hK
  · have hvc : v ≠ K.c := fun h => hK (Or.inl h)
    by_cases hc : G.Adj v K.c <;> by_cases hx : G.Adj v K.x <;>
    by_cases hy : G.Adj v K.y <;> by_cases hz : G.Adj v K.z
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hx, hy, hz⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩)))))))
    · exact (K.no_only_c ht hK hc hx hy hz).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hvc, hc, hx, hy, hz⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩)))
    · exact (K.no_only_x ht hK hc hx hy hz).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hx, hy, hz⟩))))
    · exact (K.swapXY.no_only_x ht (by intro h; apply hK; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapXY]) hc hy hx hz).elim
    · exact (K.swapXZ.no_only_x ht (by intro h; apply hK; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapXZ]) hc hz hy hx).elim
    · exact Or.inr (Or.inl ⟨hK, hc, hx, hy, hz⟩)

/-! ### Pairwise Bucket Forced Relations -/

/-- `Axy` is a clique: `fork(x; c-z, u, v)`. -/
lemma Claw.adj_Axy_Axy {u v : α} (hu : K.isAxy u) (hv : K.isAxy v) (hne : u ≠ v) :
    G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isAxy hu
  have hvK := K.not_inK_of_isAxy hv
  exact no_fork_of_tree_le_four ht
    (fun h => huK (Or.inl h.symm)) (fun h => hvK (Or.inl h.symm)) hne
    K.hxz_ne (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    (fun h => hvK (Or.inr (Or.inr (Or.inr h))))
    K.hcx.symm hu.2.1.symm hv.2.1.symm K.hcz
    (fun h => hu.1 h.symm) (fun h => hv.1 h.symm) hnuv
    K.hnxz (fun h => hu.2.2.2 h) (fun h => hv.2.2.2 h)

/-- `Axy ↔ Axz : [1]`: `P₅(u - y - c - z - v)`. -/
lemma Claw.adj_Axy_Axz {u v : α} (hu : K.isAxy u) (hv : K.isAxz v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isAxy hu
  have hvK := K.not_inK_of_isAxz hv
  have h5 := isP5Free_of_tree_le_four ht u K.y K.c K.z v
    hu.2.2.1 K.hcy.symm K.hcz hv.2.2.2.symm
    hu.1 hu.2.2.2 hnuv K.hnyz (fun h => hv.2.2.1 h.symm) (fun h => hv.1 h.symm)
  rcases h5 with h | h | h | h | h | h
  · exact huK (Or.inl h)
  · exact huK (Or.inr (Or.inr (Or.inr h)))
  · subst h; exact hu.2.2.2 hv.2.2.2
  · exact K.hyz_ne h
  · exact hvK (Or.inr (Or.inr (Or.inl h.symm)))
  · exact hvK (Or.inl h.symm)

/-- `A = Axy ∪ Axz ∪ Ayz` is ONE SINGLE CLIQUE! -/
lemma Claw.adj_A_A {u v : α} (hu : K.isA u) (hv : K.isA v) (hne : u ≠ v) : G.Adj u v := by
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact K.adj_Axy_Axy ht hu hv hne
  · exact K.adj_Axy_Axz ht hu hv
  · exact K.swapXY.adj_Axy_Axz ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ⟨hv.1, hv.2.2.1, hv.2.1, hv.2.2.2⟩
  · exact (K.adj_Axy_Axz ht hv hu).symm
  · exact K.swapYZ.adj_Axy_Axy ht ⟨hu.1, hu.2.1, hu.2.2.2, hu.2.2.1⟩ ⟨hv.1, hv.2.1, hv.2.2.2, hv.2.2.1⟩ hne
  · exact (K.swapXZ.adj_Axy_Axz ht ⟨hv.1, hv.2.2.2, hv.2.2.1, hv.2.1⟩ ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩).symm
  · exact (K.swapXY.adj_Axy_Axz ht ⟨hv.1, hv.2.2.1, hv.2.1, hv.2.2.2⟩ ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩).symm
  · exact K.swapXZ.adj_Axy_Axz ht ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩ ⟨hv.1, hv.2.2.2, hv.2.2.1, hv.2.1⟩
  · exact K.rot.adj_Axy_Axy ht ⟨hu.1, hu.2.2.1, hu.2.2.2, hu.2.1⟩ ⟨hv.1, hv.2.2.1, hv.2.2.2, hv.2.1⟩ hne

-- Fix the middle branch `(hu : isAxz) (hv : isAyz)` cleanly using `.symm`!

/-- `Axy ↔ Cx : [1]`: `fork(c; y-u, z, v)`. -/
lemma Claw.adj_Axy_Cx {u v : α} (hu : K.isAxy u) (hv : K.isCx v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isAxy hu
  have hvK := K.not_inK_of_isCx hv
  exact no_fork_of_tree_le_four ht
    K.hyz_ne (fun h => hvK (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hvK (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => huK (Or.inl h.symm))
    (fun h => huK (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hnuv (by subst h; exact (hu.1 hv.1).elim))
    K.hcy K.hcz hv.1.symm hu.2.2.1.symm
    K.hnyz (fun h => hv.2.2.1 h.symm) (fun h => hv.2.2.2 h.symm)
    (fun h => hu.1 h.symm) (fun h => hu.2.2.2 h.symm) (fun h => hnuv h.symm)

/-- `Axy ↔ Cz : [0]`: `fork(u; v-z, x, y)`. -/
lemma Claw.not_adj_Axy_Cz {u v : α} (hu : K.isAxy u) (hv : K.isCz v) : ¬G.Adj u v := by
  intro huv
  have huK := K.not_inK_of_isAxy hu
  have hvK := K.not_inK_of_isCz hv
  exact no_fork_of_tree_le_four ht
    (fun h => hvK (Or.inr (Or.inl h)))
    (fun h => hvK (Or.inr (Or.inr (Or.inl h))))
    K.hxy_ne
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    K.hxz_ne K.hyz_ne
    huv hu.2.1 hu.2.2.1 hv.2.2.2
    hv.2.1 hv.2.2.1 K.hnxy
    hu.2.2.2 K.hnxz K.hnyz

/-- `Axy ↔ Bxz : [1]`: `P₅(y - u - x - v - z)`. -/
lemma Claw.adj_Axy_Bxz {u v : α} (hu : K.isAxy u) (hv : K.isBxz v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isAxy hu
  have hvK := K.not_inK_of_isBxz hv
  have h5 := isP5Free_of_tree_le_four ht K.y u K.x v K.z
    hu.2.2.1.symm hu.2.1 hv.2.1.symm hv.2.2.2
    (fun h => K.hnxy h.symm) (fun h => hv.2.2.1 h.symm) K.hnyz
    hnuv hu.2.2.2 K.hnxz
  rcases h5 with h | h | h | h | h | h
  · exact K.hxy_ne h.symm
  · exact hvK (Or.inr (Or.inr (Or.inl h.symm)))
  · exact K.hyz_ne h
  · subst h; exact hu.1 hv.1
  · exact huK (Or.inr (Or.inr (Or.inr h)))
  · exact K.hxz_ne h

/-- `Cx` is a clique: `K_{1,4}(c; y, z, u, v)`. -/
lemma Claw.adj_Cx_Cx {u v : α} (hu : K.isCx u) (hv : K.isCx v) (hne : u ≠ v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isCx hu
  have hvK := K.not_inK_of_isCx hv
  exact no_k14_of_tree_le_four ht
    K.hyz_ne (fun h => huK (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hvK (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => huK (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hvK (Or.inr (Or.inr (Or.inr h.symm))))
    hne
    K.hcy K.hcz hu.1.symm hv.1.symm
    K.hnyz (fun h => hu.2.2.1 h.symm) (fun h => hv.2.2.1 h.symm)
    (fun h => hu.2.2.2 h.symm) (fun h => hv.2.2.2 h.symm) hnuv

/-- `Cx ↔ Byz : [0]`: `fork(v; u-x, y, z)`. -/
lemma Claw.not_adj_Cx_Byz {u v : α} (hu : K.isCx u) (hv : K.isByz v) : ¬G.Adj u v := by
  intro huv
  have huK := K.not_inK_of_isCx hu
  have hvK := K.not_inK_of_isByz hv
  exact no_fork_of_tree_le_four ht
    (fun h => huK (Or.inr (Or.inr (Or.inl h))))
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    K.hyz_ne
    (fun h => hvK (Or.inr (Or.inl h)))
    K.hxy_ne.symm K.hxz_ne.symm
    huv.symm hv.2.2.1 hv.2.2.2 hu.2.1
    hu.2.2.1 hu.2.2.2 K.hnyz
    hv.2.1 (fun h => K.hnxy h.symm) (fun h => K.hnxz h.symm)

/-- `Cx ↔ T : [1]`: `fork(v; x-u, y, z)`. -/
lemma Claw.adj_Cx_T {u v : α} (hu : K.isCx u) (hv : K.isT v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isCx hu
  have hvK := K.not_inK_of_isT hv
  exact no_fork_of_tree_le_four ht
    K.hxy_ne K.hxz_ne K.hyz_ne
    (fun h => by subst h; exact hv.2.1 hu.1)
    (fun h => huK (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => huK (Or.inr (Or.inr (Or.inr h.symm))))
    hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 hu.2.1.symm
    K.hnxy K.hnxz K.hnyz
    (fun h => hnuv h.symm) (fun h => hu.2.2.1 h.symm) (fun h => hu.2.2.2 h.symm)

/-- `Cx ↔ U : [1]`: `fork(v; x-u, y, z)`. -/
lemma Claw.adj_Cx_U {u v : α} (hu : K.isCx u) (hv : K.isU v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isCx hu
  exact no_fork_of_tree_le_four ht
    K.hxy_ne K.hxz_ne K.hyz_ne
    (fun h => by subst h; exact hu.2.2.1 hv.2.2.1)
    (fun h => huK (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => huK (Or.inr (Or.inr (Or.inr h.symm))))
    hv.2.1 hv.2.2.1 hv.2.2.2 hu.2.1.symm
    K.hnxy K.hnxz K.hnyz
    (fun h => hnuv h.symm) (fun h => hu.2.2.1 h.symm) (fun h => hu.2.2.2 h.symm)

/-- `Bxy ↔ Bxz : [1]`: `P₅(y - u - x - v - z)`. -/
lemma Claw.adj_Bxy_Bxz {u v : α} (hu : K.isBxy u) (hv : K.isBxz v) : G.Adj u v := by
  by_contra hnuv
  have huK := K.not_inK_of_isBxy hu
  have hvK := K.not_inK_of_isBxz hv
  have h5 := isP5Free_of_tree_le_four ht K.y u K.x v K.z
    hu.2.2.1.symm hu.2.1 hv.2.1.symm hv.2.2.2
    (fun h => K.hnxy h.symm) (fun h => hv.2.2.1 h.symm) K.hnyz
    hnuv hu.2.2.2 K.hnxz
  rcases h5 with h | h | h | h | h | h
  · exact K.hxy_ne h.symm
  · exact hvK (Or.inr (Or.inr (Or.inl h.symm)))
  · exact K.hyz_ne h
  · subst h; exact hu.2.2.2 hv.2.2.2
  · exact huK (Or.inr (Or.inr (Or.inr h)))
  · exact K.hxz_ne h

/-- `α(Bxy) ≤ 2`: `K_{1,4}(c; z, b₁, b₂, b₃)`. -/
lemma Claw.alpha_le_two_Bxy {I : Finset α} (hI : ∀ v ∈ I, K.isBxy v)
    (hind : G.IsIndepSet (I : Set α)) : I.card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ I.card := by omega
  obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hScard
  obtain ⟨b₁, b₂, b₃, h12, h13, h23, rfl⟩ := hScard
  have hb₁ := hI b₁ (hSI (by simp))
  have hb₂ := hI b₂ (hSI (by simp))
  have hb₃ := hI b₃ (hSI (by simp))
  have hz1 : K.z ≠ b₁ := fun h => (K.not_inK_of_isBxy hb₁) (Or.inr (Or.inr (Or.inr h.symm)))
  have hz2 : K.z ≠ b₂ := fun h => (K.not_inK_of_isBxy hb₂) (Or.inr (Or.inr (Or.inr h.symm)))
  have hz3 : K.z ≠ b₃ := fun h => (K.not_inK_of_isBxy hb₃) (Or.inr (Or.inr (Or.inr h.symm)))
  exact no_k14_of_tree_le_four ht
    hz1 hz2 hz3 h12 h13 h23
    K.hcz hb₁.1.symm hb₂.1.symm hb₃.1.symm
    (fun h => hb₁.2.2.2 h.symm) (fun h => hb₂.2.2.2 h.symm) (fun h => hb₃.2.2.2 h.symm)
    (hind (hSI (by simp)) (hSI (by simp)) h12)
    (hind (hSI (by simp)) (hSI (by simp)) h13)
    (hind (hSI (by simp)) (hSI (by simp)) h23)

/-! ### Distance-2 Module Theorem for `R = V(G) \ N[K]` -/

/-- No vertex of `R` is adjacent to `Axy` (`P₅(z - c - x - u - r)`). -/
lemma Claw.not_adj_Axy_R {u r : α} (hu : K.isAxy u) (hr : K.isR r) : ¬G.Adj u r := by
  intro hur
  have huK := K.not_inK_of_isAxy hu
  have h5 := isP5Free_of_tree_le_four ht K.z K.c K.x u r
    K.hcz.symm K.hcx hu.2.1.symm hur
    (fun h => K.hnxz h.symm) (fun h => hu.2.2.2 h.symm) (fun h => hr.2.2.2.2 h.symm)
    (fun h => hu.1 h.symm) (fun h => hr.2.1 h.symm) (fun h => hr.2.2.1 h.symm)
  rcases h5 with h | h | h | h | h | h
  · exact K.hxz_ne h.symm
  · exact huK (Or.inr (Or.inr (Or.inr h.symm)))
  · exact hr.1 (Or.inr (Or.inr (Or.inr h.symm)))
  · exact huK (Or.inl h.symm)
  · exact hr.1 (Or.inl h.symm)
  · exact hr.1 (Or.inr (Or.inl h.symm))

/-- No vertex of `R` is adjacent to `Cx` (`fork(c; u-r, y, z)`). -/
lemma Claw.not_adj_Cx_R {u r : α} (hu : K.isCx u) (hr : K.isR r) : ¬G.Adj u r := by
  intro hur
  have huK := K.not_inK_of_isCx hu
  exact no_fork_of_tree_le_four ht
    (fun h => huK (Or.inr (Or.inr (Or.inl h))))
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    K.hyz_ne
    (fun h => hr.1 (Or.inl h.symm))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inr h.symm))))
    hu.1.symm K.hcy K.hcz hur
    hu.2.2.1 hu.2.2.2 K.hnyz
    (fun h => hr.2.1 h.symm) (fun h => hr.2.2.2.1 h.symm) (fun h => hr.2.2.2.2 h.symm)

/-- No vertex of `R` is adjacent to `T` (`K_{1,4}(u; x, y, z, r)`). -/
lemma Claw.not_adj_T_R {u r : α} (hu : K.isT u) (hr : K.isR r) : ¬G.Adj u r := by
  intro hur
  exact no_k14_of_tree_le_four ht
    K.hxy_ne K.hxz_ne (fun h => hr.1 (Or.inr (Or.inl h.symm)))
    K.hyz_ne (fun h => hr.1 (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inr h.symm))))
    hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2 hur
    K.hnxy K.hnxz (fun h => hr.2.2.1 h.symm) K.hnyz
    (fun h => hr.2.2.2.1 h.symm) (fun h => hr.2.2.2.2 h.symm)

/-- No vertex of `R` is adjacent to `U` (`K_{1,4}(u; x, y, z, r)`). -/
lemma Claw.not_adj_U_R {u r : α} (hu : K.isU u) (hr : K.isR r) : ¬G.Adj u r := by
  intro hur
  exact no_k14_of_tree_le_four ht
    K.hxy_ne K.hxz_ne (fun h => hr.1 (Or.inr (Or.inl h.symm)))
    K.hyz_ne (fun h => hr.1 (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inr h.symm))))
    hu.2.1 hu.2.2.1 hu.2.2.2 hur
    K.hnxy K.hnxz (fun h => hr.2.2.1 h.symm) K.hnyz
    (fun h => hr.2.2.2.1 h.symm) (fun h => hr.2.2.2.2 h.symm)

/-- Any neighbor outside `R` of a vertex `r ∈ R` MUST lie in `B = Bxy ∪ Bxz ∪ Byz`! -/
lemma Claw.neighbor_of_R_in_B {u r : α} (hr : K.isR r) (huR : ¬K.isR u) (hur : G.Adj u r) :
    K.isB u := by
  rcases K.classify ht u with hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
  · rcases hK with rfl | rfl | rfl | rfl
    · exact (hr.2.1 hur.symm).elim
    · exact (hr.2.2.1 hur.symm).elim
    · exact (hr.2.2.2.1 hur.symm).elim
    · exact (hr.2.2.2.2 hur.symm).elim
  · exact (huR hR).elim
  · exact (K.not_adj_Axy_R ht hAxy hr hur).elim
  · exact (K.swapYZ.not_adj_Axy_R ht ⟨hAxz.1, hAxz.2.1, hAxz.2.2.2, hAxz.2.2.1⟩
      ⟨by intro h; apply hr.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
       hr.2.1, hr.2.2.1, hr.2.2.2.2, hr.2.2.2.1⟩ hur).elim
  · exact (K.rot.not_adj_Axy_R ht ⟨hAyz.1, hAyz.2.2.1, hAyz.2.2.2, hAyz.2.1⟩
      ⟨by intro h; apply hr.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.rot],
       hr.2.1, hr.2.2.2.1, hr.2.2.2.2, hr.2.2.1⟩ hur).elim
  · exact (K.not_adj_Cx_R ht hCx hr hur).elim
  · exact (K.swapXY.not_adj_Cx_R ht ⟨hCy.1, hCy.2.2.1, hCy.2.1, hCy.2.2.2⟩
      ⟨by intro h; apply hr.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapXY],
       hr.2.1, hr.2.2.2.1, hr.2.2.1, hr.2.2.2.2⟩ hur).elim
  · exact (K.swapXZ.not_adj_Cx_R ht ⟨hCz.1, hCz.2.2.2, hCz.2.2.1, hCz.2.1⟩
      ⟨by intro h; apply hr.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapXZ],
       hr.2.1, hr.2.2.2.2, hr.2.2.2.1, hr.2.2.1⟩ hur).elim
  · exact Or.inl hBxy
  · exact Or.inr (Or.inl hBxz)
  · exact Or.inr (Or.inr hByz)
  · exact (K.not_adj_T_R ht hT hr hur).elim
  · exact (K.not_adj_U_R ht hU hr hur).elim

/-- Module property of `R`: if `u ∈ Bxy` sees `r₁ ∈ R` and `r₁ ~ r₂ ∈ R`, then `u ~ r₂`
(`P₅(z - c - u - r₁ - r₂)`). -/
lemma Claw.r_module_Bxy {u r₁ r₂ : α} (hu : K.isBxy u) (hr₁ : K.isR r₁) (hr₂ : K.isR r₂)
    (hur₁ : G.Adj u r₁) (hr₁₂ : G.Adj r₁ r₂) : G.Adj u r₂ := by
  by_contra hnur₂
  have huK := K.not_inK_of_isBxy hu
  have h5 := isP5Free_of_tree_le_four ht K.z K.c u r₁ r₂
    K.hcz.symm hu.1.symm hur₁ hr₁₂
    (fun h => hu.2.2.2 h.symm) (fun h => hr₁.2.2.2.2 h.symm) (fun h => hr₂.2.2.2.2 h.symm)
    (fun h => hr₁.2.1 h.symm) (fun h => hr₂.2.1 h.symm) hnur₂
  rcases h5 with h | h | h | h | h | h
  · exact huK (Or.inr (Or.inr (Or.inr h.symm)))
  · exact hr₁.1 (Or.inr (Or.inr (Or.inr h.symm)))
  · exact hr₂.1 (Or.inr (Or.inr (Or.inr h.symm)))
  · exact hr₁.1 (Or.inl h.symm)
  · exact hr₂.1 (Or.inl h.symm)
  · subst h; exact hr₂.2.1 hu.1

/-- General module property for any `u ∈ B`. -/
lemma Claw.r_module_B {u r₁ r₂ : α} (hu : K.isB u) (hr₁ : K.isR r₁) (hr₂ : K.isR r₂)
    (hur₁ : G.Adj u r₁) (hr₁₂ : G.Adj r₁ r₂) : G.Adj u r₂ := by
  rcases hu with hxy | hxz | hyz
  · exact K.r_module_Bxy ht hxy hr₁ hr₂ hur₁ hr₁₂
  · exact K.swapYZ.r_module_Bxy ht ⟨hxz.1, hxz.2.1, hxz.2.2.2, hxz.2.2.1⟩
      ⟨by intro h; apply hr₁.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
       hr₁.2.1, hr₁.2.2.1, hr₁.2.2.2.2, hr₁.2.2.2.1⟩
      ⟨by intro h; apply hr₂.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
       hr₂.2.1, hr₂.2.2.1, hr₂.2.2.2.2, hr₂.2.2.2.1⟩ hur₁ hr₁₂
  · exact K.rot.r_module_Bxy ht ⟨hyz.1, hyz.2.2.1, hyz.2.2.2, hyz.2.1⟩
      ⟨by intro h; apply hr₁.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.rot],
       hr₁.2.1, hr₁.2.2.2.1, hr₁.2.2.2.2, hr₁.2.2.1⟩
      ⟨by intro h; apply hr₂.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.rot],
       hr₂.2.1, hr₂.2.2.2.1, hr₂.2.2.2.2, hr₂.2.2.1⟩ hur₁ hr₁₂

/-- Clique & disjoint-neighborhood property of `R`: two distinct `r₁, r₂ ∈ R` sharing a
neighbor `u ∈ Bxy` MUST be adjacent (`fork(u; c-z, r₁, r₂)`). -/
lemma Claw.r_common_neighbor_Bxy {u r₁ r₂ : α} (hu : K.isBxy u) (hr₁ : K.isR r₁) (hr₂ : K.isR r₂)
    (hne : r₁ ≠ r₂) (hur₁ : G.Adj u r₁) (hur₂ : G.Adj u r₂) : G.Adj r₁ r₂ := by
  by_contra hnr
  have huK := K.not_inK_of_isBxy hu
  exact no_fork_of_tree_le_four ht
    (fun h => hr₁.1 (Or.inl h.symm)) (fun h => hr₂.1 (Or.inl h.symm)) hne
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    (fun h => hr₁.1 (Or.inr (Or.inr (Or.inr h))))
    (fun h => hr₂.1 (Or.inr (Or.inr (Or.inr h))))
    hu.1 hur₁ hur₂ K.hcz
    (fun h => hr₁.2.1 h.symm) (fun h => hr₂.2.1 h.symm) hnr
    hu.2.2.2 hr₁.2.2.2.2 hr₂.2.2.2.2

/-- General common-neighbor clique lemma for `u ∈ B`. -/
lemma Claw.r_common_neighbor_B {u r₁ r₂ : α} (hu : K.isB u) (hr₁ : K.isR r₁) (hr₂ : K.isR r₂)
    (hne : r₁ ≠ r₂) (hur₁ : G.Adj u r₁) (hur₂ : G.Adj u r₂) : G.Adj r₁ r₂ := by
  rcases hu with hxy | hxz | hyz
  · exact K.r_common_neighbor_Bxy ht hxy hr₁ hr₂ hne hur₁ hur₂
  · exact K.swapYZ.r_common_neighbor_Bxy ht ⟨hxz.1, hxz.2.1, hxz.2.2.2, hxz.2.2.1⟩
      ⟨by intro h; apply hr₁.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
       hr₁.2.1, hr₁.2.2.1, hr₁.2.2.2.2, hr₁.2.2.2.1⟩
      ⟨by intro h; apply hr₂.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
       hr₂.2.1, hr₂.2.2.1, hr₂.2.2.2.2, hr₂.2.2.2.1⟩ hne hur₁ hur₂
  · exact K.rot.r_common_neighbor_Bxy ht ⟨hyz.1, hyz.2.2.1, hyz.2.2.2, hyz.2.1⟩
      ⟨by intro h; apply hr₁.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.rot],
       hr₁.2.1, hr₁.2.2.2.1, hr₁.2.2.2.2, hr₁.2.2.1⟩
      ⟨by intro h; apply hr₂.1; rcases h with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.rot],
       hr₂.2.1, hr₂.2.2.2.1, hr₂.2.2.2.2, hr₂.2.2.1⟩ hne hur₁ hur₂

/-! ### Exact Forced Relations of `u ∈ Bxy` with `r ∈ R, G.Adj u r` -/

/-- `u(Bxy, ~r) ↔ Axy : [0]` (`fork(u; c-z, r, w)`). -/
lemma Claw.Bxy_R_not_adj_Axy {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isAxy w)
    (hur : G.Adj u r) : ¬G.Adj u w := by
  intro huw
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isAxy hw
  have hnrw : ¬G.Adj r w := fun h => K.not_adj_Axy_R ht hw hr h.symm
  exact no_fork_of_tree_le_four ht
    (fun h => hr.1 (Or.inl h.symm)) (fun h => hwK (Or.inl h.symm))
    (fun h => hr.2.2.1 (h ▸ hw.2.1))
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inr h))))
    (fun h => hwK (Or.inr (Or.inr (Or.inr h))))
    hu.1 hur huw K.hcz
    (fun h => hr.2.1 h.symm) (fun h => hw.1 h.symm) hnrw
    hu.2.2.2 hr.2.2.2.2 hw.2.2.2

/-- `u(Bxy, ~r)` forbids `Axz` completely (`[]`)! -/
lemma Claw.Bxy_R_no_Axz {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isAxz w)
    (hur : G.Adj u r) : False := by
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isAxz hw
  have hnrw : ¬G.Adj r w := fun h =>
    K.swapYZ.not_adj_Axy_R ht ⟨hw.1, hw.2.1, hw.2.2.2, hw.2.2.1⟩
      ⟨by intro h'; apply hr.1; rcases h' with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
       hr.2.1, hr.2.2.1, hr.2.2.2.2, hr.2.2.2.1⟩ h.symm
  by_cases huw : G.Adj u w
  · -- `fork(u; w-z, y, r)`
    exact no_fork_of_tree_le_four ht
      (fun h => hwK (Or.inr (Or.inr (Or.inl h))))
      (fun h => by subst h; exact hr.2.2.1 hw.2.1)
      (fun h => hr.1 (Or.inr (Or.inr (Or.inl h.symm))))
      (fun h => huK (Or.inr (Or.inr (Or.inr h))))
      K.hyz_ne (fun h => hr.1 (Or.inr (Or.inr (Or.inr h))))
      huw hu.2.2.1 hur hw.2.2.2
      hw.2.2.1 (fun h => hnrw h.symm) (fun h => hr.2.2.2.1 h.symm)
      hu.2.2.2 K.hnyz hr.2.2.2.2
  · -- `P₅(r - u - c - z - w)`
    have h5 := isP5Free_of_tree_le_four ht r u K.c K.z w
      hur.symm hu.1 K.hcz hw.2.2.2.symm
      hr.2.1 hr.2.2.2.2 hnrw hu.2.2.2 huw (fun h => hw.1 h.symm)
    rcases h5 with h | h | h | h | h | h
    · exact hr.1 (Or.inl h)
    · exact hr.1 (Or.inr (Or.inr (Or.inr h)))
    · exact hr.2.2.1 (h ▸ hw.2.1)
    · exact huK (Or.inr (Or.inr (Or.inr h)))
    · subst h; exact hw.1 hu.1
    · exact hwK (Or.inl h.symm)

/-- `u(Bxy, ~r) ↔ Cx : [1]` (`fork(c; u-r, z, w)`). -/
lemma Claw.Bxy_R_adj_Cx {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isCx w)
    (hur : G.Adj u r) : G.Adj u w := by
  by_contra hnuw
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isCx hw
  have hnrw : ¬G.Adj r w := fun h => K.not_adj_Cx_R ht hw hr h.symm
  exact no_fork_of_tree_le_four ht
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    (fun h => by subst h; exact hw.2.2.1 hu.2.2.1)
    (fun h => hwK (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hr.1 (Or.inl h.symm))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hr.2.1 (h ▸ hw.1))
    hu.1.symm K.hcz hw.1.symm hur
    hu.2.2.2 hnuw (fun h => hw.2.2.2 h.symm)
    (fun h => hr.2.1 h.symm) (fun h => hr.2.2.2.2 h.symm) (fun h => hnrw h.symm)

/-- `u(Bxy, ~r) ↔ Cz : [0]` (`fork(u; w-z, x, y)`). -/
lemma Claw.Bxy_R_not_adj_Cz {u r w : α} (hu : K.isBxy u) (_hr : K.isR r) (hw : K.isCz w)
    (_hur : G.Adj u r) : ¬G.Adj u w := by
  intro huw
  exact K.swapXZ.not_adj_Cx_Byz ht ⟨hw.1, hw.2.2.2, hw.2.2.1, hw.2.1⟩
    ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩ huw.symm

/-- `u(Bxy, ~r) ↔ w(Bxy, ¬~r) : [1]` (`fork(c; u-r, z, w)`). -/
lemma Claw.Bxy_R_adj_Bxy_not_R {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isBxy w)
    (hur : G.Adj u r) (hnwr : ¬G.Adj w r) : G.Adj u w := by
  by_contra hnuw
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isBxy hw
  have huw_ne : u ≠ w := fun h => hnwr (h ▸ hur)
  exact no_fork_of_tree_le_four ht
    (fun h => huK (Or.inr (Or.inr (Or.inr h)))) huw_ne
    (fun h => hwK (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hr.1 (Or.inl h.symm))
    (fun h => hr.1 (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hr.2.1 (h ▸ hw.1))
    hu.1.symm K.hcz hw.1.symm hur
    hu.2.2.2 hnuw (fun h => hw.2.2.2 h.symm)
    (fun h => hr.2.1 h.symm) (fun h => hr.2.2.2.2 h.symm) hnwr

/-- If `u ∈ Bxy` sees `r ∈ R`, then EVERY `w ∈ Bxz` MUST also see `r`! -/
lemma Claw.Bxy_R_forces_Bxz_adj_R {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isBxz w)
    (hur : G.Adj u r) : G.Adj w r := by
  by_contra hnwr
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isBxz hw
  have huw : G.Adj u w := K.adj_Bxy_Bxz ht hu hw
  -- `fork(u; w-z, y, r)`
  exact no_fork_of_tree_le_four ht
    (fun h => hwK (Or.inr (Or.inr (Or.inl h))))
    (fun h => by subst h; exact hr.2.1 hw.1)
    (fun h => hr.1 (Or.inr (Or.inr (Or.inl h.symm))))
    (fun h => huK (Or.inr (Or.inr (Or.inr h))))
    K.hyz_ne (fun h => hr.1 (Or.inr (Or.inr (Or.inr h))))
    huw hu.2.2.1 hur hw.2.2.2
    hw.2.2.1 hnwr (fun h => hr.2.2.2.1 h.symm)
    hu.2.2.2 K.hnyz hr.2.2.2.2

/-- `u(Bxy, ~r) ↔ T : [1]` (`P₅(r - u - c - z - w)`). -/
lemma Claw.Bxy_R_adj_T {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isT w)
    (hur : G.Adj u r) : G.Adj u w := by
  by_contra hnuw
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isT hw
  have hnrw : ¬G.Adj r w := fun h => K.not_adj_T_R ht hw hr h.symm
  have h5 := isP5Free_of_tree_le_four ht r u K.c K.z w
    hur.symm hu.1 K.hcz hw.2.2.2.2.symm
    hr.2.1 hr.2.2.2.2 hnrw hu.2.2.2 hnuw (fun h => hw.2.1 h.symm)
  rcases h5 with h | h | h | h | h | h
  · exact hr.1 (Or.inl h)
  · exact hr.1 (Or.inr (Or.inr (Or.inr h)))
  · exact hr.2.2.1 (h ▸ hw.2.2.1)
  · exact huK (Or.inr (Or.inr (Or.inr h)))
  · exact hw.2.1 (h ▸ hu.1)
  · exact hwK (Or.inl h.symm)

/-- `u(Bxy, ~r) ↔ U : [1]` (`P₅(z - w - x - u - r)`). -/
lemma Claw.Bxy_R_adj_U {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isU w)
    (hur : G.Adj u r) : G.Adj u w := by
  by_contra hnuw
  have huK := K.not_inK_of_isBxy hu
  have hwK := K.not_inK_of_isU hw
  have hnrw : ¬G.Adj r w := fun h => K.not_adj_U_R ht hw hr h.symm
  have h5 := isP5Free_of_tree_le_four ht K.z w K.x u r
    hw.2.2.2.symm hw.2.1 hu.2.1.symm hur
    (fun h => K.hnxz h.symm) (fun h => hu.2.2.2 h.symm) (fun h => hr.2.2.2.2 h.symm)
    (fun h => hnuw h.symm) (fun h => hnrw h.symm) (fun h => hr.2.2.1 h.symm)
  rcases h5 with h | h | h | h | h | h
  · exact K.hxz_ne h.symm
  · exact huK (Or.inr (Or.inr (Or.inr h.symm)))
  · exact hr.1 (Or.inr (Or.inr (Or.inr h.symm)))
  · exact hu.2.2.2 (h ▸ hw.2.2.2)
  · exact hr.2.1 (h ▸ hw.1)
  · exact hr.1 (Or.inr (Or.inl h.symm))

/-! ### Independent-4-Set Classification inside `N[K]` (`R = ∅`) -/

/-- If `R = ∅` and `I` is an independent set of size `≥ 4`, then up to a permutation of the
leaves `(x, y, z)`, there exist `a ∈ Axy` and distinct `b₁, b₂ ∈ Bxy` with `{a, b₁, b₂}`
pairwise non-adjacent. -/
lemma Claw.indep_four_in_NK
    (hRempty : ∀ v : α, ¬K.isR v)
    {I : Finset α} (hind : G.IsIndepSet (I : Set α)) (hI4 : 4 ≤ I.card) :
    ∃ K' : Claw G, ∃ a b₁ b₂ : α,
      K'.isAxy a ∧ K'.isBxy b₁ ∧ K'.isBxy b₂ ∧
      b₁ ≠ b₂ ∧ ¬G.Adj a b₁ ∧ ¬G.Adj a b₂ ∧ ¬G.Adj b₁ b₂ := by
  classical
  -- Step 1: No vertex `w ∈ I` has `K.isT w ∨ K.isU w`.
  have hnoTU : ∀ w ∈ I, ¬(K.isT w ∨ K.isU w) := by
    intro w hw hTU
    have hwx : G.Adj w K.x := hTU.elim (fun h => h.2.2.1) (fun h => h.2.1)
    have hwy : G.Adj w K.y := hTU.elim (fun h => h.2.2.2.1) (fun h => h.2.2.1)
    have hwz : G.Adj w K.z := hTU.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
    let J := I.erase w
    have hJ3 : 3 ≤ J.card := by
      have hJeq : J.card = I.card - 1 := Finset.card_erase_of_mem hw
      omega
    -- Every `v ∈ J` is non-adjacent to `w`, hence cannot lie in `{x,y,z} ∪ Cx ∪ Cy ∪ Cz`
    have hJ_in : ∀ v ∈ J, v = K.c ∨ K.isA v ∨ K.isB v ∨ K.isT v ∨ K.isU v := by
      intro v hv
      have hvI : v ∈ I := Finset.mem_of_mem_erase hv
      have hne : v ≠ w := Finset.ne_of_mem_erase hv
      have hnvw : ¬G.Adj v w := hind hvI hw hne
      rcases K.classify ht v with hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
      · rcases hK with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hnvw hwx.symm).elim
        · exact (hnvw hwy.symm).elim
        · exact (hnvw hwz.symm).elim
      · exact (hRempty v hR).elim
      · exact Or.inr (Or.inl (Or.inl hAxy))
      · exact Or.inr (Or.inl (Or.inr (Or.inl hAxz)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr hAyz)))
      · exact (hnvw (hTU.elim (K.adj_Cx_T ht hCx) (K.adj_Cx_U ht hCx))).elim
      · exact (hnvw (hTU.elim
          (fun h => K.swapXY.adj_Cx_T ht ⟨hCy.1, hCy.2.2.1, hCy.2.1, hCy.2.2.2⟩ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩)
          (fun h => K.swapXY.adj_Cx_U ht ⟨hCy.1, hCy.2.2.1, hCy.2.1, hCy.2.2.2⟩ ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩))).elim
      · exact (hnvw (hTU.elim
          (fun h => K.swapXZ.adj_Cx_T ht ⟨hCz.1, hCz.2.2.2, hCz.2.2.1, hCz.2.1⟩ ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.2.1, h.2.2.1⟩)
          (fun h => K.swapXZ.adj_Cx_U ht ⟨hCz.1, hCz.2.2.2, hCz.2.2.1, hCz.2.1⟩ ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩))).elim
      · exact Or.inr (Or.inr (Or.inl (Or.inl hBxy)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hBxz))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hByz))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hU)))
    -- By K_{1,4} at x, y, z, at most 2 vertices of J can be adjacent to each of x, y, z!
    have hnb_le : ∀ leaf ∈ ({K.x, K.y, K.z} : Finset α),
        (J.filter (fun v => G.Adj v leaf)).card ≤ 2 := by
      intro leaf hleaf
      have hwl : G.Adj leaf w := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hleaf
        rcases hleaf with rfl | rfl | rfl
        · exact hwx.symm
        · exact hwy.symm
        · exact hwz.symm
      let F := insert w (J.filter (fun v => G.Adj v leaf))
      have hwF : w ∉ J.filter (fun v => G.Adj v leaf) := by simp [J]
      have hFsub : F ⊆ I := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hw
        · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hu').1
      have hle := card_add_one_le_largestInducedTreeSize_of_star leaf F (by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hwl
        · exact (Finset.mem_filter.mp hu').2.symm)
        (hind.mono (by exact_mod_cast hFsub))
      rw [Finset.card_insert_of_notMem hwF] at hle
      omega
    -- Double-count incidences between J and {x, y, z}:
    -- Every v ∈ J has ≥ 2 neighbors in {x, y, z}, and 3 if v ∈ {c} ∪ T ∪ U!
    let deg3 (v : α) : ℕ :=
      (if G.Adj v K.x then 1 else 0) + (if G.Adj v K.y then 1 else 0) + (if G.Adj v K.z then 1 else 0)
    have hsum_le : ∑ v ∈ J, deg3 v ≤ 6 := by
      have h1 : ∑ v ∈ J, (if G.Adj v K.x then 1 else 0) ≤ 2 := by
        simpa [Finset.sum_boole] using hnb_le K.x (by simp)
      have h2 : ∑ v ∈ J, (if G.Adj v K.y then 1 else 0) ≤ 2 := by
        simpa [Finset.sum_boole] using hnb_le K.y (by simp)
      have h3 : ∑ v ∈ J, (if G.Adj v K.z then 1 else 0) ≤ 2 := by
        simpa [Finset.sum_boole] using hnb_le K.z (by simp)
      calc ∑ v ∈ J, deg3 v
          = (∑ v ∈ J, if G.Adj v K.x then 1 else 0) +
            (∑ v ∈ J, if G.Adj v K.y then 1 else 0) +
            (∑ v ∈ J, if G.Adj v K.z then 1 else 0) := by
              simp only [deg3, Finset.sum_add_distrib]
        _ ≤ 2 + 2 + 2 := by omega
        _ = 6 := rfl
    have hdeg_ge2 : ∀ v ∈ J, 2 ≤ deg3 v := by
      intro v hv
      rcases hJ_in v hv with rfl | hA | hB | hT | hU
      · simp [deg3, K.hcx, K.hcy, K.hcz]
      · rcases hA with h | h | h <;> simp [deg3, h.2.1, h.2.2.1, h.2.2.2]
      · rcases hB with h | h | h <;> simp [deg3, h.2.1, h.2.2.1, h.2.2.2]
      · simp [deg3, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2]
      · simp [deg3, hU.2.1, hU.2.2.1, hU.2.2.2]
    have hJcard3 : J.card = 3 := by
      have hge : 2 * J.card ≤ ∑ v ∈ J, deg3 v := by
        calc 2 * J.card = ∑ _v ∈ J, 2 := by simp [mul_comm]
          _ ≤ ∑ v ∈ J, deg3 v := Finset.sum_le_sum hdeg_ge2
      omega
    -- No vertex in J can have deg3 = 3 (else sum ≥ 3 + 2 + 2 = 7 > 6)!
    have hdeg_eq2 : ∀ v ∈ J, deg3 v = 2 := by
      intro v hv
      have h2 := hdeg_ge2 v hv
      have hrest : 2 * (J.erase v).card ≤ ∑ u ∈ J.erase v, deg3 u := by
        calc 2 * (J.erase v).card = ∑ _u ∈ J.erase v, 2 := by simp [mul_comm]
          _ ≤ ∑ u ∈ J.erase v, deg3 u := Finset.sum_le_sum (fun u hu => hdeg_ge2 u (Finset.mem_of_mem_erase hu))
      have hsum_split : ∑ u ∈ J, deg3 u = deg3 v + ∑ u ∈ J.erase v, deg3 u :=
        (Finset.add_sum_erase J deg3 hv).symm
      have herase_card : (J.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv]; omega
      omega
    -- Therefore EVERY v ∈ J lies in A ∪ B!
    have hJ_AB : ∀ v ∈ J, K.isA v ∨ K.isB v := by
      intro v hv
      have hd2 := hdeg_eq2 v hv
      rcases hJ_in v hv with rfl | hA | hB | hT | hU
      · simp [deg3, K.hcx, K.hcy, K.hcz] at hd2
      · exact Or.inl hA
      · exact Or.inr hB
      · simp [deg3, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2] at hd2
      · simp [deg3, hU.2.1, hU.2.2.1, hU.2.2.2] at hd2
    -- Since A is a clique, |J ∩ A| ≤ 1, so |J ∩ B| ≥ 2!
    let JA := J.filter (fun v => K.isA v)
    let JB := J.filter (fun v => K.isB v)
    have hJA_le : JA.card ≤ 1 := by
      by_contra hgt
      have h2 : 1 < JA.card := by omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp h2
      have h1 := Finset.mem_filter.mp ha₁
      have h2' := Finset.mem_filter.mp ha₂
      exact hind (Finset.mem_of_mem_erase h1.1) (Finset.mem_of_mem_erase h2'.1) hne
        (K.adj_A_A ht h1.2 h2'.2 hne)
    have hJ_sub : J ⊆ JA ∪ JB := by
      intro v hv
      rcases hJ_AB v hv with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hB⟩)
    have hJB_ge2 : 2 ≤ JB.card := by
      have := Finset.card_le_card hJ_sub
      have := Finset.card_union_le JA JB
      omega
    -- All vertices of JB must lie in ONE B-bucket (since distinct B-buckets are complete-joined!),
    -- and α(B_ij) ≤ 2, so JB.card = 2 and JA.card = 1!
    obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < JB.card)
    have hb₁' := Finset.mem_filter.mp hb₁
    have hb₂' := Finset.mem_filter.mp hb₂
    have hn12 : ¬G.Adj b₁ b₂ :=
      hind (Finset.mem_of_mem_erase hb₁'.1) (Finset.mem_of_mem_erase hb₂'.1) hbne
    -- Pick the 3rd vertex `u` of J (outside {b₁, b₂}); since JB has size ≤ 2, u ∈ JA!
    have hJ_sub_not : ∃ u ∈ J, u ≠ b₁ ∧ u ≠ b₂ := by
      by_contra hno
      push Not at hno
      have hsub : J ⊆ {b₁, b₂} := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : u = b₁
        · exact Or.inl h1
        · exact Or.inr (hno u hu h1)
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := b₁) (b := b₂)
      omega
    obtain ⟨u, huJ, hub₁, hub₂⟩ := hJ_sub_not
    have hnu1 : ¬G.Adj u b₁ := hind (Finset.mem_of_mem_erase huJ) (Finset.mem_of_mem_erase hb₁'.1) hub₁
    -- Clean direct 3-way split on `hb₁'.2 : K.isB b₁`!
    rcases hb₁'.2 with h1xy | h1xz | h1yz
    · -- b₁ ∈ Bxy => b₂ ∈ Bxy (since Bxy ↔ Bxz, Byz are [1])!
      have h2xy : K.isBxy b₂ := by
        rcases hb₂'.2 with h | h | h
        · exact h
        · exact (hn12 (K.adj_Bxy_Bxz ht h1xy h)).elim
        · exact (hn12 (K.swapXY.adj_Bxy_Bxz ht ⟨h1xy.1, h1xy.2.2.1, h1xy.2.1, h1xy.2.2.2⟩
            ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩)).elim
      -- Now u ∈ A ∪ B is non-adj to b₁ ∈ Bxy and b₂ ∈ Bxy!
      have hux : G.Adj u K.x := by
        rcases hJ_AB u huJ with hA | hB
        · rcases hA with h | h | h
          · exact h.2.1
          · exact (hnu1 (K.swapYZ.adj_Axy_Bxz ht ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
              ⟨h1xy.1, h1xy.2.1, h1xy.2.2.2, h1xy.2.2.1⟩)).elim
          · exact (hnu1 (K.rot.adj_Axy_Bxz ht ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
              ⟨h1xy.1, h1xy.2.2.1, h1xy.2.2.2, h1xy.2.1⟩)).elim
        · rcases hB with h | h | h
          · exact h.2.1
          · exact (hnu1 (K.adj_Bxy_Bxz ht h1xy h).symm).elim
          · exact (hnu1 (K.swapXY.adj_Bxy_Bxz ht ⟨h1xy.1, h1xy.2.2.1, h1xy.2.1, h1xy.2.2.2⟩
              ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩).symm).elim
      -- Now {u, b₁, b₂} ⊆ J.filter (Adj · K.x), contradicting hnb_le K.x ≤ 2!
      have hsub : ({u, b₁, b₂} : Finset α) ⊆ J.filter (fun v => G.Adj v K.x) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huJ, hux⟩
        · exact Finset.mem_filter.mpr ⟨hb₁'.1, h1xy.2.1⟩
        · exact Finset.mem_filter.mpr ⟨hb₂'.1, h2xy.2.1⟩
      have hcard3 : ({u, b₁, b₂} : Finset α).card = 3 := by simp [hub₁, hub₂, hbne]
      have := Finset.card_le_card hsub
      have := hnb_le K.x (by simp)
      omega
    · -- b₁ ∈ Bxz => b₂ ∈ Bxz and u sees x!
      have h2xz : K.isBxz b₂ := by
        rcases hb₂'.2 with h | h | h
        · exact (hn12 (K.adj_Bxy_Bxz ht h h1xz).symm).elim
        · exact h
        · exact (hn12 (K.swapXZ.adj_Bxy_Bxz ht ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩
            ⟨h1xz.1, h1xz.2.2.2, h1xz.2.2.1, h1xz.2.1⟩).symm).elim
      have hux : G.Adj u K.x := by
        rcases hJ_AB u huJ with hA | hB
        · rcases hA with h | h | h
          · exact h.2.1
          · exact h.2.1
          · exact (hnu1 (K.swapXZ.adj_Axy_Bxz ht ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩
              ⟨h1xz.1, h1xz.2.2.2, h1xz.2.2.1, h1xz.2.1⟩)).elim
        · rcases hB with h | h | h
          · exact h.2.1
          · exact h.2.1
          · exact (hnu1 (K.swapXZ.adj_Bxy_Bxz ht ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩
              ⟨h1xz.1, h1xz.2.2.2, h1xz.2.2.1, h1xz.2.1⟩)).elim
      have hsub : ({u, b₁, b₂} : Finset α) ⊆ J.filter (fun v => G.Adj v K.x) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huJ, hux⟩
        · exact Finset.mem_filter.mpr ⟨hb₁'.1, h1xz.2.1⟩
        · exact Finset.mem_filter.mpr ⟨hb₂'.1, h2xz.2.1⟩
      have hcard3 : ({u, b₁, b₂} : Finset α).card = 3 := by simp [hub₁, hub₂, hbne]
      have := Finset.card_le_card hsub
      have := hnb_le K.x (by simp)
      omega
    · -- b₁ ∈ Byz => b₂ ∈ Byz and u sees y!
      have h2yz : K.isByz b₂ := by
        rcases hb₂'.2 with h | h | h
        · exact (hn12 (K.swapXY.adj_Bxy_Bxz ht ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
            ⟨h1yz.1, h1yz.2.2.1, h1yz.2.1, h1yz.2.2.2⟩).symm).elim
        · exact (hn12 (K.swapXZ.adj_Bxy_Bxz ht ⟨h1yz.1, h1yz.2.2.2, h1yz.2.2.1, h1yz.2.1⟩
            ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩)).elim
        · exact h
      have huy : G.Adj u K.y := by
        rcases hJ_AB u huJ with hA | hB
        · rcases hA with h | h | h
          · exact h.2.2.1
          · exact (hnu1 (K.swapYZ.swapXY.adj_Axy_Bxz ht ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩
              ⟨h1yz.1, h1yz.2.2.2, h1yz.2.1, h1yz.2.2.1⟩)).elim
          · exact h.2.2.1
        · rcases hB with h | h | h
          · exact h.2.2.1
          · exact (hnu1 (K.swapXZ.adj_Bxy_Bxz ht ⟨h1yz.1, h1yz.2.2.2, h1yz.2.2.1, h1yz.2.1⟩
              ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩).symm).elim
          · exact h.2.2.1
      have hsub : ({u, b₁, b₂} : Finset α) ⊆ J.filter (fun v => G.Adj v K.y) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huJ, huy⟩
        · exact Finset.mem_filter.mpr ⟨hb₁'.1, h1yz.2.2.1⟩
        · exact Finset.mem_filter.mpr ⟨hb₂'.1, h2yz.2.2.1⟩
      have hcard3 : ({u, b₁, b₂} : Finset α).card = 3 := by simp [hub₁, hub₂, hbne]
      have := Finset.card_le_card hsub
      have := hnb_le K.y (by simp)
      omega
  -- Step 2: `K.c ∉ I` (otherwise `I.erase K.c ⊆ A`, a clique of size ≤ 1, contradicting `I.card ≥ 4`!).
  have hncI : K.c ∉ I := by
    intro hcI
    have hsubA : ∀ v ∈ I.erase K.c, K.isA v := by
      intro v hv
      have hvI := Finset.mem_of_mem_erase hv
      have hne := Finset.ne_of_mem_erase hv
      have hncv : ¬G.Adj v K.c := hind hvI hcI hne
      rcases K.classify ht v with hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
      · rcases hK with rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact (hncv K.hcx.symm).elim
        · exact (hncv K.hcy.symm).elim
        · exact (hncv K.hcz.symm).elim
      · exact (hRempty v hR).elim
      · exact Or.inl hAxy
      · exact Or.inr (Or.inl hAxz)
      · exact Or.inr (Or.inr hAyz)
      · exact (hncv hCx.1).elim
      · exact (hncv hCy.1).elim
      · exact (hncv hCz.1).elim
      · exact (hncv hBxy.1).elim
      · exact (hncv hBxz.1).elim
      · exact (hncv hByz.1).elim
      · exact (hnoTU v hvI (Or.inl hT)).elim
      · exact (hnoTU v hvI (Or.inr hU)).elim
    have hcard_ge2 : 1 < (I.erase K.c).card := by
      rw [Finset.card_erase_of_mem hcI]; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hcard_ge2
    exact hind (Finset.mem_of_mem_erase ha₁) (Finset.mem_of_mem_erase ha₂) hne
      (K.adj_A_A ht (hsubA a₁ ha₁) (hsubA a₂ ha₂) hne)
  -- Step 3: Every `v ∈ I` is EITHER in `A` OR adjacent to `K.c`!
  -- By K_{1,4} at `K.c`, `|I ∩ N(c)| ≤ 3`, so `I ∩ A` MUST be nonempty!
  let IA := I.filter (fun v => K.isA v)
  let INc := I.filter (fun v => G.Adj v K.c)
  have hI_cov : I ⊆ IA ∪ INc := by
    intro v hv
    rcases K.classify ht v with hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
    · rcases hK with rfl | rfl | rfl | rfl
      · exact (hncI hv).elim
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, K.hcx.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, K.hcy.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, K.hcz.symm⟩)
    · exact (hRempty v hR).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Or.inl hAxy⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Or.inr (Or.inl hAxz)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Or.inr (Or.inr hAyz)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hCx.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hCy.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hCz.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hBxy.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hBxz.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hByz.1⟩)
    · exact (hnoTU v hv (Or.inl hT)).elim
    · exact (hnoTU v hv (Or.inr hU)).elim
  have hINc_le3 : INc.card ≤ 3 := by
    have hle := card_add_one_le_largestInducedTreeSize_of_star K.c INc
      (fun v hv => (Finset.mem_filter.mp hv).2.symm)
      (hind.mono (by intro v hv; exact (Finset.mem_filter.mp hv).1))
    omega
  have hIA_ne : IA.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := Finset.card_le_card hI_cov
    rw [h, Finset.empty_union] at h1
    omega
  obtain ⟨a, haIA⟩ := hIA_ne
  have haI : a ∈ I := (Finset.mem_filter.mp haIA).1
  have haA : K.isA a := (Finset.mem_filter.mp haIA).2
  -- WLOG permute K to K' so that `K'.isAxy a`!
  have hperm : ∃ K' : Claw G, K'.isAxy a ∧ (∀ v : α, ¬K'.isR v) ∧
      K'.c = K.c ∧ (∀ v : α, (K'.isT v ∨ K'.isU v) → (K.isT v ∨ K.isU v)) := by
    rcases haA with h | h | h
    · exact ⟨K, h, hRempty, rfl, fun _ htu => htu⟩
    · refine ⟨K.swapYZ, ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩, fun v hv => hRempty v ?_, rfl, fun v htu => ?_⟩
      · exact ⟨by intro h'; apply hv.1; rcases h' with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.swapYZ],
          hv.2.1, hv.2.2.1, hv.2.2.2.2, hv.2.2.2.1⟩
      · rcases htu with hT | hU
        · exact Or.inl ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.2, hT.2.2.2.1⟩
        · exact Or.inr ⟨hU.1, hU.2.1, hU.2.2.2, hU.2.2.1⟩
    · refine ⟨K.rot, ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩, fun v hv => hRempty v ?_, rfl, fun v htu => ?_⟩
      · exact ⟨by intro h'; apply hv.1; rcases h' with rfl | rfl | rfl | rfl <;> simp [Claw.inK, Claw.rot],
          hv.2.1, hv.2.2.2.2, hv.2.2.1, hv.2.2.2.1⟩
      · rcases htu with hT | hU
        · exact Or.inl ⟨hT.1, hT.2.1, hT.2.2.2.2, hT.2.2.1, hT.2.2.2.1⟩
        · exact Or.inr ⟨hU.1, hU.2.2.2, hU.2.1, hU.2.2.1⟩
  obtain ⟨K', ha_xy, hRempty', hK'c, hK'TU⟩ := hperm
  let J' := I.erase a
  let JLz := J'.filter (fun v => v = K'.z ∨ K'.isCz v)
  let JBxy := J'.filter (fun v => K'.isBxy v)
  have hJ'sub : J' ⊆ JLz ∪ JBxy := by
    intro v hv
    have hvI := Finset.mem_of_mem_erase hv
    have hne := Finset.ne_of_mem_erase hv
    have hnav : ¬G.Adj a v := hind haI hvI hne.symm
    rcases K'.classify ht v with hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
    · rcases hK with rfl | rfl | rfl | rfl
      · exact (hncI (hK'c ▸ hvI)).elim
      · exact (hnav ha_xy.2.1).elim
      · exact (hnav ha_xy.2.2.1).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Or.inl rfl⟩)
    · exact (hRempty' v hR).elim
    · exact (hnav (K'.adj_Axy_Axy ht ha_xy hAxy hne.symm)).elim
    · exact (hnav (K'.adj_Axy_Axz ht ha_xy hAxz)).elim
    · exact (hnav (K'.adj_A_A ht (Or.inl ha_xy) (Or.inr (Or.inr hAyz)) hne.symm)).elim
    · exact (hnav (K'.adj_Axy_Cx ht ha_xy hCx)).elim
    · exact (hnav (K'.swapXY.adj_Axy_Cx ht ⟨ha_xy.1, ha_xy.2.2.1, ha_xy.2.1, ha_xy.2.2.2⟩
        ⟨hCy.1, hCy.2.2.1, hCy.2.1, hCy.2.2.2⟩)).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Or.inr hCz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hBxy⟩)
    · exact (hnav (K'.adj_Axy_Bxz ht ha_xy hBxz)).elim
    · exact (hnav (K'.swapXY.adj_Axy_Bxz ht ⟨ha_xy.1, ha_xy.2.2.1, ha_xy.2.1, ha_xy.2.2.2⟩
        ⟨hByz.1, hByz.2.2.1, hByz.2.1, hByz.2.2.2⟩)).elim
    · exact (hnoTU v hvI (hK'TU v (Or.inl hT))).elim
    · exact (hnoTU v hvI (hK'TU v (Or.inr hU))).elim
  have hJLz_le1 : JLz.card ≤ 1 := by
    by_contra hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < JLz.card)
    have h1 := Finset.mem_filter.mp hu₁
    have h2 := Finset.mem_filter.mp hu₂
    have hadj : G.Adj u₁ u₂ := by
      rcases h1.2 with rfl | h1c <;> rcases h2.2 with rfl | h2c
      · exact (hne rfl).elim
      · exact h2c.2.2.2.symm
      · exact h1c.2.2.2
      · exact K'.swapXZ.adj_Cx_Cx ht ⟨h1c.1, h1c.2.2.2, h1c.2.2.1, h1c.2.1⟩
          ⟨h2c.1, h2c.2.2.2, h2c.2.2.1, h2c.2.1⟩ hne
    exact hind (Finset.mem_of_mem_erase h1.1) (Finset.mem_of_mem_erase h2.1) hne hadj
  have hJBxy_ge2 : 2 ≤ JBxy.card := by
    have hJ'eq : J'.card = I.card - 1 := Finset.card_erase_of_mem haI
    have hJ'3 : 3 ≤ J'.card := by omega
    have := Finset.card_le_card hJ'sub
    have := Finset.card_union_le JLz JBxy
    omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < JBxy.card)
  have hb₁' := Finset.mem_filter.mp hb₁
  have hb₂' := Finset.mem_filter.mp hb₂
  exact ⟨K', a, b₁, b₂, ha_xy, hb₁'.2, hb₂'.2, hbne,
    hind haI (Finset.mem_of_mem_erase hb₁'.1) (Finset.ne_of_mem_erase hb₁'.1).symm,
    hind haI (Finset.mem_of_mem_erase hb₂'.1) (Finset.ne_of_mem_erase hb₂'.1).symm,
    hind (Finset.mem_of_mem_erase hb₁'.1) (Finset.mem_of_mem_erase hb₂'.1) hbne⟩

/-! ### Subcase B2: Structural Consequences of Independent `{a ∈ Axy, b₁, b₂ ∈ Bxy}` -/

section SubcaseB2

variable {a b₁ b₂ : α}
variable (ha : K.isAxy a) (hb₁ : K.isBxy b₁) (hb₂ : K.isBxy b₂)
variable (hbne : b₁ ≠ b₂) (hnab₁ : ¬G.Adj a b₁) (hnab₂ : ¬G.Adj a b₂) (hnb₁₂ : ¬G.Adj b₁ b₂)
include ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂

lemma Claw.B2_no_Axz {w : α} (hw : K.isAxz w) : False := by
  have haK := K.not_inK_of_isAxy ha
  have hwK := K.not_inK_of_isAxz hw
  have hb₁K := K.not_inK_of_isBxy hb₁
  have hb₂K := K.not_inK_of_isBxy hb₂
  have haw : G.Adj a w := K.adj_Axy_Axz ht ha hw
  by_cases hwb₁ : G.Adj w b₁
  · by_cases hwb₂ : G.Adj w b₂
    · -- `K_{1,4}(w; z, a, b₁, b₂)`
      exact no_k14_of_tree_le_four ht
        (fun h => haK (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => hb₁K (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => hb₂K (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => hnab₁ (by subst h; exact (ha.1 hb₁.1).elim))
        (fun h => hnab₂ (by subst h; exact (ha.1 hb₂.1).elim))
        hbne
        hw.2.2.2 haw.symm hwb₁ hwb₂
        (fun h => ha.2.2.2 h.symm) (fun h => hb₁.2.2.2 h.symm) (fun h => hb₂.2.2.2 h.symm)
        hnab₁ hnab₂ hnb₁₂
    · -- `P₅(a - w - z - c - b₂)`
      have h5 := isP5Free_of_tree_le_four ht a w K.z K.c b₂
        haw hw.2.2.2 K.hcz.symm hb₂.1.symm
        ha.2.2.2 ha.1 hnab₂ (fun h => hw.1 h) hwb₂ (fun h => hb₂.2.2.2 h.symm)
      rcases h5 with h | h | h | h | h | h
      · exact haK (Or.inr (Or.inr (Or.inr h)))
      · exact haK (Or.inl h)
      · subst h; exact ha.1 hb₂.1
      · exact hwK (Or.inl h)
      · exact hw.1 (h ▸ hb₂.1)
      · exact hb₂K (Or.inr (Or.inr (Or.inr h.symm)))
  · -- `P₅(a - w - z - c - b₁)`
    have h5 := isP5Free_of_tree_le_four ht a w K.z K.c b₁
      haw hw.2.2.2 K.hcz.symm hb₁.1.symm
      ha.2.2.2 ha.1 hnab₁ (fun h => hw.1 h) hwb₁ (fun h => hb₁.2.2.2 h.symm)
    rcases h5 with h | h | h | h | h | h
    · exact haK (Or.inr (Or.inr (Or.inr h)))
    · exact haK (Or.inl h)
    · subst h; exact ha.1 hb₁.1
    · exact hwK (Or.inl h)
    · exact hw.1 (h ▸ hb₁.1)
    · exact hb₁K (Or.inr (Or.inr (Or.inr h.symm)))

lemma Claw.B2_no_Bxz {w : α} (hw : K.isBxz w) : False := by
  have haK := K.not_inK_of_isAxy ha
  have hb₁K := K.not_inK_of_isBxy hb₁
  have hb₂K := K.not_inK_of_isBxy hb₂
  have haw : G.Adj a w := K.adj_Axy_Bxz ht ha hw
  have hwb₁ : G.Adj w b₁ := (K.adj_Bxy_Bxz ht hb₁ hw).symm
  have hwb₂ : G.Adj w b₂ := (K.adj_Bxy_Bxz ht hb₂ hw).symm
  exact no_k14_of_tree_le_four ht
    (fun h => haK (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hb₁K (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => hb₂K (Or.inr (Or.inr (Or.inr h.symm))))
    (fun h => by subst h; exact ha.1 hb₁.1)
    (fun h => by subst h; exact ha.1 hb₂.1)
    hbne
    hw.2.2.2 haw.symm hwb₁ hwb₂
    (fun h => ha.2.2.2 h.symm) (fun h => hb₁.2.2.2 h.symm) (fun h => hb₂.2.2.2 h.symm)
    hnab₁ hnab₂ hnb₁₂

omit hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂ in
lemma Claw.B2_Cx_not_adj_Cz {cx cz : α} (hcx : K.isCx cx) (hcz : K.isCz cz) :
    ¬G.Adj cx cz := by
  intro hadj
  have haK := K.not_inK_of_isAxy ha
  have hcxK := K.not_inK_of_isCx hcx
  have hczK := K.not_inK_of_isCz hcz
  have hacx : G.Adj a cx := K.adj_Axy_Cx ht ha hcx
  have hnacz : ¬G.Adj a cz := K.not_adj_Axy_Cz ht ha hcz
  -- `P₅(y - a - cx - cz - z)`
  have h5 := isP5Free_of_tree_le_four ht K.y a cx cz K.z
    ha.2.2.1.symm hacx hadj hcz.2.2.2
    (fun h => hcx.2.2.1 h.symm) (fun h => hcz.2.2.1 h.symm) K.hnyz
    hnacz ha.2.2.2 hcx.2.2.2
  rcases h5 with h | h | h | h | h | h
  · exact hcxK (Or.inr (Or.inr (Or.inl h.symm)))
  · exact hczK (Or.inr (Or.inr (Or.inl h.symm)))
  · exact K.hyz_ne h
  · exact ha.2.2.2 (h ▸ hcz.2.2.2)
  · exact haK (Or.inr (Or.inr (Or.inr h)))
  · exact hcxK (Or.inr (Or.inr (Or.inr h)))

lemma Claw.B2_T_pattern {t : α} (htv : K.isT t) :
    ¬G.Adj t a ∧ G.Adj t b₁ ∧ G.Adj t b₂ := by
  have haK := K.not_inK_of_isAxy ha
  have hb₁K := K.not_inK_of_isBxy hb₁
  have hb₂K := K.not_inK_of_isBxy hb₂
  have htK := K.not_inK_of_isT htv
  have htb₁ : G.Adj t b₁ := by
    by_contra hntb₁
    -- Wait: if `¬t ~ a`, `fork(x; t-z, a, b₁)`! If `t ~ a`, `P₅(a - t - z - c - b₁)`!
    by_cases hta : G.Adj t a
    · have h5 := isP5Free_of_tree_le_four ht a t K.z K.c b₁
        hta.symm htv.2.2.2.2 K.hcz.symm hb₁.1.symm
        ha.2.2.2 ha.1 hnab₁ htv.2.1 hntb₁ (fun h => hb₁.2.2.2 h.symm)
      rcases h5 with h | h | h | h | h | h
      · exact haK (Or.inr (Or.inr (Or.inr h)))
      · exact haK (Or.inl h)
      · subst h; exact ha.1 hb₁.1
      · exact htK (Or.inl h)
      · exact htv.2.1 (h ▸ hb₁.1)
      · exact hb₁K (Or.inr (Or.inr (Or.inr h.symm)))
    · exact no_fork_of_tree_le_four ht
        (fun h => by subst h; exact ha.2.2.2 htv.2.2.2.2)
        (fun h => by subst h; exact hb₁.2.2.2 htv.2.2.2.2)
        (fun h => by subst h; exact ha.1 hb₁.1)
        K.hxz_ne (fun h => haK (Or.inr (Or.inr (Or.inr h))))
        (fun h => hb₁K (Or.inr (Or.inr (Or.inr h))))
        htv.2.2.1.symm ha.2.1.symm hb₁.2.1.symm htv.2.2.2.2
        hta hntb₁ hnab₁ K.hnxz ha.2.2.2 hb₁.2.2.2
  have htb₂ : G.Adj t b₂ := by
    by_contra hntb₂
    by_cases hta : G.Adj t a
    · have h5 := isP5Free_of_tree_le_four ht a t K.z K.c b₂
        hta.symm htv.2.2.2.2 K.hcz.symm hb₂.1.symm
        ha.2.2.2 ha.1 hnab₂ htv.2.1 hntb₂ (fun h => hb₂.2.2.2 h.symm)
      rcases h5 with h | h | h | h | h | h
      · exact haK (Or.inr (Or.inr (Or.inr h)))
      · exact haK (Or.inl h)
      · subst h; exact ha.1 hb₂.1
      · exact htK (Or.inl h)
      · exact htv.2.1 (h ▸ hb₂.1)
      · exact hb₂K (Or.inr (Or.inr (Or.inr h.symm)))
    · exact no_fork_of_tree_le_four ht
        (fun h => by subst h; exact ha.2.2.2 htv.2.2.2.2)
        (fun h => by subst h; exact hb₂.2.2.2 htv.2.2.2.2)
        (fun h => by subst h; exact ha.1 hb₂.1)
        K.hxz_ne (fun h => haK (Or.inr (Or.inr (Or.inr h))))
        (fun h => hb₂K (Or.inr (Or.inr (Or.inr h))))
        htv.2.2.1.symm ha.2.1.symm hb₂.2.1.symm htv.2.2.2.2
        hta hntb₂ hnab₂ K.hnxz ha.2.2.2 hb₂.2.2.2
  have hnta : ¬G.Adj t a := by
    intro hta
    -- `K_{1,4}(t; z, a, b₁, b₂)`!
    exact no_k14_of_tree_le_four ht
      (fun h => haK (Or.inr (Or.inr (Or.inr h.symm))))
      (fun h => hb₁K (Or.inr (Or.inr (Or.inr h.symm))))
      (fun h => hb₂K (Or.inr (Or.inr (Or.inr h.symm))))
      (fun h => by subst h; exact ha.1 hb₁.1)
      (fun h => by subst h; exact ha.1 hb₂.1)
      hbne
      htv.2.2.2.2 hta htb₁ htb₂
      (fun h => ha.2.2.2 h.symm) (fun h => hb₁.2.2.2 h.symm) (fun h => hb₂.2.2.2 h.symm)
      hnab₁ hnab₂ hnb₁₂
  exact ⟨hnta, htb₁, htb₂⟩

lemma Claw.B2_U_pattern {u : α} (hu : K.isU u) :
    (¬G.Adj u a ∧ G.Adj u b₁ ∧ G.Adj u b₂) ∨
    (G.Adj u a ∧ ¬G.Adj u b₁ ∧ G.Adj u b₂) ∨
    (G.Adj u a ∧ G.Adj u b₁ ∧ ¬G.Adj u b₂) := by
  have haK := K.not_inK_of_isAxy ha
  have hb₁K := K.not_inK_of_isBxy hb₁
  have hb₂K := K.not_inK_of_isBxy hb₂
  by_cases hua : G.Adj u a <;> by_cases hub₁ : G.Adj u b₁ <;> by_cases hub₂ : G.Adj u b₂
  · -- (1,1,1) => K_{1,4}(u; z, a, b₁, b₂)
    exact (no_k14_of_tree_le_four ht
      (fun h => haK (Or.inr (Or.inr (Or.inr h.symm))))
      (fun h => hb₁K (Or.inr (Or.inr (Or.inr h.symm))))
      (fun h => hb₂K (Or.inr (Or.inr (Or.inr h.symm))))
      (fun h => by subst h; exact ha.1 hb₁.1)
      (fun h => by subst h; exact ha.1 hb₂.1)
      hbne
      hu.2.2.2 hua hub₁ hub₂
      (fun h => ha.2.2.2 h.symm) (fun h => hb₁.2.2.2 h.symm) (fun h => hb₂.2.2.2 h.symm)
      hnab₁ hnab₂ hnb₁₂).elim
  · exact Or.inr (Or.inr ⟨hua, hub₁, hub₂⟩)
  · exact Or.inr (Or.inl ⟨hua, hub₁, hub₂⟩)
  · -- (1,0,0) => fork(c; u-a, b₁, b₂)
    exact (no_fork_of_tree_le_four ht
      (fun h => by subst h; exact hb₁.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact hb₂.2.2.2 hu.2.2.2)
      hbne
      (fun h => haK (Or.inl h.symm))
      (fun h => by subst h; exact ha.1 hb₁.1)
      (fun h => by subst h; exact ha.1 hb₂.1)
      hu.1.symm hb₁.1.symm hb₂.1.symm hua
      hub₁ hub₂ hnb₁₂
      (fun h => ha.1 h.symm) (fun h => hnab₁ h.symm) (fun h => hnab₂ h.symm)).elim
  · exact Or.inl ⟨hua, hub₁, hub₂⟩
  · -- (0,1,0) => fork(x; u-z, a, b₂)
    exact (no_fork_of_tree_le_four ht
      (fun h => by subst h; exact ha.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact hb₂.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact ha.1 hb₂.1)
      K.hxz_ne (fun h => haK (Or.inr (Or.inr (Or.inr h))))
      (fun h => hb₂K (Or.inr (Or.inr (Or.inr h))))
      hu.2.1.symm ha.2.1.symm hb₂.2.1.symm hu.2.2.2
      hua hub₂ hnab₂ K.hnxz ha.2.2.2 hb₂.2.2.2).elim
  · -- (0,0,1) => fork(x; u-z, a, b₁)
    exact (no_fork_of_tree_le_four ht
      (fun h => by subst h; exact ha.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact hb₁.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact ha.1 hb₁.1)
      K.hxz_ne (fun h => haK (Or.inr (Or.inr (Or.inr h))))
      (fun h => hb₁K (Or.inr (Or.inr (Or.inr h))))
      hu.2.1.symm ha.2.1.symm hb₁.2.1.symm hu.2.2.2
      hua hub₁ hnab₁ K.hnxz ha.2.2.2 hb₁.2.2.2).elim
  · -- (0,0,0) => fork(x; u-z, a, b₁)
    exact (no_fork_of_tree_le_four ht
      (fun h => by subst h; exact ha.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact hb₁.2.2.2 hu.2.2.2)
      (fun h => by subst h; exact ha.1 hb₁.1)
      K.hxz_ne (fun h => haK (Or.inr (Or.inr (Or.inr h))))
      (fun h => hb₁K (Or.inr (Or.inr (Or.inr h))))
      hu.2.1.symm ha.2.1.symm hb₁.2.1.symm hu.2.2.2
      hua hub₁ hnab₁ K.hnxz ha.2.2.2 hb₁.2.2.2).elim

/-- In Subcase B2, every independent set inside `T ∪ U` has size `≤ 2`! -/
lemma Claw.B2_alpha_le_two_TU {I : Finset α}
    (hI : ∀ s ∈ I, K.isT s ∨ K.isU s)
    (hind : G.IsIndepSet (I : Set α)) : I.card ≤ 2 := by
  -- Every vertex `s ∈ T ∪ U` misses EXACTLY ONE of `{a, b₁, b₂}` and sees the other two!
  -- And if `s₁` misses `p` while `s₂` misses `q ≠ p`, then `s₁ ~ s₂`!
  -- (Proof: `P₅(q - s₁ - z - s₂ - p)`! Check: `q` and `p` both miss `z`, `s₁` and `s₂` both see `z`,
  --  `s₁` sees `q` and misses `p`, `s₂` sees `p` and misses `q`, `p !~ q`!!)
  -- OH!! ONE SINGLE UNIFIED `P₅(q - s₁ - z - s₂ - p)` PROVES ALL THREE CROSS-JOINS AT ONCE!!
  have hcross : ∀ s₁ s₂ p q : α,
      (K.isT s₁ ∨ K.isU s₁) → (K.isT s₂ ∨ K.isU s₂) →
      (p = a ∨ p = b₁ ∨ p = b₂) → (q = a ∨ q = b₁ ∨ q = b₂) →
      p ≠ q → ¬G.Adj p q →
      ¬G.Adj s₁ p → G.Adj s₁ q → G.Adj s₂ p → ¬G.Adj s₂ q → G.Adj s₁ s₂ := by
    intro s₁ s₂ p q hs₁ hs₂ hp hq hpq hnpq hns₁p hs₁q hs₂p hns₂q
    by_contra hns
    have hs₁z : G.Adj s₁ K.z := hs₁.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
    have hs₂z : G.Adj s₂ K.z := hs₂.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
    have hnpz : ¬G.Adj p K.z := by
      rcases hp with rfl | rfl | rfl
      · exact ha.2.2.2
      · exact hb₁.2.2.2
      · exact hb₂.2.2.2
    have hnqz : ¬G.Adj q K.z := by
      rcases hq with rfl | rfl | rfl
      · exact ha.2.2.2
      · exact hb₁.2.2.2
      · exact hb₂.2.2.2
    have h5 := isP5Free_of_tree_le_four ht q s₁ K.z s₂ p
      hs₁q.symm hs₁z hs₂z.symm hs₂p
      hnqz (fun h => hns₂q h.symm) (fun h => hnpq h.symm)
      hns hns₁p (fun h => hnpz h.symm)
    rcases h5 with h | h | h | h | h | h
    · rcases hq with rfl | rfl | rfl
      · exact (K.not_inK_of_isAxy ha) (Or.inr (Or.inr (Or.inr h)))
      · exact (K.not_inK_of_isBxy hb₁) (Or.inr (Or.inr (Or.inr h)))
      · exact (K.not_inK_of_isBxy hb₂) (Or.inr (Or.inr (Or.inr h)))
    · subst h; exact hnqz hs₂z
    · exact hpq h.symm
    · subst h; exact hns₁p hs₂p
    · subst h; exact hnpz hs₁z
    · rcases hp with rfl | rfl | rfl
      · exact (K.not_inK_of_isAxy ha) (Or.inr (Or.inr (Or.inr h.symm)))
      · exact (K.not_inK_of_isBxy hb₁) (Or.inr (Or.inr (Or.inr h.symm)))
      · exact (K.not_inK_of_isBxy hb₂) (Or.inr (Or.inr (Or.inr h.symm)))
  -- Now prove I.card ≤ 2! If I.card ≥ 3, pick s₁, s₂, s₃ ∈ I; all 3 must miss the SAME vertex p ∈ {a, b₁, b₂},
  -- giving `K_{1,4}(x; p, s₁, s₂, s₃)`!
  by_contra hgt
  obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ I.card)
  rw [Finset.card_eq_three] at hScard
  obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := hScard
  have hs₁ := hI s₁ (hSI (by simp))
  have hs₂ := hI s₂ (hSI (by simp))
  have hs₃ := hI s₃ (hSI (by simp))
  have hpat : ∀ s, K.isT s ∨ K.isU s →
      (¬G.Adj s a ∧ G.Adj s b₁ ∧ G.Adj s b₂) ∨
      (G.Adj s a ∧ ¬G.Adj s b₁ ∧ G.Adj s b₂) ∨
      (G.Adj s a ∧ G.Adj s b₁ ∧ ¬G.Adj s b₂) := fun s hs =>
    hs.elim (fun h => Or.inl (K.B2_T_pattern ht ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂ h))
            (fun h => K.B2_U_pattern ht ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂ h)
  have h12n : ¬G.Adj s₁ s₂ := hind (hSI (by simp)) (hSI (by simp)) h12
  have h13n : ¬G.Adj s₁ s₃ := hind (hSI (by simp)) (hSI (by simp)) h13
  have h23n : ¬G.Adj s₂ s₃ := hind (hSI (by simp)) (hSI (by simp)) h23
  have hab₁_ne : a ≠ b₁ := fun h => ha.1 (h ▸ hb₁.1)
  have hab₂_ne : a ≠ b₂ := fun h => ha.1 (h ▸ hb₂.1)
  have hsx : ∀ s, K.isT s ∨ K.isU s → G.Adj K.x s := fun s hs =>
    (hs.elim (fun h => h.2.2.1) (fun h => h.2.1)).symm
  have hkill : ∀ p, (p = a ∨ p = b₁ ∨ p = b₂) → G.Adj K.x p →
      ¬G.Adj s₁ p → ¬G.Adj s₂ p → ¬G.Adj s₃ p → False := by
    intro p hp hxp hn1 hn2 hn3
    have hps₁ : p ≠ s₁ := fun h => by
      subst h
      have hz : G.Adj p K.z := hs₁.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
      rcases hp with rfl | rfl | rfl
      · exact ha.2.2.2 hz
      · exact hb₁.2.2.2 hz
      · exact hb₂.2.2.2 hz
    have hps₂ : p ≠ s₂ := fun h => by
      subst h
      have hz : G.Adj p K.z := hs₂.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
      rcases hp with rfl | rfl | rfl
      · exact ha.2.2.2 hz
      · exact hb₁.2.2.2 hz
      · exact hb₂.2.2.2 hz
    have hps₃ : p ≠ s₃ := fun h => by
      subst h
      have hz : G.Adj p K.z := hs₃.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
      rcases hp with rfl | rfl | rfl
      · exact ha.2.2.2 hz
      · exact hb₁.2.2.2 hz
      · exact hb₂.2.2.2 hz
    exact no_k14_of_tree_le_four ht
      hps₁ hps₂ hps₃ h12 h13 h23
      hxp (hsx s₁ hs₁) (hsx s₂ hs₂) (hsx s₃ hs₃)
      (fun h => hn1 h.symm) (fun h => hn2 h.symm) (fun h => hn3 h.symm)
      h12n h13n h23n
  rcases hpat s₁ hs₁ with ⟨h1a, h1b1, h1b2⟩ | ⟨h1a, h1b1, h1b2⟩ | ⟨h1a, h1b1, h1b2⟩ <;>
  rcases hpat s₂ hs₂ with ⟨h2a, h2b1, h2b2⟩ | ⟨h2a, h2b1, h2b2⟩ | ⟨h2a, h2b1, h2b2⟩
  · rcases hpat s₃ hs₃ with ⟨h3a, _, _⟩ | ⟨h3a, h3b1, _⟩ | ⟨h3a, _, h3b2⟩
    · exact hkill a (Or.inl rfl) ha.2.1.symm h1a h2a h3a
    · exact h13n (hcross s₁ s₃ a b₁ hs₁ hs₃ (Or.inl rfl) (Or.inr (Or.inl rfl)) hab₁_ne hnab₁ h1a h1b1 h3a h3b1)
    · exact h13n (hcross s₁ s₃ a b₂ hs₁ hs₃ (Or.inl rfl) (Or.inr (Or.inr rfl)) hab₂_ne hnab₂ h1a h1b2 h3a h3b2)
  · exact h12n (hcross s₁ s₂ a b₁ hs₁ hs₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) hab₁_ne hnab₁ h1a h1b1 h2a h2b1)
  · exact h12n (hcross s₁ s₂ a b₂ hs₁ hs₂ (Or.inl rfl) (Or.inr (Or.inr rfl)) hab₂_ne hnab₂ h1a h1b2 h2a h2b2)
  · exact h12n (hcross s₁ s₂ b₁ a hs₁ hs₂ (Or.inr (Or.inl rfl)) (Or.inl rfl) hab₁_ne.symm (fun h => hnab₁ h.symm) h1b1 h1a h2b1 h2a)
  · rcases hpat s₃ hs₃ with ⟨h3a, h3b1, _⟩ | ⟨_, h3b1, _⟩ | ⟨_, h3b1, h3b2⟩
    · exact h13n (hcross s₁ s₃ b₁ a hs₁ hs₃ (Or.inr (Or.inl rfl)) (Or.inl rfl) hab₁_ne.symm (fun h => hnab₁ h.symm) h1b1 h1a h3b1 h3a)
    · exact hkill b₁ (Or.inr (Or.inl rfl)) hb₁.2.1.symm h1b1 h2b1 h3b1
    · exact h13n (hcross s₁ s₃ b₁ b₂ hs₁ hs₃ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbne hnb₁₂ h1b1 h1b2 h3b1 h3b2)
  · exact h12n (hcross s₁ s₂ b₁ b₂ hs₁ hs₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbne hnb₁₂ h1b1 h1b2 h2b1 h2b2)
  · exact h12n (hcross s₁ s₂ b₂ a hs₁ hs₂ (Or.inr (Or.inr rfl)) (Or.inl rfl) hab₂_ne.symm (fun h => hnab₂ h.symm) h1b2 h1a h2b2 h2a)
  · exact h12n (hcross s₁ s₂ b₂ b₁ hs₁ hs₂ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hbne.symm (fun h => hnb₁₂ h.symm) h1b2 h1b1 h2b2 h2b1)
  · rcases hpat s₃ hs₃ with ⟨h3a, _, h3b2⟩ | ⟨_, h3b1, h3b2⟩ | ⟨_, _, h3b2⟩
    · exact h13n (hcross s₁ s₃ b₂ a hs₁ hs₃ (Or.inr (Or.inr rfl)) (Or.inl rfl) hab₂_ne.symm (fun h => hnab₂ h.symm) h1b2 h1a h3b2 h3a)
    · exact h13n (hcross s₁ s₃ b₂ b₁ hs₁ hs₃ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hbne.symm (fun h => hnb₁₂ h.symm) h1b2 h1b1 h3b2 h3b1)
    · exact hkill b₂ (Or.inr (Or.inr rfl)) hb₂.2.1.symm h1b2 h2b2 h3b2

end SubcaseB2

/-! ### Subcase B3b: One-Line `α(T ∪ U) ≤ 2` when `u ∈ Bxy` sees `r ∈ R` -/

lemma Claw.Bxy_R_alpha_le_two_TU {u r : α} (hu : K.isBxy u) (hr : K.isR r) (hur : G.Adj u r)
    {I : Finset α} (hI : ∀ s ∈ I, K.isT s ∨ K.isU s)
    (hind : G.IsIndepSet (I : Set α)) : I.card ≤ 2 := by
  -- `{u; r, s₁, s₂, s₃} ≅ K_{1,4}`!
  by_contra hgt
  obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ I.card)
  rw [Finset.card_eq_three] at hScard
  obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := hScard
  have hs₁ := hI s₁ (hSI (by simp))
  have hs₂ := hI s₂ (hSI (by simp))
  have hs₃ := hI s₃ (hSI (by simp))
  have hus : ∀ s, K.isT s ∨ K.isU s → G.Adj u s := fun s hs =>
    hs.elim (fun h' => K.Bxy_R_adj_T ht hu hr h' hur) (fun h' => K.Bxy_R_adj_U ht hu hr h' hur)
  have hnrs : ∀ s, K.isT s ∨ K.isU s → ¬G.Adj r s := fun s hs h =>
    hs.elim (fun h' => K.not_adj_T_R ht h' hr h.symm) (fun h' => K.not_adj_U_R ht h' hr h.symm)
  have hne_r : ∀ s, K.isT s ∨ K.isU s → r ≠ s := fun s hs h => by
    subst h
    exact hr.2.2.1 (hs.elim (fun h' => h'.2.2.1) (fun h' => h'.2.1))
  exact no_k14_of_tree_le_four ht
    (hne_r s₁ hs₁) (hne_r s₂ hs₂) (hne_r s₃ hs₃) h12 h13 h23
    hur (hus s₁ hs₁) (hus s₂ hs₂) (hus s₃ hs₃)
    (hnrs s₁ hs₁) (hnrs s₂ hs₂) (hnrs s₃ hs₃)
    (hind (hSI (by simp)) (hSI (by simp)) h12)
    (hind (hSI (by simp)) (hSI (by simp)) h13)
    (hind (hSI (by simp)) (hSI (by simp)) h23)

end TreeLeFour

end WOW199
