import GeneralDeltaChallenges.Relations

/-! # Eliminating repeated copies of mark subsets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {K X D J : Type}

/-- Coordinates outside S are pinned. Only copies in A must agree. -/
def signals (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
    (p : D → J) (S : Set X) (A : Set D) : Space J where
  carrier := {z | ∃ x ∈ B, support (q x) ⊆ S ∧ ∀ d ∈ A, h x d = z (p d)}
  zero_mem' := ⟨0,B.zero_mem,by simp,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,sx,ex⟩ ⟨y,hy,sy,ey⟩
    refine ⟨x+y,B.add_mem hx hy,?_,fun d hd ↦ by simp [ex d hd,ey d hd]⟩
    intro i hi
    by_contra n
    have xi : q x i = 0 := by_contra fun nz ↦ n (sx nz)
    have yi : q y i = 0 := by_contra fun nz ↦ n (sy nz)
    exact hi (by simp [xi,yi])
  smul_mem' := by
    rintro a u ⟨x,hx,sx,ex⟩
    refine ⟨a • x,B.smul_mem a hx,?_,fun d hd ↦ by simp [ex d hd]⟩
    intro i hi
    by_contra n
    have xi : q x i = 0 := by_contra fun nz ↦ n (sx nz)
    exact hi (by simp [xi])

structure Testbed (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X)
    (h : Bits K →ₗ[ZMod 2] Bits D) (p : D → J) : Prop where
  onto : Surjective p
  zero : ∀ x ∈ B, q x = 0 → h x = 0
  fewer : ∀ S A, A ≠ Set.univ → Generated (signals B q h p S A)

structure Isolated (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X)
    (h : Bits K →ₗ[ZMod 2] Bits D) (p : D → J) (v : Bits K) (z : Bits J) : Prop where
  mem : v ∈ B
  read : ∀ d, h v d = z (p d)
  heavy : 3 ≤ wt z
  line : ∀ x ∈ B, support (q x) ⊆ support (q v) → ∀ t : Bits J,
    (∀ d, h x d = t (p d)) → q x = 0 ∨ q x = q v

def Isolate : Prop :=
  ∀ {K X D J : Type} [Fintype K] [Fintype X] [Fintype D] [Fintype J]
    (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
    (p : D → J), Testbed B q h p →
    ¬Generated (signals B q h p Set.univ Set.univ) → ∃ v z, Isolated B q h p v z

def SplitCopy : Prop :=
  ∀ {K X D J : Type} [Fintype K] [Fintype X] [Fintype D] [Fintype J]
    (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
    (p : D → J) (v : Bits K) (z : Bits J), Testbed B q h p →
    Isolated B q h p v z → ∀ d e, d ≠ e → p d = p e →
    ∃ x ∈ B, support (q x) ⊆ support (q v) ∧ ∃ t : Bits J,
      (∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) ∧ wt t ≤ 2 ∧ wt (z+t) ≤ 2

def SingleCopies : Prop :=
  ∀ {K X D J : Type} [Fintype K] [Fintype X] [Fintype D] [Fintype J]
    (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
    (p : D → J) (v : Bits K) (z : Bits J), Testbed B q h p →
    Isolated B q h p v z → Even (Fintype.card J) → Injective p ∧ ∀ j, z j ≠ 0

def ListObstruction : Prop :=
  ∀ {K X D J : Type} [Fintype K] [Fintype X] [Fintype D] [Fintype J]
    (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
    (p : D → J), Testbed B q h p → Even (Fintype.card J) →
    ¬Generated (signals B q h p Set.univ Set.univ) →
    4 ≤ Fintype.card J ∧ ∃ v ∈ B, Pair.Elementary (B.map q) (q v) ∧ ∀ d, h v d = 1

end GroupOptimization.GeneralDeltaIP.Relations
