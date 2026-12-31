import GeneralDeltaChallenges.MarkStar

/-! # Separate exterior copies or stars for linked triangles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type} {n : ℕ}

abbrev Panel (n : ℕ) := Fin n × (Fin 3 ⊕ Fin 3)

def decode (star : Bool) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  if star then differences else LinearMap.id

/-- At a copy group the exterior is an ordered triangle. At a star
group its pairwise differences give that triangle. -/
def shape (b : Fin n → Bool) : Submodule (ZMod 2) (Panel n → ZMod 2) where
  carrier := {x | ∀ i : Fin n,
    x (i,.inl 2) = x (i,.inl 0) + x (i,.inl 1) ∧
    ∀ j, x (i,.inl j) = decode (b i) (fun k ↦ x (i,.inr k)) j}
  zero_mem' := by
    intro i
    exact ⟨(zero_add _).symm,fun j ↦ congrFun (map_zero (decode (b i))).symm j⟩
  add_mem' := by
    intro x y hx hy i
    constructor
    · simp only [Pi.add_apply,(hx i).1,(hy i).1]
      abel
    intro j
    exact (congrArg₂ (· + ·) ((hx i).2 j) ((hy i).2 j)).trans
      (congrFun (map_add (decode (b i)) (fun k ↦ x (i,.inr k)) (fun k ↦ y (i,.inr k))).symm j)
  smul_mem' := by
    intro a x hx i
    constructor
    · simp only [Pi.smul_apply,(hx i).1,smul_add]
    intro j
    exact (congrArg (a • ·) ((hx i).2 j)).trans
      (congrFun (map_smul (decode (b i)) a (fun k ↦ x (i,.inr k))).symm j)

def labels (r f : Fin n → Fin 3 → ι) : Panel n → ι :=
  fun z ↦ Sum.elim (r z.1) (f z.1) z.2

def panel (V : Submodule (ZMod 2) (ι → ZMod 2)) (H : Set ι) (r f : Fin n → Fin 3 → ι) :=
  Replication.copies (center V H) (labels r f)

def Exhibits (V : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (L : Finset C) (n : ℕ) : Prop :=
  ∃ (τ : Fin n → C) (f : Fin n → Fin 3 → ι) (H : Set ι) (b : Fin n → Bool),
    Injective τ ∧ (∀ i, τ i ∈ L) ∧ Injective (labels (e ∘ τ) f) ∧
    (∀ x, labels (e ∘ τ) f x ∉ H) ∧ panel V H (e ∘ τ) f = shape b

/-- The regular specialization of the retained-triangle theorem,
followed by the graph result for independent exteriors. -/
def Exteriors : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ l : ℕ, ∀ {ι C : Type} [Fintype ι]
    (R : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) (L : Finset C),
    Regular R → L.card = l → Separated e L → (∀ c ∈ L, Injective (e c)) →
    (∀ c ∈ L, SumLaw R (e c)) → Links R e L 0 →
      ∃ V, distance R V ≤ 12 ∧ Exhibits V e L n

end GroupOptimization.GeneralDeltaIP.Mark
