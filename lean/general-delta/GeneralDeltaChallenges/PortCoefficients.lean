import GeneralDeltaChallenges.PortReader

/-! # Passing to a space of coefficients on the ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

abbrev Boards (E : I → Type) (p : I → ℕ) := ∀ i, Board (E i) (p i)
abbrev Ports (I Y : Type) := (I × Fin 3) ⊕ Y

variable (K : Type) [CommRing K] (D : Boards E p)

/-- The physical block must read only the first two coordinates. -/
def install : (Ports I Y → K) →ₗ[K] (Labels E Y → K) where
  toFun w := Sum.elim (fun j ↦
    w (.inl (j.1,0)) * ((D j.1).a j.2 : K) + w (.inl (j.1,1)) * ((D j.1).b j.2 : K))
    (w ∘ Sum.inr)
  map_add' x y := by ext (j|j) <;> simp ; ring
  map_smul' c x := by ext (j|j) <;> simp ; ring

def admissible (w : Ports I Y → K) : Prop :=
  ∀ i, (w (.inl (i,2)) = w (.inl (i,0)) + w (.inl (i,1))) ∧
    ((D i).a = 0 → w (.inl (i,0)) = 0) ∧
    ((D i).b = 0 → w (.inl (i,1)) = 0)

def allowed (U : Submodule K (Ports I Y → K)) : Prop :=
  ∀ w ∈ U, admissible K D w

def blockWord (z : Labels E Y → K) (i : I) : E i → K := fun j ↦ z (.inl ⟨i,j⟩)

def core : Submodule K (Labels E Y → K) where
  carrier := {z | (∀ y, z (.inr y) = 0) ∧ ∀ i, blockWord K z i ∈ spanRows K (D i).T}
  zero_mem' := ⟨fun _ ↦ rfl,fun _ ↦ Submodule.zero_mem _⟩
  add_mem' := by
    rintro z w ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun y ↦ by simp [a,c],fun i ↦ Submodule.add_mem _ (b i) (d i)⟩
  smul_mem' := by
    rintro r z ⟨a,b⟩
    exact ⟨fun y ↦ by simp [a],fun i ↦ Submodule.smul_mem _ r (b i)⟩

def rebuild (U : Submodule K (Ports I Y → K)) :=
  core K D ⊔ U.map (install K D)

def fits (L : Submodule K (Labels E Y → K)) :=
  core K D ≤ L ∧
    ∀ z ∈ L, ∀ i, blockWord K z i ∈ spanRows K (twin (D i).T (D i).a (D i).b)

variable [∀ i, Fintype (E i)]

def pull : (Labels E Y → K) →ₗ[K] (Ports I Y → K) where
  toFun z := Sum.elim (fun j ↦
    let x := blockWord K z j.1 ⬝ᵥ (fun k ↦ ((D j.1).x k : K))
    let y := blockWord K z j.1 ⬝ᵥ (fun k ↦ ((D j.1).y k : K))
    ![x,y,x+y] j.2) (z ∘ Sum.inr)
  map_add' x y := by
    ext (⟨i,j⟩|i)
    · have e : blockWord K (x+y) i = blockWord K x i + blockWord K y i := rfl
      fin_cases j <;> simp [e,add_dotProduct] ; ring
    · rfl
  map_smul' c x := by
    ext (⟨i,j⟩|i)
    · have e : blockWord K (c • x) i = c • blockWord K x i := rfl
      fin_cases j <;> simp [e,smul_dotProduct,mul_add]
    · rfl

def coefficients (L : Submodule K (Labels E Y → K)) := L.map (pull K D)

def RoundTrip : Prop :=
  ∀ {K : Type} [Field K] {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
    ∀ L : Submodule K (Labels E Y → K), fits K D L →
      allowed K D (coefficients K D L) ∧ rebuild K D (coefficients K D L) = L

def Saturated : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
    ∀ L : Submodule ℚ (Labels E Y → ℚ), fits ℚ D L →
    modTwo (coefficients ℚ D L) = coefficients (ZMod 2) D (modTwo L)

def Near : Prop :=
  ∀ {K : Type} [Field K] {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p},
    (∀ U V : Submodule K (Ports I Y → K), distance (rebuild K D U) (rebuild K D V) ≤ distance U V) ∧
    (∀ L R : Submodule K (Labels E Y → K),
      distance (coefficients K D L) (coefficients K D R) ≤ distance L R)

end GroupOptimization.GeneralDeltaIP.PortMap
