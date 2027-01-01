import GeneralDeltaIP.AstraPacking.Family
import GeneralDeltaIP.DeviceReduction.System

/-! # Arm choices with zero or prescribed trace in the signed layout

Use the entire extension on either side, leaving the other side unrestricted.
Subtracting two choices at equal trace permits restriction to one side.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing GroupConstrainedIP
variable {D : Arena N n e} {I : Type} [Fintype I] {w : I → ℝ}
  {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {x : I → Fin n → ℤ} {k J : ℕ}

variable (L : Layout D b l) (U : Finset (Fin b)) (j : Fin l)

def restrict : (Fin n → ℤ) →+ (Fin N → ℤ) where
  toFun u i := if L.home i ∈ U then u (D.π i) else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext i; by_cases hi : L.home i ∈ U <;> simp [hi]

def bank (γ : (Fin N → ℤ) →+ G) : Arm G where
  n := n
  e := e
  E := D.E
  tu := D.tu
  full := D.full
  F := (univ.filter fun i ↦ L.home i ∈ U).image D.π
  J := ∅
  σ := L.trace j
  balance := L.balanced j
  label := γ.comp (restrict L U)
  value := 0

theorem bank_iff (u : Fin n → ℤ) : (bank L U j γ).Lift u ↔ D.E *ᵥ u = 0 ∧
    ∀ i, L.home i ∈ U → u (D.π i) = 0 ∨ u (D.π i) = 1 := by
  constructor
  · intro h
    exact ⟨h.ker,fun i hi ↦ h.bits _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ i,hi⟩,rfl⟩)⟩
  · rintro ⟨ker,bits⟩
    refine ⟨ker,?_,fun _ h ↦ (notMem_empty _ h).elim⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact bits i (mem_filter.mp hi).2

theorem full (t) (h : (bank L univ j γ).Can t) : (bank L U j γ).Can t := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨ker,bits⟩ := (bank_iff L univ j u).mp hu
  exact ⟨u,(bank_iff L U j u).mpr ⟨ker,fun i _ ↦ bits i (mem_univ _)⟩,eq⟩

def signals (L : Layout D b l) (j : Fin l) (x : I → Fin n → ℤ) (i : I) := x i ∘ L.trace j

theorem sample (f : Family D γ H x w) :
    Sample (bank L U j γ) w (signals L j x) x := by
  refine ⟨fun i ↦ (bank_iff L U j (x i)).mpr ⟨(f.work i).ker,fun a _ ↦ f.bits i a⟩,
    fun _ ↦ rfl,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact f.load i

theorem join (couple : Coupled T D.E D.π) :
    joins (bank L (L.S.tree.branch j) j γ) (bank L (L.S.tree.branch j)ᶜ j γ) (spectrum T γ) := by
  let V := L.S.tree.branch j
  rintro _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,eq,rfl⟩
  change Fin n → ℤ at x y
  change y ∘ L.trace j = x ∘ L.trace j at eq
  obtain ⟨kx,bx⟩ := (bank_iff L V j x).mp hx
  obtain ⟨ky,by'⟩ := (bank_iff L Vᶜ j y).mp hy
  have diff : D.E *ᵥ (x-y) = 0 := by rw [mulVec_sub,kx,ky,sub_zero]
  have agree : (x-y) ∘ L.trace j = 0 := by
    change x ∘ L.trace j - y ∘ L.trace j = _
    rw [eq,sub_self]
  let u := L.mask V j (x-y) + y
  have ku : D.E *ᵥ u = 0 := by
    unfold u
    rw [mulVec_add,L.mask_ker V j (L.S.tree.cut j) diff agree,ky,add_zero]
  have read (i) : u (D.π i) = if L.home i ∈ V then x (D.π i) else y (D.π i) := by
    by_cases h : L.home i ∈ V <;> simp [u,Layout.mask,L.orig,h]
  refine ⟨u ∘ D.π,⟨Reorientation.project couple ku,?_⟩,?_⟩
  · intro i
    simp only [Function.comp_apply,read]
    split
    · exact bx i (by assumption)
    · exact by' i (mem_compl.mpr (by assumption))
  · change γ _ = γ (restrict L V x) + γ (restrict L Vᶜ y)
    rw [← map_add]
    congr 1
    ext i
    by_cases h : L.home i ∈ V <;> simp [read,restrict,h]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
