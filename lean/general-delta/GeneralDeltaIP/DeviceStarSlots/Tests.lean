import GeneralDeltaIP.DeviceStarSlots.Basic

/-! # A linear test for the three pair differences -/

namespace GroupOptimization.GeneralDeltaIP.Device.StarSlots

open Function Relations Binary Block Matrix Module
open scoped Classical

variable {E M C : Type} [Fintype E] {Y : Space E} {s : M → C} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {a : Fin 3 → M} {c : C} {B : Set E}
    {z : Fin 3 → Bits E}

def tests (z : Fin 3 → Bits E) : Bits E →ₗ[ZMod 2] Bits (Fin 3) where
  toFun x i := x ⬝ᵥ z i
  map_add' x y := by funext i; exact add_dotProduct _ _ _
  map_smul' b x := by funext i; exact smul_dotProduct _ _ _

theorem test_mask (hz : ∀ i, z i ∈ Y) (out : ∀ i, f (z i) ∘ a = mask i)
    {i : Fin 3} {x : Bits E} (read : Reads Y f x (a i)) : tests z x = mask i := by
  funext j
  exact (read _ (hz j)).trans ((congrFun (out j) i).trans (by simp [mask,eq_comm]))

theorem evaluate (fr : Frame t s Y f) (fiber : Set.range a = s ⁻¹' {c})
    (sub : B ⊆ t ⁻¹' {c}) (hz : ∀ i, z i ∈ Y) (out : ∀ i, f (z i) ∘ a = mask i)
    {y : Bits E} (hy : y ∈ Y) {w : Bits (Fin 3)} (eq : omitOne id w = f y ∘ a)
    {x : Bits E} (hx : x ∈ center (equations Y f) Bᶜ) :
    x ⬝ᵥ y = tests z x ⬝ᵥ w := by
  let v := ∑ i, w i • z i
  have hv : v ∈ Y := Y.sum_mem fun i _ ↦ Y.smul_mem _ (hz i)
  have same : f y ∘ a = f v ∘ a := by
    rw [← eq]
    funext j
    rw [← mask_dot]
    simp only [Function.comp_apply,v,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have val : f (z i) (a j) = mask i j := congrFun (out i) j
    rw [val,mul_comm]
    simp [mask,eq_comm]
  rw [localized fr fiber sub hx hy hv same]
  unfold v
  rw [dotProduct_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

theorem rank_tests (fr : Frame t s Y f) (fiber : Set.range a = s ⁻¹' {c})
    (sub : B ⊆ t ⁻¹' {c}) (hz : ∀ i, z i ∈ Y) (out : ∀ i, f (z i) ∘ a = mask i) :
    finrank (ZMod 2) ((center (equations Y f) Bᶜ).map (tests z)) ≤ 2 := by
  let V := (center (equations Y f) Bᶜ).map (tests z)
  have supp : Pair.Supported V Set.univ := fun _ _ ↦ Set.subset_univ _
  apply (supp.finrank_even_le ?_).trans
  · simp
  rintro _ ⟨x,hx,rfl⟩
  have eq : omitOne id (1 : Bits (Fin 3)) = f 0 ∘ a := by
    funext i
    rw [omitOne_apply,show shift id i = 1 from shift_on id i,Function.comp_apply,map_zero]
    exact (by decide : (1 : ZMod 2) + (1+1+1)*1 = 0)
  have val := evaluate fr fiber sub hz out Y.zero_mem eq hx
  rw [dotProduct_zero] at val
  simpa only [dotProduct,Pi.one_apply,mul_one] using val.symm

end GroupOptimization.GeneralDeltaIP.Device.StarSlots
