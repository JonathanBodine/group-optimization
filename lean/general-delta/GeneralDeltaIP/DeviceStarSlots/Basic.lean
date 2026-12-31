import GeneralDeltaChallenges.DeviceSlots
import GeneralDeltaIP.DeviceRegular.Basic
import GeneralDeltaIP.CellOrder.Parity
import GeneralDeltaIP.CliqueSection.Results

/-! # Lifting the three pairs on a marked triangle -/

namespace GroupOptimization.GeneralDeltaIP.Device.StarSlots

open Function Relations Binary Block Matrix Module
open scoped Classical

def mask (i : Fin 3) : Bits (Fin 3) := fun j ↦ if i = j then 0 else 1

theorem mask_dot (w : Bits (Fin 3)) (i : Fin 3) :
    mask i ⬝ᵥ w = omitOne id w i := by
  rw [omitOne_apply,show shift id i = 1 from shift_on id i,mul_one,dotProduct,Fin.sum_univ_three]
  exact (by decide : ∀ (z : Bits (Fin 3)) (j : Fin 3),
    mask j 0 * z 0 + mask j 1 * z 1 + mask j 2 * z 2 = z j + parity id z) w i

theorem mask_ne (i : Fin 3) : mask i ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  intro h
  simpa [mask,hj.symm] using congrFun h j

theorem all_masks {V : Space (Fin 3)} {i j : Fin 3} (ne : i ≠ j)
    (mi : mask i ∈ V) (mj : mask j ∈ V) (k : Fin 3) : mask k ∈ V := by
  by_cases ik : i = k
  · exact ik ▸ mi
  by_cases jk : j = k
  · exact jk ▸ mj
  have eq : mask k = mask i + mask j := by
    funext l
    exact (by decide : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      mask k l = mask i l + mask j l) _ _ _ _ ne ik jk
  rw [eq]
  exact V.add_mem mi mj

variable {E M C : Type} {Y : Space E} {s : M → C} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {a : Fin 3 → M} {c : C}

theorem lift_pair (fr : Frame t s Y f) (ev : ∀ y ∈ Y, parity a (f y) = 0)
    (i : Fin 3) : ∃ y ∈ Y, f y ∘ a = mask i := by
  obtain ⟨x,hx,nz⟩ := fr.live (a i)
  have off : ∃ j, f x (a j) = 0 := by
    by_contra! all
    have ones (j) : f x (a j) = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (all j)
    have h := ev _ hx
    rw [parity,ones,ones,ones] at h
    exact (by decide : (1:ZMod 2) + 1 + 1 ≠ 0) h
  obtain ⟨j,hj⟩ := off
  obtain ⟨z,hz,hit⟩ := fr.live (a j)
  let y := z - f z (a i) • x
  have hy : y ∈ Y := Y.sub_mem hz (Y.smul_mem _ hx)
  have zi : f y (a i) = 0 := by
    have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ nz
    simp [y,one]
  have zj : f y (a j) ≠ 0 := by simpa [y,hj] using hit
  refine ⟨y,hy,?_⟩
  funext l
  exact (by decide : ∀ (v : Bits (Fin 3)) (i j l : Fin 3),
    parity id v = 0 → v i = 0 → v j ≠ 0 → v l = mask i l)
      (f y ∘ a) i j l (ev _ hy) zi zj

variable [Fintype E] {B : Set E}

theorem localized (fr : Frame t s Y f) (fiber : Set.range a = s ⁻¹' {c})
    (sub : B ⊆ t ⁻¹' {c}) {x : Bits E} (hx : x ∈ center (equations Y f) Bᶜ)
    {y z : Bits E} (hy : y ∈ Y) (hz : z ∈ Y) (same : f y ∘ a = f z ∘ a) :
    x ⬝ᵥ y = x ⬝ᵥ z := by
  let D := t ⁻¹' {c}
  have ker : D.indicator (y-z) ∈ Y ⊓ LinearMap.ker f := by
    have h := Y.sub_mem hy hz
    refine ⟨fr.blocks _ _ h,LinearMap.mem_ker.mpr ?_⟩
    rw [show D = t ⁻¹' {c} from rfl,fr.blockMap _ _ h,← fiber,map_sub]
    funext j
    by_cases hj : j ∈ Set.range a
    · rw [Set.indicator_of_mem hj]
      obtain ⟨l,rfl⟩ := hj
      exact sub_eq_zero.mpr (congrFun same l)
    exact Set.indicator_of_notMem hj _
  have eq : x ⬝ᵥ D.indicator (y-z) = x ⬝ᵥ (y-z) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = 0
    · simp [h]
    rw [Set.indicator_of_mem (show i ∈ D from sub ((Pair.mem_onSet.mp hx).2 h))]
  have zero := mem_dual.mp hx.1 _ ker
  rw [dotProduct_comm,eq,dotProduct_sub,sub_eq_zero] at zero
  exact zero

end GroupOptimization.GeneralDeltaIP.Device.StarSlots
