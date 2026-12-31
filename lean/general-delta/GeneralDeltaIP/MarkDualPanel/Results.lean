import GeneralDeltaChallenges.MarkPaint
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.WingCost.Basic

/-! # Duality on panels of distinct surviving labels

Extend a test word by zero along the panel injection. Orthogonality to
the pinned space means this extension differs from an original dual word
only on the pins. The original dual word therefore vanishes at all
the coordinates required by the complementary pinning operation.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Replication Wing Function
open scoped Classical

namespace PanelDuality

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule (ZMod 2) (ι → ZMod 2)}
    {H : Set ι} {f : κ → ι}

theorem dual_center {x : ι → ZMod 2} :
    x ∈ dual (center V H) ↔ ∃ z ∈ dual V, ∀ i ∉ H, z i = x i := by
  rw [center,dual_inf]
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨z,hz,fun i hi ↦ ?_⟩
    have mem : (Pi.single i 1 : ι → ZMod 2) ∈ LinearMap.ker (restrictCoords (ZMod 2) H) := by
      apply LinearMap.mem_ker.mpr
      funext j
      have ne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
      simp [ne]
    have zero := mem_dual.mp hw _ mem
    rw [single_dotProduct,one_mul] at zero
    simp [zero]
  rintro ⟨z,hz,eq⟩
  refine Submodule.mem_sup.mpr ⟨z,hz,x-z,mem_dual.mpr ?_,add_sub_cancel ..⟩
  intro y hy
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ H
  · have zero : y i = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩
    rw [zero,zero_mul]
  simp [eq i hi]

theorem dual_copies (inj : Injective f) (off : ∀ i, f i ∉ H) :
    dual (copies (center V H) f) = copies (center (dual V) (H ∪ Set.range f)ᶜ) f := by
  ext x
  let w : ι → ZMod 2 := ∑ j, Pi.single (f j) (x j)
  have atLabel (i : κ) : w (f i) = x i := by
    simp [w,Pi.single_apply,inj.eq_iff]
  have elsewhere (i : ι) (h : i ∉ Set.range f) : w i = 0 := by
    have ne (j : κ) : i ≠ f j := fun eq ↦ h ⟨j,eq.symm⟩
    simp [w,ne]
  have pair (y : ι → ZMod 2) : y ⬝ᵥ w = read (ZMod 2) f y ⬝ᵥ x := by
    simp only [w,dotProduct,Finset.sum_apply,Finset.mul_sum,read_apply]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  have test : x ∈ dual (copies (center V H) f) ↔ w ∈ dual (center V H) := by
    constructor
    · intro hx
      exact mem_dual.mpr fun y hy ↦ (pair y).trans
        (mem_dual.mp hx _ (mem_copies.mpr ⟨y,hy,rfl⟩))
    intro hw
    apply mem_dual.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (pair y).symm.trans (mem_dual.mp hw _ hy)
  rw [test,dual_center,mem_copies]
  constructor
  · rintro ⟨z,hz,eq⟩
    refine ⟨z,mem_center_iff.mpr ⟨hz,?_⟩,funext fun i ↦ (eq _ (off i)).trans (atLabel i)⟩
    intro i hi
    exact (eq i (fun mem ↦ hi (.inl mem))).trans (elsewhere i (fun mem ↦ hi (.inr mem)))
  rintro ⟨z,hz,eq⟩
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hz
  refine ⟨z,mem,fun i hi ↦ ?_⟩
  by_cases label : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := label
    exact (congrFun eq j).trans (atLabel j).symm
  exact (zero i (fun hit ↦ label (hit.resolve_left hi))).trans (elsewhere i label).symm

end PanelDuality

theorem dualPanel : DualPanel := by
  intro ι _ n V H r f inj off
  exact PanelDuality.dual_copies inj off

end GroupOptimization.GeneralDeltaIP.Mark
