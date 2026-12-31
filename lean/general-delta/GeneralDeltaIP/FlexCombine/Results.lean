import GeneralDeltaChallenges.Flexible
import GeneralDeltaIP.Parallel.Basis
import GeneralDeltaIP.ParallelPacking.Results

/-! # Sequential support restriction on parallel factors

The second restriction only removes support, so the first factor retains
its rounding guarantee. Each step keeps the ambient gain equations. The
two integer roundings extend by zero on complementary coordinate sets.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Function Gain Gain.RaiseSheet
open GroupOptimization.GeneralDeltaIP.Flow

variable {N n m h k l : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {U : Matrix (Fin k) (Fin n) ℤ} {V : Matrix (Fin l) (Fin m) ℤ}
    {e : Fin n → Fin N} {f : Fin m → Fin n} {B : Finset (Fin N)}

theorem Component.trans (outer : Component T U e) (inner : Component U V f) :
    Component T V (e ∘ f) := by
  refine ⟨outer.inj.comp inner.inj,fun x hx ↦ inner.project _ (outer.project x hx),?_⟩
  intro x y hx hy same
  apply outer.replace x y hx
  · apply inner.replace (x ∘ e) (y ∘ e) (outer.project _ hx) hy
    intro j hj
    exact same (e j) fun ⟨a,ha⟩ ↦ hj ⟨a,outer.inj ha⟩
  intro j hj
  exact same j fun ⟨a,ha⟩ ↦ hj ⟨f a,ha⟩

theorem Component.of_separable (sep : Separable T B) :
    Component T (restrictCols B T) (B.orderEmbOfFin rfl) := by
  have proj (x) (hx : realMatrix T *ᵥ x = 0) :
      realMatrix (restrictCols B T) *ᵥ (x ∘ B.orderEmbOfFin rfl) = 0 := by
    let u := fun i ↦ if i ∈ B then x i else 0
    have supp : On B u := fun _ hi ↦ ite_eq_right hi
    have eq : u ∘ B.orderEmbOfFin rfl = x ∘ B.orderEmbOfFin rfl :=
      funext fun i ↦ ite_eq_left (B.orderEmbOfFin_mem rfl i)
    rw [← eq,restrict_real T supp]
    exact sep x hx
  refine ⟨(B.orderEmbOfFin rfl).injective,proj,?_⟩
  intro x y hx hy same
  have supp : On B (y - x) := by
    intro j hj
    exact sub_eq_zero.mpr (same j (by rw [range_orderEmbOfFin]; exact hj))
  have eq := restrict_real T supp
  rw [show (y - x) ∘ B.orderEmbOfFin rfl =
    y ∘ B.orderEmbOfFin rfl - x ∘ B.orderEmbOfFin rfl from rfl,
    mulVec_sub,hy,proj x hx,sub_zero,mulVec_sub,hx,sub_zero] at eq
  exact eq.symm

private theorem side {x y : Fin N → ℝ} (sep : Separable T B)
    (rounding : Roundable (restrictCols B T) (y ∘ B.orderEmbOfFin rfl))
    (sub : Within x y) (ker : realMatrix T *ᵥ x = 0) :
    ∃ z : Fin N → ℤ, T *ᵥ z = 0 ∧ On B z ∧
      ∀ i ∈ B, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉ := by
  obtain ⟨w,hw,box⟩ := rounding (x ∘ B.orderEmbOfFin rfl) (fun i ↦ sub _)
    ((Component.of_separable sep).project x ker)
  refine ⟨pad B w,?_,off w,?_⟩
  · rw [← restrict_int T (off w),show pad B w ∘ B.orderEmbOfFin rfl = w from funext (at_col w)]
    exact hw
  intro i hi
  obtain ⟨j,rfl⟩ : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
  rw [at_col]
  exact box j

private theorem round_both {y : Fin N → ℝ} (sep : Separable T B)
    (left : Roundable (restrictCols B T) (y ∘ B.orderEmbOfFin rfl))
    (right : Roundable (restrictCols (univ \ B) T) (y ∘ (univ \ B).orderEmbOfFin rfl)) :
    Roundable T y := by
  intro x sub ker
  obtain ⟨u,hu,su,bu⟩ := side sep left sub ker
  obtain ⟨v,hv,sv,bv⟩ := side sep.compl right sub ker
  refine ⟨u+v,by rw [mulVec_add,hu,hv,zero_add],fun i ↦ ?_⟩
  by_cases hi : i ∈ B
  · rw [Pi.add_apply,sv i (by simp [hi]),add_zero]
    exact bu i hi
  rw [Pi.add_apply,su i hi,zero_add]
  exact bv i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

theorem combine : Combine := by
  intro P Q a d left right ε pos
  obtain ⟨η,hη,second⟩ := right ε pos
  obtain ⟨δ,hδ,first⟩ := left η hη
  refine ⟨δ,hδ,?_⟩
  intro N n h k r T W U e small frame component fit p x load
  obtain ⟨B,sep,fitB,fitC⟩ := parallel_of_fit fit
  obtain ⟨y,mid,sy,ly⟩ := first T W _ _ small frame
    (component.trans (Component.of_separable sep)) fitB p x load
  obtain ⟨z,final,sz,rz⟩ := second T W _ _ small frame
    (component.trans (Component.of_separable sep.compl)) fitC p y mid
  refine ⟨z,final,fun i hi ↦ sz i (sy i hi),round_both sep ?_ rz⟩
  intro u sub ker
  exact ly u (fun i hi ↦ sub i (sz _ hi)) ker

end GroupOptimization.GeneralDeltaIP.Terrain
