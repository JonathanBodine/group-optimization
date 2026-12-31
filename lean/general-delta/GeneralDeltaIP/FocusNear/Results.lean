import GeneralDeltaChallenges.FocusList
import GeneralDeltaIP.FocusCells.Results

/-! # Moving a tangle to a nearby regular representative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U W R : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem transport : Transport := by
  intro E _ U R t a P dist tan
  have lift (S : Set E) (ord : cutOrder R S ≤ a) : cutOrder U S ≤ 2*t+a := by
    have := cutOrder_le_add_two_mul_distance U R S
    omega
  exact ⟨fun S h ↦ tan.orient S (lift S h),
    fun X Y Z hx hy hz ↦ tan.avoid X Y Z (lift X hx) (lift Y hy) (lift Z hz),tan.single⟩

theorem liftOrder [Fintype E] {t : ℕ} (dist : distance U R ≤ t) (part : Partition R P 2 p) :
    Partition U P (2*t+2) p := by
  intro c
  obtain ⟨order,small⟩ := part c
  have := cutOrder_le_add_two_mul_distance U R (fiber p c)
  exact ⟨by omega,small⟩

theorem nearCells : NearCells := by
  intro E _ U R t P reg dist tan
  rcases regularCells R P reg (transport U R t 10 P dist tan) with lhs | rhs
  · obtain ⟨C,_,p,part,model⟩ := lhs
    exact ⟨dual R,C,inferInstance,p,.inr rfl,part,liftOrder dist part,by rwa [dual_dual]⟩
  obtain ⟨C,_,p,part,model⟩ := rhs
  have rp : Partition R P 2 p := fun c ↦ by simpa only [cutOrder_dual] using part c
  exact ⟨R,C,inferInstance,p,.inl rfl,rp,liftOrder dist rp,model⟩

end GroupOptimization.GeneralDeltaIP.Focus
