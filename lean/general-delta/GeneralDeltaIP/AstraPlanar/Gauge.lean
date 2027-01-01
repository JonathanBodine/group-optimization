import GeneralDeltaChallenges.AstraPlanarPricing
import GeneralDeltaIP.FlowScalar.Minimum

/-! # Moving the mixed differences to horizontal arcs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

def potential (V : Finset ℕ → ℤ) (p : ℕ) : Node → ℤ
  | .inl _ => 0
  | .inr (b,r,a) =>
    let i := if b then r else r+1
    V (rect p i a) - V (rect p i (a+1))

private theorem side (p r : ℕ) : rect p r 0 = range p := by
  ext k
  simp [rect]
  omega

@[simp] private theorem bottom (p a : ℕ) : rect p 0 a = range p := by
  simp [rect]

theorem gauge (V : Finset ℕ → ℤ) (e : Arc p m) :
    prices p m V e = horizontal V e + (potential V p (head e) - potential V p (tail e)) := by
  rcases e with ⟨r,a,i⟩
  fin_cases i <;> simp [prices,horizontal,tail,head,west,south,diff,varpi]
  · split_ifs with h
    · simp [potential,h,side]
    · simp [potential,show a.val-1+1 = a.val by omega]
      ring
  · split_ifs with h
    · simp [potential,h]
    · simp [potential,show r.val-1+1 = r.val by omega]
  · simp [potential]
    ring

private theorem weight (P : Node → ℤ) (w : Finset Node) {v} (hv : v ∈ w) :
    ∑ u ∈ w, P u * unit v u = P v := by simp [unit,hv]

theorem gradient (hx : Binary x) (P : Node → ℤ) (hp : ∀ i, P (.inl i) = 0) :
    ∑ e, (P (head e) - P (tail e)) * x e = 0 := by
  let w := univ.image (head (p:=p) (m:=m)) ∪ univ.image (tail (p:=p) (m:=m))
  have z : ∑ v ∈ w, P v * net tail head x v = 0 := by
    apply sum_eq_zero
    rintro (i|⟨b,r,a⟩) _ <;> simp [hp,hx.2]
  rw [← z]
  simp only [net,inc,mul_sum,← mul_assoc,mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← sum_mul,sum_sub_distrib,weight P w (v := head e) (by simp [w]),
    weight P w (v := tail e) (by simp [w])]

theorem horizontal_value (V : Finset ℕ → ℤ) (hx : Binary x) :
    total (fun e ↦ horizontal V e) x = value V x := by
  simp only [value,gauge,add_mul,sum_add_distrib,gradient hx (potential V p) (fun _ ↦ rfl),add_zero]
  simp [total]

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
