import GroupOptimization.GroupConstrainedIP.Lemmas.LinearProgrammingAndFiniteIntervals
import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.BoxSystem

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

variable {β : Bool}
def radius (I : Presentation β) (D : ℕ) := I.n * I.L.m * D

theorem optimalSmall (I : Presentation β) {v : Fractions I.n} {c : Vec ℚ I.n}
    (hv : I.relaxation (toReal v.val)) (hd : μ I.space ≤ D)
    (hmin : ∀ y, I.relaxation y → toReal c ⬝ᵥ toReal v.val ≤ toReal c ⬝ᵥ y)
    (hne : ∃ x, I.feasible x) :
    ∃ x, I.restricted (left v (radius I D)) (right v (radius I D)) x ∧
      ∀ y, I.feasible y → evaluate c x ≤ evaluate c y := by
  have box (y) : I.relaxation y ↔
      y - toReal v.val ∈ I.space ∧ RealIntervals I.lower I.upper y :=
    and_congr (member I hv.1 y) Iff.rfl
  obtain ⟨x,⟨hx,ho⟩,he⟩ := (proximityInTwoCoordinateSystems I.L.G _ c I.L.γ I.L.r
    I.relaxation (toReal v.val) hv hmin hne).1 _ (rational I) _ _ _ box
  refine ⟨x,⟨hx,rounded fun j ↦ (he j).trans ?_⟩,ho⟩
  have hm : Fintype.card I.L.G = I.L.m := (Fintype.card_congr I.L.e.symm).trans (Fintype.card_fin _)
  have dim : Module.finrank ℝ I.space ≤ I.n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le I.space
  rw [hm,radius]
  have npos := j.pos
  have mpos := (I.L.e.symm 0).pos
  apply Nat.cast_le.mpr
  refine Nat.mul_le_mul ?_ hd
  have h := Nat.le_mul_of_pos_right I.n mpos
  have h' := Nat.mul_le_mul_right (I.L.m-1) (show 1 ≤ I.n from npos)
  rw [Nat.mul_sub I.n] at h'
  simp only [one_mul,mul_one] at h'
  omega

def witness (c : Fractions n) : Value → Fractions n
  | .pair _ x => if x = .bit false then c else decode n x
  | _ => c

def answer (I : Presentation β) (D : ℕ) (z : Value) : Value :=
  let x := witness I.c z
  .pair (show Value from match z with | .pair a _ => a | _ => z)
    (.pair (.integerVector (left x (radius I D))) (.integerVector (right x (radius I D))))

theorem width (I : Presentation β) (D : ℕ) (v : Fractions I.n) (j) :
    right v (radius I D) j - left v (radius I D) j ≤ 2 * (I.n : ℤ) * I.L.m * D := by
  simp only [right,left,radius,Nat.cast_mul]
  linarith

theorem post (I : Presentation β) {A : Mat ℤ p I.n} {b : Vec ℤ p}
    (eq : ∀ x, region A b x ↔ I.relaxation x) (hd : μ I.space ≤ D)
    {z : Value} (h : solved A b I.c I.L z) :
    Preprocessed I D (answer I D z) := by
  obtain ⟨r,hr,post⟩ := h
  have same : region A b = I.relaxation := funext fun x ↦ propext (eq x)
  rw [same] at hr
  rcases post with ⟨rfl,rfl⟩ | ⟨v,rfl,_,hv,hm⟩
  · have bad : ¬ ∃ x, I.feasible x := by rintro ⟨x,hx⟩;exact hr _ hx.1
    exact ⟨.infeasible,_,_,rfl,hr,width I D _,⟨fun ⟨x,hx⟩ ↦ ⟨x,hx.1⟩,fun h ↦ (bad h).elim⟩,
      fun h ↦ (bad h).elim⟩
  rw [same] at hv hm
  have opt := optimalSmall I hv hd hm
  exact ⟨r,_,_,by simp [answer,witness,decode_exact, show Value.fractions v ≠ .bit false by intro h; cases h],hr,width I D v,
    ⟨fun ⟨x,hx⟩ ↦ ⟨x,hx.1⟩,fun h ↦ (opt h).imp fun _ t ↦ t.1⟩,opt⟩

end GroupOptimization.GroupConstrainedIP.Intervals
