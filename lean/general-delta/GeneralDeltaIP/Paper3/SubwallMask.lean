import GeneralDeltaChallenges.Paper3WallSigns

/-!
# From feasible diagonal multipliers to full orientations
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {I : Type} {P Q : Submodule ℚ (I → ℚ)} {x y : I → ℚ} {s : I → Bool}

theorem neg_sign (s : I → Bool) (i : I) :
    scalar (fun j ↦ !(s j)) i = -scalar s i := by
  cases h : s i <;> simp [scalar,h]

theorem scale (s : I → Bool) (y : I → ℚ) :
    RationalWall.turn s y = scalar s * y := by
  funext i
  simp [RationalWall.turn,scalar]

theorem cancel (s : I → Bool) (y : I → ℚ) : scalar s * (scalar s * y) = y := by
  funext i
  simp [scalar]
  split <;> simp

theorem signed_sends (h : Q = P.map (RationalWall.turn s)) : Sends P Q (scalar s) := by
  intro y hy
  rw [h]
  exact ⟨y,hy,scale s y⟩

theorem back_sends (h : Q = P.map (RationalWall.turn s)) : Sends Q P (scalar s) := by
  subst Q
  rintro _ ⟨y,hy,rfl⟩
  rwa [scale,cancel]

theorem Sends.comp {R : Submodule ℚ (I → ℚ)} (f : Sends Q R x) (g : Sends P Q y) :
    Sends P R (x * y) := by
  intro z hz
  rw [mul_assoc]
  exact f _ (g _ hz)

/-- The eigenspace for -1 is cut out by successive linear polynomials.
This argument is only a completeness proof, and is not run by the test. -/
theorem isolate (stable : Sends P P x) (hy : y ∈ P) (A : Finset I) :
    ∃ z ∈ P, (∀ i, x i = -1 → z i = y i) ∧ (∀ i ∈ A, x i ≠ -1 → z i = 0) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨y,hy,fun _ _ ↦ rfl,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨z,hz,keep,zero⟩ := ih
    by_cases eq : x i = -1
    · refine ⟨z,hz,keep,?_⟩
      intro j hj ne
      exact zero j ((Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction)) ne
    let c : ℚ := -1 - x i
    have nz : c ≠ 0 := sub_ne_zero.mpr (Ne.symm eq)
    refine ⟨c⁻¹ • (x * z - x i • z),P.smul_mem _ (P.sub_mem (stable _ hz) (P.smul_mem _ hz)),?_,?_⟩
    · intro j hj
      simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,hj,keep j hj]
      rw [← sub_mul]
      exact inv_mul_cancel_left₀ nz _
    intro j hj ne
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp
    simp [zero j hj ne]

def reversed (s : I → Bool) (x : I → ℚ) : I → Bool :=
  fun i ↦ if x i = -1 then !(s i) else s i

variable [Fintype I]

theorem mask (s : I → Bool) (stable : Sends P P x) :
    P.map (RationalWall.turn (reversed s x)) = P.map (RationalWall.turn s) := by
  have flip (y : I → ℚ) (hy : y ∈ P) :
      ∃ z ∈ P, RationalWall.turn (reversed s x) z = RationalWall.turn s y ∧
        RationalWall.turn s z = RationalWall.turn (reversed s x) y := by
    obtain ⟨u,hu,keep,zero⟩ := isolate stable hy Finset.univ
    let z := y - (2:ℚ) • u
    have both (i : I) :
        RationalWall.turn (reversed s x) z i = RationalWall.turn s y i ∧
        RationalWall.turn s z i = RationalWall.turn (reversed s x) y i := by
      by_cases eq : x i = -1
      · cases h : s i <;> simp [z,reversed,eq,h,keep i eq,RationalWall.turn] <;>
          constructor <;> ring
      simp [RationalWall.turn,z,reversed,eq,zero i (Finset.mem_univ i) eq]
    exact ⟨z,P.sub_mem hy (P.smul_mem _ hu),funext fun i ↦ (both i).1,funext fun i ↦ (both i).2⟩
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,_,eq⟩ := flip y hy
    exact ⟨z,hz,eq⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,eq,_⟩ := flip y hy
  exact ⟨z,hz,eq⟩

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
