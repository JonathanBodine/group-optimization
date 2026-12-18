import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Face
import Challenges.GroupConstrainedIP.LinearStatus
import Challenges.GroupConstrainedIP.InequalityData
import Challenges.GroupConstrainedIP.MatrixPromises

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

def whole (b : Vec ℤ p) : Fractions p := ⟨b,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩
def opposite (c : Fractions n) : Fractions n := ⟨-c.num,c.den,c.pos⟩

@[simp] theorem whole_val : (whole b).val = intVec ℚ b := by
  ext; simp [whole,Fractions.val,intVec]

@[simp] theorem opposite_val : (opposite w).val = -w.val := by
  ext; simp [opposite,Fractions.val,neg_div]

theorem rayVertex (ok : LPCorrect s) {X D : Fractions n} {v : Fractions p}
    (e : result s A v w = package true false (.pair (.fractions X) (.fractions D)))
    (rank : (overQ A).rank = n) : Vertex A v.val X.val := by
  have h := call_valid ok (overQ A) (intVec ℚ (clearVec v)) (intVec ℚ (clearVec w))
  unfold result at e
  dsimp only at e
  rcases h with ⟨tag,_⟩|⟨tag,_⟩|⟨tag,hx,_⟩
  · simp [tag,package] at e
  · simp [tag,package] at e
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at e
  obtain ⟨Z,ez,_,_,vert⟩ := repair_ok ok (best_zero hx) (positive v)
  have f := values (ez.symm.trans (Value.pair.inj (Value.pair.inj e).2).1)
  rw [← f]
  exact recoverVertex v (vert rank)

def region (A : Mat ℤ p n) (b : Vec ℤ p) (z : Vec ℝ n) := realMat A *ᵥ z ≤ intVec ℝ b

theorem improving {d c : Vec ℝ n} (hd : realMat A *ᵥ d ≤ 0)
    (hc : c ⬝ᵥ d < 0) : LinearReply.Improving (region A b) c d := by
  refine ⟨hc,fun x hx t ht ↦ ?_⟩
  unfold region
  rw [mulVec_add,mulVec_smul]
  exact (add_le_of_nonpos_right (smul_nonpos_of_nonneg_of_nonpos ht hd)).trans hx

def step (m : ℕ) (D : Fractions n) := m • clearVec D

theorem stepCoord (m : ℕ) (D : Fractions n) (j) :
    (step m D j : ℚ) = m * (∏ i, (D.den i : ℚ)) * D.val j := by
  have h := congrFun (cleared D) j
  simp only [intVec,Pi.smul_apply,smul_eq_mul,factor,Nat.cast_prod] at h
  simp [step,h,mul_assoc]

variable {G : Type} [AddCommGroup G] [Fintype G]
theorem unbounded (L : Labelling.{0} n) {X D : Fractions n}
    (hx : overQ A *ᵥ X.val ≤ intVec ℚ b) (hd : overQ A *ᵥ D.val ≤ 0)
    (hc : 0 < -w.val ⬝ᵥ D.val) :
    (LinearReply.unbounded X D (step L.m D)).Correct (region A b) w.val L.γ := by
  have hm : L.m = Fintype.card L.G := (Fintype.card_fin _).symm.trans (Fintype.card_congr L.e)
  have hf := real_feasible (A := A) hx
  rw [cast_int] at hf
  have lt : toReal w.val ⬝ᵥ toReal D.val < 0 := by
    rw [cast_dot,← Rat.cast_zero,Rat.cast_lt]
    rwa [neg_dotProduct,neg_pos] at hc
  have hb := real_direction (A := A) hd
  refine ⟨hf,improving hb lt,hm ▸ stepCoord _ D,?_,?_⟩
  · have hp : 0 < (L.m : ℝ) * (factor D : ℝ) :=
      mul_pos (by exact_mod_cast (L.e.symm 0).pos) (by exact_mod_cast positive D)
    have he : intVec ℝ (step L.m D) = ((L.m : ℝ) * (factor D : ℝ)) • toReal D.val := by
      ext j
      simpa [intVec,ratVec,toReal,factor] using congrArg (fun x : ℚ ↦ (x : ℝ)) (stepCoord L.m D j)
    rw [he]
    apply improving
    · rw [mulVec_smul]; exact smul_nonpos_of_nonneg_of_nonpos hp.le hb
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hp lt
  change Distance.label L.γ (L.m • clearVec D) = 0
  rw [map_nsmul,hm,card_nsmul_eq_zero]

end GroupOptimization.GroupConstrainedIP.Certificates
