import TrimodularIP.SearchCode.FractionSearch

/-!
# Rational LP displays for Lemma 3.1

Each augmented row stores the right hand side first. The machine can
clear that whole row in one call to Paper II's denominator routine.
The proof of equality of projected sets works on real feasible points.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Margin

open Matrix Polyhedra IP GroupSFM.Machine GroupConstrainedIP.Certificates

namespace Shadow

variable {k : ℕ}

/-- Arbitrary exact presentations of the rows, including unreduced fractions. -/
structure Presentation (P : Shadow k) where
  row : Fin P.m → Fractions (P.n + 1)
  rhs : ∀ i, (row i).val 0 = P.b i
  coeff : ∀ i j, (row i).val j.succ = P.A i j

namespace Presentation

variable {P : Shadow k}

/-- One presentation always exists, even if there are no inequalities. -/
def canonical (P : Shadow k) : Presentation P := by
  let a (i : Fin P.m) : Query (P.n + 1) := Fin.cons (P.b i) (P.A i)
  let r : Fin P.m → Fractions (P.n + 1) := fun i ↦
    ⟨fun j ↦ (a i j).num, fun j ↦ (a i j).den, fun j ↦ (a i j).den_pos⟩
  have val (i j) : (r i).val j = a i j := Rat.num_div_den _
  exact ⟨r,fun i ↦ by rw [val]; rfl,fun i j ↦ by rw [val]; simp [a]⟩

variable (p : Presentation P)

/-- The lengths of the two arrays give the row and projection counts.
The variable count remains explicit for the zero-row case. -/
def encode : Value :=
  .pair (.idx P.n) (.pair (.vec P.m fun i ↦ .fractions (p.row i))
    (.vec k fun j ↦ .idx (P.coord j).val))

def scaled : Shadow k where
  m := P.m
  n := P.n
  A := Matrix.of fun i j ↦ (clearVec (p.row i) j.succ : ℚ)
  b := fun i ↦ (clearVec (p.row i) 0 : ℚ)
  coord := P.coord

theorem integral : p.scaled.Integral :=
  ⟨fun i j ↦ ⟨clearVec (p.row i) j.succ,rfl⟩,fun i ↦ ⟨clearVec (p.row i) 0,rfl⟩⟩

theorem factor_eq (i : Fin P.m) (j : Fin (P.n+1)) :
    (clearVec (p.row i) j : ℚ) = (factor (p.row i) : ℚ) * (p.row i).val j :=
  congrFun (cleared (p.row i)) j

theorem row_iff (i : Fin P.m) (x : Point P.n) :
    (realMatrix p.scaled.A *ᵥ x) i ≤ liftQ p.scaled.b i ↔
    (realMatrix P.A *ᵥ x) i ≤ liftQ P.b i := by
  have ha : realMatrix p.scaled.A i = (factor (p.row i) : ℝ) • realMatrix P.A i := by
    funext j
    change Fin P.n at j
    change ((↑(clearVec (p.row i) j.succ) : ℚ) : ℝ) =
      (factor (p.row i) : ℝ) * (P.A i j : ℝ)
    rw [p.factor_eq i j.succ,p.coeff,Rat.cast_mul,Rat.cast_natCast]
  have hb : liftQ p.scaled.b i = (factor (p.row i) : ℝ) * liftQ P.b i := by
    change ((↑(clearVec (p.row i) 0) : ℚ) : ℝ) =
      (factor (p.row i) : ℝ) * (P.b i : ℝ)
    rw [factor_eq,p.rhs,Rat.cast_mul,Rat.cast_natCast]
  have hp : (0 : ℝ) < factor (p.row i) := by exact_mod_cast positive (p.row i)
  change realMatrix p.scaled.A i ⬝ᵥ x ≤ _ ↔ _
  rw [ha,hb]
  change ((factor (p.row i) : ℝ) • realMatrix P.A i) ⬝ᵥ x ≤ _ ↔ _
  rw [smul_dotProduct,smul_eq_mul]
  exact mul_le_mul_iff_right₀ hp

theorem points_eq : p.scaled.points = P.points := by
  ext w
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x,fun i ↦ (p.row_iff i x).mp (h i),rfl⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨x,fun i ↦ (p.row_iff i x).mpr (h i),rfl⟩

/-- Form the ordinary integral display, including its original projection. -/
theorem program {Ω : Type} {E : Env Ω} {k : Ω → ℕ} {A : ∀ i, Shadow (k i)}
    {r : ∀ i, Presentation (A i)}
    (h : SP E (fun i ↦ (r i).encode)) :
    SP E (fun i ↦ (r i).scaled.encode) := by
  refine h.fst.both (Run.both (P := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) ?_ h.snd.snd))
  · refine h.snd.fst.len.vec fun D t hj ↦ ?_
    have row := (h.snd.fst.pull t).get (i := fun i ↦ i.2) hj
    exact (clearProgram (v := fun i : Steps (fun j ↦ (A j).m) ↦ (r i.1).row i.2) row).tailQ
  refine h.snd.fst.len.vector fun D t hj ↦ ?_
  have row := (h.snd.fst.pull t).get (i := fun i ↦ i.2) hj
  exact (clearProgram (v := fun i : Steps (fun j ↦ (A j).m) ↦ (r i.1).row i.2) row).entry (j := fun _ ↦ 0) (Run.zero D)

end Presentation
end Shadow

end GroupOptimization.TrimodularIP.Margin
