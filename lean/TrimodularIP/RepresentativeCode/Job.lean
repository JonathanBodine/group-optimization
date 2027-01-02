import TrimodularIP.RepresentativeCode.Forms
import TrimodularIP.RepresentativeCode.TrialCode
import TrimodularIP.RepresentativeCode.Correct

/-! # The deterministic LP search and witness lift in one round -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit

/-- The character and the price lower bound occur in the correctness
proofs only. The integer box may be a cleared rational box. -/
structure Job where
  m : ℕ
  n : ℕ
  p : ℕ
  d : Fin p
  A : Mat ℚ n m
  I : Finset (Fin n)
  S : Finset (Fin n)
  r : Fin n → ℤ
  h : Fin n → ℤ
  b : Fin n → ℚ
  δ : ℚ
  β : ℝ
  x : Fin n → ℤ
  P : ColoringProblem (image A) I p r h S (charge b) δ β
  prices : ∀ y ∈ project (image A) I, 0 ≤ y → 0 ≤ charge b y
  nonneg : 0 ≤ x
  member : realVec x ∈ project (image A) I

namespace Job

variable (J : Job)

abbrev Color := Fin J.n → Fin J.p

abbrev V := image J.A

abbrev U := project J.V J.I

abbrev W := inside J.U J.S

def T := equations (exteriorUnit _ J.I J.P.unit)

theorem tu : J.T.IsTotallyUnimodular := equationsTU _

theorem space : null J.T = J.U :=
  (equationsNull _).trans (image_erased J.A J.I)

theorem ker : J.T *ᵥ J.x = 0 :=
  Toolkit.null_iff.mp (J.space.symm ▸ J.member)

def L := liftMatrix J.A J.I J.P.unit

def G (c : J.Color) := computed J.I J.L J.r c

theorem forms {c : J.Color} (hc : Valid J.V J.I c) : ColorForms J.V J.I J.r c (J.G c) :=
  computed_spec J.P.toColoringSetup hc

def opt (c : J.Color) := optimize J.tu J.nonneg (J.G c J.d)

theorem best (c : J.Color) : BestBox J.T 0 0 (-J.x) J.x (J.G c J.d) (J.opt c) :=
  optimize_spec J.tu J.nonneg _

def witness (c : J.Color) :=
  findTrial (trials J.tu J.ker (J.best c)) J.S (charge J.b) J.δ (J.G c J.d)

def fresh (c : J.Color) := J.L *ᵥ J.witness c

def Done (c : J.Color) := Bound J.U J.x (J.G c J.d) J.S (charge J.b) J.δ

theorem witness_spec {c : J.Color} (hc : Valid J.V J.I c) :
    (J.witness c = 0 ∧ J.Done c) ∨
      Cheap J.W (charge J.b) J.δ (J.witness c) ∧ J.G c J.d ⬝ᵥ J.witness c ≠ 0 := by
  have hb : ∀ y ∈ null J.T, 0 ≤ y → 0 ≤ charge J.b y := J.space.symm ▸ J.prices
  have hg : ∀ q, Circuits.Circuit (null J.T) q → |J.G c J.d ⬝ᵥ q| ≤ 3 := by
    rw [J.space]
    exact fun _ ↦ J.P.color_bound hc (J.forms hc J.d)
  have e := findTrial_spec J.tu J.ker J.P.prices.pos hb hg (J.best c) J.S
  rw [J.space] at e
  exact e

theorem done {c : J.Color} (hc : Valid J.V J.I c) (he : J.witness c = 0) : J.Done c := by
  rcases J.witness_spec hc with h|⟨_,h⟩
  · exact h.2
  exact (h (by rw [he,dotProduct_zero])).elim

theorem fresh_spec {c : J.Color} (hc : Valid J.V J.I c) :
    realVec (J.fresh c) ∈ J.V ∧ (∀ i, |J.fresh c i| ≤ 1) ∧ hide J.I (J.fresh c) = J.witness c ∧
      (J.witness c = 0 ∨ Cheap J.W (charge J.b) J.δ (J.witness c)) := by
  rcases J.witness_spec hc with ⟨h,_⟩|⟨hq,_⟩
  · simp [fresh,h]
    ext; simp [hide]
  obtain ⟨hv,he⟩ := liftCircuit J.A J.I J.P.unit (circuit_inside hq.circuit)
  exact ⟨hv.elementary.mem,J.P.unit.unit _ hv,he,.inr hq⟩

theorem fresh_error {c : J.Color} (hc : Valid J.V J.I c) (he : J.witness c ≠ 0) :
    colorRow J.I J.r c J.d ⬝ᵥ J.fresh c ≠ 0 := by
  rw [← (J.forms hc J.d).eval (J.fresh_spec hc).1,(J.fresh_spec hc).2.2.1]
  exact ((J.witness_spec hc).resolve_left (fun h ↦ he h.1)).2

end Job

end GroupOptimization.TrimodularIP.RepresentativeCode
