import TrimodularIP.SearchCode.Three
import TrimodularIP.SearchCode.LooseCharge
import TrimodularIP.FallbackCode.Transport
import TrimodularIP.SupportCode.Tight

/-! # Infeasibility certificates on the original unpadded price system -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {v : Point n} {D : Matrix (X.Tight v) (Fin n) ℤ}
    {κ : Type} {F : Matrix κ (Fin n) ℝ} {γ H : Vec ℤ n} {z : Point n} {T : ℕ}

theorem same_charge (hg : MassRows D F γ) (hh : MassRows D F H) (r : Vec ℤ n) :
    Charged γ r ↔ Charged H r := by
  obtain ⟨i⟩ := hg.loose
  obtain ⟨a,ha⟩ := Sites.residue_eval hg.rounding r i
  obtain ⟨b,hb⟩ := Sites.residue_eval hh.rounding r i
  have eq : γ ⬝ᵥ r + 3*a = H ⬝ᵥ r + 3*b := by exact_mod_cast ha.symm.trans hb
  unfold Charged
  omega

theorem prices_extend (hg : MassRows D F γ) (hh : MassRows D F H)
    {c : X.Tight v → ℝ} (h : Prices D γ z T c) :
    Prices (Pad.matrix D) H z T (SupportCode.pad c) := by
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,?_,?_⟩
  · change 0 ≤ SupportCode.pad c i
    unfold SupportCode.pad
    split
    · exact h.lower _
    exact le_rfl
  · unfold SupportCode.pad
    split
    · exact h.upper _
    exact zero_le_one
  · rw [SupportCode.pad_eval]; exact h.budget
  intro r hr hc
  rw [realVec_mulVec,SupportCode.pad_eval,← realVec_mulVec]
  exact h.cover r ((FallbackCode.padded_ray hg.identityRows).mp hr)
    ((same_charge hg hh r).mpr hc)

/-- Manuscript data for one invocation of Lemma 3.4. Neither the real
loss nor its certificates are part of the input registers. -/
structure InnerInput (T : ℕ) where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  u : Fractions n
  v : Query n
  B : Mat ℤ n n
  D : Matrix (X.Tight (liftQ v)) (Fin n) ℤ
  z : Vec ℤ n
  γ : Vec ℤ n
  L : Point n →ₗ[ℝ] ℝ
  valid : X.Admissible
  query : X.LPQuery w t (liftQ u.val)
  vertex : X.Vertex (liftQ v)
  basis : ∃ b, B = X.basis (liftQ v) b
  chart : X.Coordinates (liftQ v) B D z 3
  rows : MassRows D (X.slabs (liftQ v) B) γ
  cone : ConePrice D L
  loss : L (coordinatesOf B (liftQ v) (liftQ u.val)) ≤ 2
  target : ∀ y : Vec ℤ n, InQ3 D (X.slabs (liftQ v) B) (realVec y) →
    TargetResidue γ y → L (realVec y) ≤ 1 → ∃ x, X.Qualifies w t x

namespace InnerInput
variable (I : InnerInput T)

theorem frame : I.X.Frame (liftQ I.v) I.B I.D I.z 3 := by
  refine ⟨original_bounds I.valid.minors,?_,I.chart.origin,I.chart.denom,I.chart.prime,
    I.chart.det,I.chart.positions,I.chart.tu,I.chart.identity,I.chart.congruence⟩
  obtain ⟨b,hb⟩ := I.basis
  rw [hb]
  exact (I.X.tight_selection _).trans fun i ↦ ⟨b i,1,abs_one,fun _ ↦ (one_mul _).symm⟩

theorem loose : Nonempty (I.X.Loose (liftQ I.v)) := I.rows.loose

def charge := (Chart.loose I.frame (Chart.row I.loose)).choose

theorem test : ChartTest I.B (liftQ I.v) I.z 3 I.charge :=
  (Chart.loose I.frame (Chart.row I.loose)).choose_spec.2.1

theorem mass : MassRows I.D (I.X.slabs (liftQ I.v) I.B) I.charge :=
  (Chart.mass I.frame (Chart.loose I.frame (Chart.row I.loose)).choose_spec.1 I.test).1

def encode : Option (Vec ℤ I.n ⊕ Vec ℤ I.m) → Value
  | some (.inl x) => withResult (.pair (.bit true) (.integerVector x))
  | some (.inr a) => withResult (.pair (.bit false) (.integerVector a))
  | none => noResult

def answer (out : Value) := ∃ o, out = I.encode o ∧
  I.X.InnerAnswer (liftQ I.u.val) I.w I.t I.D I.γ
    (coordinatesOf I.B (liftQ I.v) (liftQ I.u.val)) T o

theorem certificate (h : ¬ ∃ c, Prices (Pad.matrix I.D) I.charge
    (coordinatesOf I.B (liftQ I.v) (liftQ I.u.val)) T c) : I.answer noResult := by
  have no : ¬∃ c, Prices I.D I.γ (coordinatesOf I.B (liftQ I.v) (liftQ I.u.val)) T c := by
    rintro ⟨c,hc⟩
    exact h ⟨_,prices_extend I.rows I.mass hc⟩
  refine ⟨none,rfl,no,fun R hR hT ↦ ?_⟩
  obtain ⟨y,hq,hr,hc⟩ := hR.exists_target I.rows (I.chart.in_slab I.query.1) I.cone I.loss hT no
  exact I.target y hq hr hc

end InnerInput
end GroupOptimization.TrimodularIP.UnitBox
