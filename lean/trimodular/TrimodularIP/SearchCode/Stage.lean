import TrimodularIP.SearchCode.LooseCharge
import TrimodularIP.SearchCode.LatticeCode
import TrimodularIP.SearchCode.Three
import TrimodularIP.SearchCode.Small

/-! # A fractional chart at the original or the shifted vertex -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

structure Stage where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  T : ℕ
  v : Query n
  full : Full X.Q
  minors : ∀ f, |(X.Q.submatrix f id).det| ≤ 3
  vertex : X.Vertex (liftQ v)
  frac : ¬ IntegralPoint (liftQ v)
  nonempty : (X.Relaxed w t).Nonempty

namespace Stage
variable (I : Stage)

def accept (out : Value) := ∃ b, out = .bit b ∧ I.X.TrialAnswer I.w I.t I.T b

abbrev loose := Nonempty (I.X.Loose (liftQ I.v))
abbrev B := Chart.basis I.vertex

def D := (frame I.vertex I.frac I.minors).choose
def z := (frame I.vertex I.frac I.minors).choose_spec.choose
def p := (frame I.vertex I.frac I.minors).choose_spec.choose_spec.choose

theorem data : I.X.Frame (liftQ I.v) I.B I.D I.z I.p :=
  (frame I.vertex I.frac I.minors).choose_spec.choose_spec.choose_spec

theorem atPrime {p : ℤ} (e : I.p = p) : I.X.Frame (liftQ I.v) I.B I.D I.z p :=
  e ▸ I.data

def H (hl : I.loose) := (Chart.loose I.data (Chart.row hl)).choose

theorem charge {p : ℤ} (hl : I.loose) (e : I.p = p) :
    ChargedBy I.X I.v I.B p (I.H hl) (Chart.row hl) :=
  e ▸ (Chart.loose I.data (Chart.row hl)).choose_spec.1

def job {p : ℤ} (hl : I.loose) (e : I.p = p) : LooseJob p :=
  ⟨I.m,I.n,I.X,I.w,I.t,I.T,I.v,I.B,I.D,I.z,I.H hl,I.full,I.minors,I.vertex.1,hl,
   (I.atPrime e).coordinates,e ▸ (Chart.loose I.data (Chart.row hl)).choose_spec.2.1,
   (Chart.loose I.data (Chart.row hl)).choose_spec.2.2,I.nonempty⟩

def prices (c : Fractions I.m) : I.X.Tight (liftQ I.v) → ℝ := liftQ c.val ∘ Subtype.val

def Good (c : Fractions I.m) :=
  I.X.OptimalPrices (liftQ I.v) I.w (I.prices c) ∧ 0 ≤ gap I.w I.t (liftQ I.v)

variable {Ω Ξ : Type} {F : Ω → Stage} {src : Ω → Value}

/-- Available registers. Auxiliary geometry does not have to be supplied. -/
structure Read (src : Ω → Value) (F : Ω → Stage) : Prop where
  seed : Binary src (fun _ ↦ Seed.seed true)
  box : Binary src (fun i ↦ (F i).X.encoded (F i).w)
  threshold : Binary src (fun i ↦ .rat (F i).t)
  trial : Binary src (fun i ↦ token (F i).m (F i).T)
  point : Binary src (fun i ↦ .rats (F i).v)

namespace Read
variable (h : Read src F)
include h

theorem pull (π : Ξ → Ω) : Read (fun i ↦ src (π i)) (fun i ↦ F (π i)) :=
  ⟨h.seed.pull π,h.box.pull π,h.threshold.pull π,h.trial.pull π,h.point.pull π⟩

theorem basis : Binary src (fun i ↦ .mat (overQ (F i).B)) :=
  Binary.map h.seed (h.box.pair h.point) fun _ a ↦
    Chart.basisCode a.fst a.snd (fun i ↦ (F i).vertex)

theorem origin : Binary src (fun i ↦ .integerVector (F i).z) :=
  Binary.map h.seed (h.basis.pair h.point) fun _ a ↦
    originCode a.fst a.snd (fun i ↦ (F i).data)

theorem prime : Binary src (fun i ↦ .rat (F i).p) :=
  Binary.map h.seed h.basis fun _ a ↦ primeCode a (fun i ↦ (F i).data)

theorem positions : Binary src (fun i ↦ .integerMatrix (Pad.matrix (F i).D)) :=
  Binary.map h.seed (h.box.pair (h.point.pair h.basis)) fun _ a ↦
    positionsCode a.fst a.snd.fst a.snd.snd (fun i ↦ (F i).data)

theorem hasLoose : Binary src (fun i ↦ .bit (decide (F i).loose)) :=
  Binary.map h.seed (h.box.pair h.point) fun _ a ↦
    anyLooseCode (X := fun i ↦ (F i).X) (x := fun i ↦ (F i).v) (slackCode a.fst a.snd)

theorem charge (hl : ∀ i, (F i).loose) :
    Binary src (fun i ↦ .integerVector ((F i).H (hl i))) :=
  Binary.map h.seed (h.box.pair (h.point.pair h.basis)) fun _ a ↦
    chargeCode a.fst a.snd.fst a.snd.snd (fun i ↦ (F i).data) hl
      (fun i ↦ (F i).charge (hl i) rfl)

theorem prepare {e : Ω → Value} {p : ℤ} (hl : ∀ i, (F i).loose) (hp : ∀ i, (F i).p = p)
    (he : Binary src e) :
    Binary src (fun i ↦ (((F i).job (hl i) (hp i)).outer (e i)).src) :=
  LooseJob.prepare (F := fun i ↦ (F i).job (hl i) (hp i)) h.seed h.box h.threshold
    h.trial h.point h.positions (h.charge hl) he

end Read
end Stage
end GroupOptimization.TrimodularIP.UnitBox
