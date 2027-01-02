import TrimodularIP.SearchCode.Reply
import TrimodularIP.SearchCode.Positions
import TrimodularIP.SearchCode.PadMass
import TrimodularIP.SearchCode.Steps

/-! # The data available at each near query of the outer search -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

/-- A chart with a computed test from a loose row, at either denominator.
The objective bound is needed only to exhibit a starting relaxed point. -/
structure LooseJob (p : ℤ) where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  T : ℕ
  v : Query n
  B : Mat ℤ n n
  D : Matrix (X.Tight (liftQ v)) (Fin n) ℤ
  z : Vec ℤ n
  H : Vec ℤ n
  full : Full X.Q
  minors : ∀ f, |(X.Q.submatrix f id).det| ≤ 3
  feasible : X.Feasible (liftQ v)
  loose : Nonempty (X.Loose (liftQ v))
  chart : X.Coordinates (liftQ v) B D z p
  test : ChartTest B (liftQ v) z p H
  circuit : ∀ r, Circuits.Circuit (columns D) (D *ᵥ r) → |H ⬝ᵥ r| ≤ 3
  nonempty : (X.Relaxed w t).Nonempty

namespace LooseJob
variable {p : ℤ} (I : LooseJob p)

theorem pos : 0 < I.m := by
  obtain ⟨i⟩ := I.loose
  exact lt_of_le_of_lt (Nat.zero_le _) i.val.isLt

def outer (extra : Value) : OuterJob :=
  ⟨I.m,I.n,I.X,I.w,I.t,I.T,.pair (.rats I.v)
    (.pair (.integerMatrix (Pad.matrix I.D)) (.pair (.integerVector I.H) extra))⟩

abbrev Near := {s : Fractions I.m // liftQ s.val ∈ I.X.Relaxed I.w I.t}

def u (s : I.Near) : Point I.n := s.property.choose

theorem query (s : I.Near) : I.X.LPQuery I.w I.t (I.u s) := s.property.choose_spec.1

theorem slack (s : I.Near) : liftQ s.val.val = I.X.slack (I.u s) :=
  s.property.choose_spec.2.symm

def positions (s : I.Near) := locate I.X I.v s.val

theorem positions_val (s : I.Near) :
    liftQ (I.positions s).val = realMat (Pad.matrix I.D) *ᵥ coordinatesOf I.B (liftQ I.v) (I.u s) :=
  locate_val I.chart (I.slack s)

def pointInput (e : Value) (s : I.Near) :=
  Value.pair (I.outer e).src (.fractions s.val)

section
variable {Ω : Type} {F : Ω → LooseJob p} {src e : Ω → Value}
    {s : ∀ i, (F i).Near}

theorem prepare (seed : Binary src (fun _ ↦ Seed.seed true))
    (h : Binary src (fun i ↦ (F i).X.encoded (F i).w))
    (ht : Binary src (fun i ↦ .rat (F i).t)) (hT : Binary src (fun i ↦ token (F i).m (F i).T))
    (hv : Binary src (fun i ↦ .rats (F i).v))
    (hd : Binary src (fun i ↦ .integerMatrix (Pad.matrix (F i).D)))
    (hh : Binary src (fun i ↦ .integerVector (F i).H))
    (he : Binary src e) : Binary src (fun i ↦ ((F i).outer (e i)).src) :=
  seed.pair (h.pair (ht.pair (hT.pair (hv.pair (hd.pair (hh.pair he))))))

abbrev source (F : Ω → LooseJob p) (e : Ω → Value) (s : ∀ i, (F i).Near) :=
  fun i ↦ (F i).pointInput (e i) (s i)

theorem arg : Binary (source F e s) (source F e s) := Act.arg _ rfl

theorem location : Binary (source F e s) (fun i ↦ .fractions ((F i).positions (s i))) := by
  have a := arg (F := F) (s := s) (e := e)
  have b := a.fst.snd
  have c := b.snd.snd.snd
  exact Binary.map a.fst.fst (b.fst.pair (c.fst.pair a.snd)) fun _ h ↦
    locateCode h.fst h.snd.fst h.snd.snd

theorem payload : Binary (source F e s) (fun i ↦ Nearby.payload (F i).X (F i).w
    (F i).t (s i).val.val) := by
  have a := arg (F := F) (s := s) (e := e)
  have b := a.fst.snd
  exact b.fst.pair (b.snd.fst.pair (Binary.map a.fst.fst a.snd fun _ h ↦ h.fractionValues))

abbrev Requests (F : Ω → LooseJob p) := (i : Ω) × (F i).Near

theorem threshold (prep : Binary src (fun i ↦ ((F i).outer (e i)).src))
    (h : Procedure (fun i : Requests F ↦ (F i.1).pointInput (e i.1) i.2)
      (fun i ↦ ((F i.1).outer (e i.1)).Tagged ((F i.1).u i.2))) :
    Procedure src (fun i ↦ ((F i).outer (e i)).accept) := by
  have seed := (arg (F := fun i : Requests F ↦ F i.1) (s := fun i ↦ i.2)
    (e := fun i ↦ e i.1)).fst.fst
  obtain ⟨q,d,k,hq⟩ := OuterJob.finishTagged
    (G := fun i : Requests F ↦ (F i.1).outer (e i.1))
    (x := fun i ↦ (F i.1).u i.2) (a := fun i ↦ i.2.val) seed h
    (fun i ↦ (F i.1).slack i.2)
  have ht : OuterJob.FractionTimed (fun i ↦ (F i).outer (e i)) :=
    ⟨q,d,k,fun i s hs ↦ hq ⟨i,s,hs⟩⟩
  exact (OuterJob.threshold_of_fractions ht (fun i ↦ (F i).pos)
    (fun i ↦ (F i).nonempty)).pre prep

end
end LooseJob
end GroupOptimization.TrimodularIP.UnitBox
