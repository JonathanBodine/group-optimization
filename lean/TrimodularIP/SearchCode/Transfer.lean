import TrimodularIP.SearchCode.Certify

/-! # Transfer, rebuilding the chart at the first third of a failed odd step -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Stage

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable {I : Stage} {c : Fractions I.m} {r : Vec ℤ I.n}

def fails (I : Stage) (r : Vec ℤ I.n) :=
  ¬ I.X.Feasible (pointAt I.B (liftQ I.v) (realVec r))

namespace Odd
variable (h : I.Odd c r)

def moved (h : I.Odd c r) (hf : I.fails r) : Stage where
  m := I.m
  n := I.n
  X := I.X
  w := I.w
  t := I.t
  T := I.T
  v := Chart.step I.B I.v r (1/3)
  full := I.full
  minors := I.minors
  vertex := by
    rw [thirdStep I.data.nonsing]
    exact (I.atPrime h.two).coordinates.third_vertex (I.job h.loose h.two).test
      I.vertex.1 h.ray h.optimal.1 hf
  frac := by
    rw [thirdStep I.data.nonsing]
    obtain ⟨i,_⟩ := (I.atPrime h.two).coordinates.shift_thirds h.ray
    exact not_integral_of_loose i
  nonempty := I.nonempty

theorem moved_loose (hf : I.fails r) : (h.moved hf).loose := by
  change Nonempty (I.X.Loose (liftQ (Chart.step I.B I.v r (1/3))))
  rw [thirdStep I.data.nonsing]
  obtain ⟨i,_⟩ := (I.atPrime h.two).coordinates.shift_thirds h.ray
  exact ⟨i⟩

include h in
theorem denom_thirds {v : Point I.n} {C : Mat ℤ I.n I.n}
    {D : Matrix (I.X.Tight v) (Fin I.n) ℤ} {z : Vec ℤ I.n} {p : ℤ}
    (e : v = thirdShift I.B (liftQ I.v) r) (g : I.X.Coordinates v C D z p) : p = 3 := by
  subst v
  exact (I.atPrime h.two).coordinates.shift_denominator h.ray g

theorem moved_three (hf : I.fails r) : (h.moved hf).p = 3 :=
  h.denom_thirds (thirdStep I.data.nonsing I.v r) (h.moved hf).data.coordinates

theorem moved_certified (hf : I.fails r) (hn : ¬ I.smallGap c r) :
    ((h.moved hf).job (h.moved_loose hf) (h.moved_three hf)).Certified := by
  obtain ⟨hd,hg⟩ := h.gap_ok hn
  apply (h.moved hf).certify _ _ h.good.1 hg hd
  change I.X.lostMass (liftQ I.v) (liftQ (Chart.step I.B I.v r (1/3))) (I.prices c) ≤ I.δ c r
  rw [thirdStep I.data.nonsing]
  exact ((I.atPrime h.two).coordinates.lost_shift h.ray _).le

end Odd

variable {Ω : Type} {F : Ω → Stage} {src : Ω → Value}
    {c : ∀ i, Fractions (F i).m} {r : ∀ i, Vec ℤ (F i).n}

theorem Read.transfer (h : Read src F) (run : FallbackCode.Fallback)
    (hr : Binary src (fun i ↦ .integerVector (r i)))
    (ho : ∀ i, (F i).Odd (c i) (r i)) (hf : ∀ i, (F i).fails (r i))
    (hn : ∀ i, ¬ (F i).smallGap (c i) (r i)) :
    Procedure src (fun i ↦ (F i).accept) := by
  let G := fun i ↦ (ho i).moved (hf i)
  have v : Binary src (fun i ↦ .rats (G i).v) :=
    Binary.map h.seed (h.basis.pair (h.point.pair hr)) fun _ g ↦
      thirdCode g.fst g.snd.fst g.snd.snd (fun i ↦ (F i).data.nonsing)
  have hg : Read src G := ⟨h.seed,h.box,h.threshold,h.trial,v⟩
  exact hg.three run (fun i ↦ (ho i).moved_loose (hf i))
    (fun i ↦ (ho i).moved_three (hf i))
    (fun i ↦ (ho i).moved_certified (hf i) (hn i))

end GroupOptimization.TrimodularIP.UnitBox.Stage
