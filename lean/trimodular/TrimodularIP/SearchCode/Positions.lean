import TrimodularIP.SearchCode.ChartCode
import TrimodularIP.Algorithm.PositionCost

/-! # Reading the query in a padded position chart with explicit denominators -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {x : Query n} {s : Fractions m}

def locate (X : UnitBox (Fin m) n) (x : Query n) (s : Fractions m) : Fractions m where
  num i := if X.slack (liftQ x) i = 0 then s.num i else
    if X.slack (liftQ x) i = 1 then (s.den i : ℤ) - s.num i else 0
  den := s.den
  pos := s.pos

theorem locate_val {D : Matrix (X.Tight (liftQ x)) (Fin n) ℤ} {B : Mat ℤ n n}
    {z : Vec ℤ n} {p : ℤ} {u : Point n}
    (h : X.Coordinates (liftQ x) B D z p) (hs : liftQ s.val = X.slack u) :
    liftQ (locate X x s).val = realMat (Pad.matrix D) *ᵥ coordinatesOf B (liftQ x) u := by
  ext i
  by_cases hi : X.slack (liftQ x) i = 0 ∨ X.slack (liftQ x) i = 1
  · let j : X.Tight (liftQ x) := ⟨i,hi⟩
    rw [← show j.val = i from rfl, Pad.same j, h.position, ← hs]
    have a := s.pos j.val
    rcases j.property with he|he
    · simp [liftQ,Fractions.val,locate,he]
    simp [liftQ,Fractions.val,locate,he]
    field_simp
  have e : (realMat (Pad.matrix D) *ᵥ coordinatesOf B (liftQ x) u) i = 0 := by
    change realVec (Pad.matrix D i) ⬝ᵥ _ = 0
    rw [Pad.zero hi]; simp
  rw [e]
  simp [liftQ,Fractions.val,locate,(not_or.mp hi).1,(not_or.mp hi).2]

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {x : ∀ i, Query (n i)}
    {w : ∀ i, Vec ℤ (n i)} {s : ∀ i, Fractions (m i)}

theorem locateCode (h : SP E (fun i ↦ (X i).encoded (w i)))
    (hx : SP E (fun i ↦ .rats (x i))) (hs : SP E (fun i ↦ .fractions (s i))) :
    SP E (fun i ↦ .fractions (locate (X i) (x i) (s i))) := by
  apply Run.both
  · refine hs.fst.len.vector fun F l hj ↦ ?_
    have a := FaceLP.slackZero (j := fun i ↦ i.2) (h.pull l) (hx.pull l) hj
    have b := slackOne (j := fun i ↦ i.2) (h.pull l) (hx.pull l) hj
    have q := (hs.fst.pull l).entry hj
    have d := (hs.snd.pull l).entry hj
    exact (a.iteQ q (b.iteQ (d.subQ q) (Run.zeroQ F))).congr
      fun i ↦ by simp [locate,apply_ite Int.cast]
  exact hs.snd

end
end GroupOptimization.TrimodularIP.UnitBox.Chart
