import GeneralDeltaIP.Paper3.WallProgramReach
import GeneralDeltaIP.TrackWall.Results

/-! # Scanning actual sites and links of the wall -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Wiring

open BinaryCode

variable {m v n : ℕ}

open Tracks

def link (p q : Grid.Vertex (2*m)) :=
    (p.1.val+1 = q.1.val ∧ p.2.val = q.2.val) ∨
    (p.1.val = q.1.val ∧ p.2.val+1 = q.2.val ∧ (p.1.val+p.2.val)%2 = 1)

section
variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {a b : ∀ i, Fin (n i) → Fin (v i)}
    {X K : ∀ i, Set (Fin (n i))} {A B : ∀ i, Set (Fin (v i))}
    {x y : ∀ i, Fin (v i)} {e : ∀ i, Fin (n i)}

theorem parityCode (d : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ .bit (decide (m i % 2 = 0)) := by
  refine ((d.add (Run.one E)).any (R := fun i j ↦ j.val+j.val = m i)
    (fun _ l j ↦ (j.add j).eq (d.pull l))).iff fun i ↦ ?_
  constructor
  · rintro ⟨j,h⟩
    omega
  exact fun h ↦ ⟨⟨m i/2,by omega⟩,by simp; omega⟩

theorem pointCode {x y : Ω → ℕ} (d : SP E fun i ↦ .idx (m i))
    (p : SP E fun i ↦ .idx (x i)) (q : SP E fun i ↦ .idx (y i)) :
    SP E fun i ↦ .bit (decide (Point (m i) (x i) (y i))) := by
  have one := Run.one E
  have two := (Run.const E 2).mul d
  have test := (parityCode d).ite one two
  exact ((one.le p).conj ((p.le two).conj ((one.le q).conj ((q.le d).conj
    (((p.eq one).conj (q.eq one)).neg.conj ((q.eq d).conj (p.eq (test.congr
      (y := fun i ↦ .idx (if m i % 2 = 0 then 1 else 2*m i)) fun i ↦ by split <;> rfl))).neg))))).iff
      fun _ ↦ Iff.rfl

theorem linkCode {p q : ∀ i, Grid.Vertex (2*m i)}
    (x : SP E fun i ↦ .idx (p i).1.val) (y : SP E fun i ↦ .idx (p i).2.val)
    (z : SP E fun i ↦ .idx (q i).1.val) (t : SP E fun i ↦ .idx (q i).2.val) :
    SP E fun i ↦ .bit (decide (link (m := m i) (p i) (q i))) := by
  exact ((((x.add (Run.one E)).eq z).conj (y.eq t)).disj
    ((x.eq z).conj (((y.add (Run.one E)).eq t).conj (parityCode (x.add y)).neg))).iff
      fun i ↦ by unfold link; omega

theorem someSite {P : ∀ i, Grid.Vertex (2*m i) → Prop} [∀ i p, Decidable (P i p)] (d : SP E fun i ↦ .idx (m i))
    (body : ∀ {Τ : Type} {D : Env Τ} (f : Τ → Ω) (p : ∀ j, Grid.Vertex (2*m (f j))),
      Machine.Lift D E f → (SP D fun i ↦ .idx (p i).1.val) →
      (SP D fun i ↦ .idx (p i).2.val) → SP D fun i ↦ .bit (decide (P (f i) (p i)))) :
    SP E fun i ↦ .bit (decide (∃ p : Site (m i), P i p.val)) := by
  have size := ((Run.const E 2).mul d).add (Run.one E)
  refine (size.any (R := fun i x ↦ ∃ y : Fin (2*m i+1),
    Point (m i) x.val y.val ∧ P i (x,y)) ?_).iff ?_
  · intro _ l x
    refine (size.pull l).any (R := fun i y ↦
      Point (m i.1) i.2.val y.val ∧ P i.1 (i.2,y)) fun D t y ↦ ?_
    exact (pointCode (d.pull (t.trans l)) (x.pull t) y).conj
      (body (D := D) (fun i ↦ i.1.1) (fun i ↦ (i.1.2,i.2)) (t.trans l) (x.pull t) y)
  intro i
  constructor
  · rintro ⟨x,y,h,hp⟩
    exact ⟨⟨(x,y),h.1,h.2.2⟩,hp⟩
  rintro ⟨p,h⟩
  exact ⟨_,_,(wallPoints _).1 p,h⟩

theorem readBag {R : ∀ i, Grid.Vertex (m i) → Set (Fin (v i))}
    {p : ∀ i, Grid.Vertex (m i)} (s : SP E fun i ↦ bags (R i))
    (x : SP E fun i ↦ .idx (p i).1.val) (y : SP E fun i ↦ .idx (p i).2.val) :
    SP E fun i ↦ .mask (R i (p i)).toFinset :=
  (s.get (i := fun i ↦ (p i).1) x).get (i := fun i ↦ (p i).2) y

end

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
