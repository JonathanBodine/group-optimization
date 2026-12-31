import GeneralDeltaIP.PerimeterHull.Results
import GeneralDeltaIP.PerimeterGround.Results

/-! # The partition from consecutive pairs and independent end rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}
    {C : Canvas a z s t A N f} {U : Schedule N u} {j : PairIndex J}

private theorem enlarge {P Q U W : Set V} (h : Bridge a z P Q) (hu : P ⊆ U)
    (hw : Q ⊆ W) : Bridge a z U W := by
  obtain ⟨e,⟨he,ke⟩|⟨he,ke⟩⟩ := h
  · exact ⟨e,.inl ⟨hu he,hw ke⟩⟩
  exact ⟨e,.inr ⟨hw he,hu ke⟩⟩

private theorem edge_contact (sheet : Canvas a z s t A N f) (sched : Schedule N u)
    (c : PairIndex J → ℕ → Bool) (i : PairIndex J) :
    Bridge a z (zone (layer s A) (hue A u c s t) none)
      (zone (layer s A) (hue A u c s t) (some i)) := by
  obtain ⟨_,_,lo,long,hi,_⟩ := lengths N u sched i
  have contact := sheet.endRow _ lo (by omega)
  obtain ⟨e,h⟩ := enlarge contact (U := zone (layer s A) (hue A u c s t) (some i))
    (W := zone (layer s A) (hue A u c s t) none)
    (Set.Subset.trans (by
      rintro v ⟨a,b,c,d⟩
      exact ⟨a,b,c,show t v ≤ stop u i by omega⟩)
      (hull a z N A s t f u c sheet sched i).2.2) (by
      rintro v ⟨hv,le,_⟩
      exact ⟨le,by rw [hue,dite_eq_right (fun h ↦ by have := h.1; omega)]⟩)
  exact ⟨e,h.symm⟩

private theorem partner_contact (sheet : Canvas a z s t A N f) (sched : Schedule N u)
    (j : J) : Bridge a z (base s t A u (j,false)) (base s t A u (j,true)) := by
  have fits := sched.1 j
  refine enlarge (sheet.neighbor (u (j,false)+4) (by omega) (by omega)) ?_ ?_
  all_goals
    rintro v ⟨a,b,c,d⟩
    refine ⟨a,b,?_,?_⟩ <;> simp only [start,stop,Bool.false_eq_true,↓reduceIte] <;> omega

theorem fill : Fill := by
  intro E V J a z N A s t f u c sheet sched cuts
  have ground := freeTie a z N A s t f u c sheet sched cuts
  have inside := hull a z N A s t f u c sheet sched
  refine ⟨?_,?_,edge_contact sheet sched c,?_,?_,?_⟩
  · rintro (_|i)
    · exact ground.1
    exact (inside i).1.mono (inside i).2.2
  · rintro (_|i)
    · exact ground.2
    exact pairTie a z N A s t f u c sheet sched cuts i
  · intro j
    exact enlarge (partner_contact sheet sched j) (inside _).2.2 (inside _).2.2
  all_goals
    intro e _ h
    change ¬ _ ≤ A+4 at h
    have near := sheet.small e
    unfold close at near
    rw [hue,dite_eq_right (fun h ↦ by have := h.1; omega)]

end GroupOptimization.GeneralDeltaIP.Perimeter
