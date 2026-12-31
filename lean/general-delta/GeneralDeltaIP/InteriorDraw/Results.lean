import GeneralDeltaChallenges.InteriorDraw
import GeneralDeltaIP.InteriorStars.Results

/-! # An inner grid with its labelled endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

def shift {t : ℕ} (i : Fin t) : Fin (t+4) := ⟨i.val + 2,by omega⟩

theorem shift_injective {t : ℕ} : Injective (shift (t := t)) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h : i.val + 2 = j.val + 2))

def inner (v : Vertex m) : Vertex (m+4) := (shift v.1,shift v.2)

def mark : Edge m → Edge (m+4) :=
  Sum.map (Prod.map shift shift) (Prod.map shift shift)

theorem inner_deep (v : Vertex m) : deep (inner v) := by
  simp only [deep,inner,shift]
  omega

theorem inner_injective : Injective (inner (m := m)) :=
  shift_injective.prodMap shift_injective

theorem mark_injective : Injective (mark (m := m)) :=
  (shift_injective.prodMap shift_injective).sumMap (shift_injective.prodMap shift_injective)

theorem inner_left (e : Edge m) : left (mark e) = inner (left e) := by cases e <;> rfl
theorem inner_right (e : Edge m) : right (mark e) = inner (right e) := by cases e <;> rfl

theorem draw : Draw := by
  intro m V a z eq
  choose t stars using fun v : Vertex m ↦ realStar a z eq (inner v) (inner_deep v)
  have inj : Injective t := by
    intro v w h
    apply inner_injective
    apply ends_unique (inner_deep v)
    intro e he
    rw [stars w,← h,← stars v]
    exact he
  refine ⟨mark,t,mark_injective,inj,?_⟩
  intro e
  have l := (stars (left e) (mark e)).mp (.inl (inner_left e))
  have r := (stars (right e) (mark e)).mp (.inr (inner_right e))
  have ne := inj.ne (ends_ne e)
  unfold join
  rcases l with l|l <;> rcases r with r|r
  · exact (ne (l.symm.trans r)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨r,l⟩
  exact (ne (l.symm.trans r)).elim

end GroupOptimization.GeneralDeltaIP.Interior
