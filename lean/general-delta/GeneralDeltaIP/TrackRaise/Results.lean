import GeneralDeltaChallenges.TrackMobile
import GeneralDeltaIP.TrackWall.Results

/-! # Lifting an assignment of two adjacent columns to a common height -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

theorem raise : Raise := by
  rintro R r D x X f w ⟨fixed,sites,steps⟩ level
  have assign (b i P) (near : close 1 (height P) (height (owner D (x i))))
      (c : Bool) (eq : X b P = leftSlot (owner D (x i)) + if c then 0 else 1) :
      (X b P, f (height P) (X b P)) =
        (leftSlot (owner D (x i)) + if c then 0 else 1,w i) := by
    refine Prod.ext eq (level i (X b P) (height P) ⟨?_,near⟩)
    rw [eq]
    split <;> unfold close <;> omega
  refine ⟨?_,?_,?_⟩
  · intro b P h
    dsimp only
    rw [fixed b P h]
  · intro b i P eq
    refine assign b i P ?_ (b i) (sites b i P eq)
    rw [eq]
    change close 1 (height P) (height P)
    unfold close
    omega
  intro b i e j eq
  have same : owner D (x i) = lo r e := by rw [eq]; rfl
  have bot : close 1 (height (lo r e)) (height (owner D (x i))) := by
    rw [same]
    unfold close
    omega
  have top : close 1 (height (hi r e)) (height (owner D (x i))) := by
    rw [same]
    have step := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
    unfold close height
    omega
  rcases steps b i e j eq with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl ⟨assign b i _ bot false h,assign b i _ top true k⟩
  exact Or.inr ⟨assign b i _ bot true h,assign b i _ top false k⟩

end GroupOptimization.GeneralDeltaIP.Tracks
