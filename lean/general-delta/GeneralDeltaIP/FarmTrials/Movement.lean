import GeneralDeltaIP.FarmTrials.Pins
import GeneralDeltaIP.MotionBox.Results
import GeneralDeltaIP.MidpointBox.Combine

/-! # Applying motion localization to the lexicographically tilted farm -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials

open Finset

variable {n s B : ℕ} {F : Farm n s} {x z : Fin n → ℤ}

theorem even_bound (lim : F.Limits B) (ok : F.Legal x) (even : ∀ i, x i % 2 = 0) :
    ∀ i, |x i| ≤ 2 * (B:ℤ) := by
  let h := fun i ↦ x i / 2
  have eq (j) : place (F.path j) h = lower (F.path j) x := by
    funext a
    rcases e : F.path j a with _ | ⟨i,b⟩
    · simp [place,lower,layer,e]
    have ev := even i
    cases b <;> simp [place,lower,layer,e,h,Stable.Box.act]
    omega
  choose w hw using fun j ↦ (ok j).1
  have yes : F.accepts h w := fun j ↦ by rw [eq]; exact hw j
  intro i
  have u := lim h w yes i
  have e := even i
  simp only [h,abs_le] at u ⊢
  omega

theorem midpoints (ok : F.Valid) : Midpoint F.Legal F.score := by
  refine Midpoint.sum (E := fun i x ↦ (F.site i).doubled (place (F.path i) x))
    (f := fun i x ↦ (F.site i).doubleScore (place (F.path i) x)) ?_
  intro i
  apply (Site.valid_midpoint (ok i)).signed
  intro j
  rcases e : F.path i j with _ | ⟨k,b⟩
  · exact Or.inl fun _ ↦ by simp [place,e]
  right
  exact ⟨k,by cases b <;> simp [place,e,Stable.Box.act]⟩

theorem tilt_midpoints (ok : F.Valid) (w : Fin n → ℤ) {m : ℤ} (pos : 0 < m) :
    Midpoint F.Legal (F.tilted w m) := by
  intro x y hx hy
  obtain ⟨e,o,b⟩ := midpoints ok hx hy
  refine ⟨e,o,?_⟩
  have sum : (∑ i, w i * x i) + (∑ i, w i * y i) =
      (∑ i, w i * evenMid x y i) + (∑ i, w i * oddMid x y i) := by
    simp only [← sum_add_distrib,← mul_add,evenMid,oddMid,half_sum]
  unfold tilted
  linarith only [sum,mul_le_mul_of_nonneg_left b pos.le]

variable {H : Type} [AddCommGroup H] [Fintype H] {t : ℕ}

theorem pinned (hit : PolyHit.HitAt H 3 t) (ok : F.Valid)
    (l : Fin s → (Fin 3 → ℤ) → H) (w : Fin n → ℤ) {m : ℤ} (pos : 0 < m)
    (even : ∀ i, x i % 2 = 0) (legalX : F.Legal x)
    (optimal : ∀ u, (∀ i, u i % 2 = 0) → F.Legal u → mark F.path l u = mark F.path l x →
      F.tilted w m u ≤ F.tilted w m x)
    (legalZ : F.Legal z) (near : ∀ i, |z i - x i| ≤ 1)
    (temp : ∀ u, F.Legal u → (∀ i, |u i - x i| ≤ 1) → F.tilted w m u ≤ F.tilted w m z) :
    ∃ T : Finset (Fin n), T.card ≤ t ∧ ∀ y, F.Legal y →
      (∀ i ∈ T, (z i - x i) * (y i - z i) ≤ 0) → F.tilted w m y ≤ F.tilted w m z := by
  let cost := fun i h ↦ m * (F.site i).score h
  have eq : val F.path cost w = F.tilted w m := by
    funext u
    simp only [val,cost,tilted,score,Site.doubleScore,lower,upper,mul_sum,mul_add]
  rw [← eq] at optimal temp ⊢
  have md := tilt_midpoints ok w pos
  rw [← eq] at md
  refine motionBox hit F.path (fun j ↦ (F.site j).feasible) cost l w ?_
    md even legalX optimal legalZ near temp
  intro i h r hh hr
  obtain ⟨a,b,c⟩ := (sortedScore (ok i)).1 hh hr
  refine ⟨a,b,?_⟩
  simpa only [cost,mul_add] using mul_le_mul_of_nonneg_left c pos.le

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials
