import GeneralDeltaIP.Paper6.PotentialRound

/-! # The union of rounding lists contains a best feasible point for every query -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n m g d K : ℕ} {C : Stable.Box.System (Fin n)} {w : Fin n → ℤ}

def Captures (g d : ℕ) (C : Stable.Box.System (Fin n)) (w : Fin n → ℤ)
    (X : Candidates n) : Prop :=
  (∀ a ∈ X, a.ok → holds C a.x) ∧
    ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : (Fin n → ℤ) → H),
      Fintype.card H ≤ g → Local d f →
      ∀ x, holds C x → ∃ a ∈ X, a.ok ∧ f a.x = f x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ a.x

theorem attain {H : Type} (f : (Fin n → ℤ) → H) (w : Fin n → ℤ) {x : Fin n → ℤ}
    (hx : holds C x) :
    ∃ y, holds C y ∧ f y = f x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ y ∧
      ∀ z, holds C z → f z = f y → tilt C.k w ⬝ᵥ z ≤ tilt C.k w ⬝ᵥ y := by
  have finite : {z | holds C z ∧ f z = f x}.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(C.k : ℤ)) (C.k : ℤ))).subset
      (fun _ h i _ ↦ bounds h.1 i)
  have mem (y) : y ∈ finite.toFinset ↔ holds C y ∧ f y = f x := Set.Finite.mem_toFinset _
  have xx := (mem x).mpr ⟨hx,rfl⟩
  obtain ⟨y,hy,opt⟩ := exists_max_image finite.toFinset (fun z ↦ tilt C.k w ⬝ᵥ z) ⟨x,xx⟩
  have ok := (mem y).mp hy
  have small (z) (hz : holds C z) : restricts C.k z := by
    intro i
    have h := bounds hz i
    rw [abs_le]
    omega
  exact ⟨y,ok.1,ok.2,le_of_not_gt fun gt ↦ (opt x xx).not_gt
    ((gridDigits C.k w).2 _ _ (small _ ok.1) (small _ hx) gt),
    fun z h e ↦ opt z ((mem z).mpr ⟨h,e.trans ok.2⟩)⟩

def Pins (g d K : ℕ) := ∀ (H : Type) [AddCommGroup H] [Fintype H],
  Fintype.card H ≤ g → PolyHit.HitAt H d K

theorem combine {b : Fin m → Literal (Fin n) → ℤ} {t : Fin m → Fin n → ℤ}
    {v : Fin m → Candidates n}
    (pin : Pins g d K)
    (enum : ∀ x, holds C x → ∀ P : Finset (Literal (Fin n)), P.card ≤ K →
      ∃ j, b j = limits C x P)
    (lp : ∀ j, (∃ x, region C (b j) x) → best C (b j) (tilt C.k w) (grid (t j)))
    (ok : ∀ j, Includes g d C w (t j) (v j)) :
    Captures g d C w (List.ofFn v).flatten := by
  constructor
  · intro a ha
    obtain ⟨Y,hy,h⟩ := List.mem_flatten.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact (ok j).1 a h
  intro H add fin f size loc x hx
  obtain ⟨y,good,eq,le,top⟩ := attain f w hx
  have feasibleY := lifted_region good
  obtain ⟨P,bound,hit⟩ := cover (pin H size) loc (gridDigits C.k w).1 good top
    (bestExists _ _ _ ⟨_,feasibleY⟩)
  obtain ⟨j,hj⟩ := enum y good P bound
  have branch : best C (limits C y P) (tilt C.k w) (grid (t j)) := by
    rw [← hj]
    exact lp j ⟨_,hj.symm ▸ relax feasibleY P⟩
  obtain ⟨a,mem,yes,label,bd⟩ := (ok j).2 f size loc y good (hit _ branch)
  exact ⟨a,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩,yes,label.trans eq,le.trans bd⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
