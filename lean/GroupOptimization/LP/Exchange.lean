import GroupOptimization.LP.Price

/-!
# Optimizing a secondary objective by conformal exchange

Given two feasible points, each weighted summand of the lifted
difference can be added at the first point and subtracted at the
second. At a perturbed optimum all these summands have nonpositive
price. If both endpoints are optimal, each price is zero.
-/

namespace GroupOptimization.LP

open Circuits Matrix

section
variable {ι : Type} {u v w : ι → ℝ}

private theorem combine (hu : Conforms u w) (hv : Conforms v w) : Conforms (u + v) w := by
  intro i
  rw [Pi.add_apply, add_mul]
  exact ⟨fun hi ↦ by rw [(hu i).1 hi, (hv i).1 hi, add_zero], add_nonneg (hu i).2 (hv i).2⟩

private theorem together {l : List (Term ι)} (h : ∀ t ∈ l, Conforms t.value w) :
    Conforms (total l) w := by
  induction l with
  | nil => simp [Conforms]
  | cons t l ih =>
    rw [total_cons]
    exact combine (h _ List.mem_cons_self) (ih fun _ ht ↦ h _ (List.mem_cons_of_mem _ ht))

private theorem apart {l : List (Term ι)} (h : ∀ t ∈ l, Conforms t.value w)
    {t : Term ι} (ht : t ∈ l) : Conforms (total l - t.value) w := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    have hh (b) (hb : b ∈ l) := h b (List.mem_cons_of_mem a hb)
    rw [total_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [add_sub_cancel_left]
      exact together hh
    rw [add_sub_assoc]
    exact combine (h _ List.mem_cons_self) (ih hh ht)

/-- Residual conformality holds for any summand, including repetitions. -/
theorem residual [Fintype ι] {U : Submodule ℝ (ι → ℝ)}
    {l : List (Term ι)} (h : Decomposes U w l) {t : Term ι} (ht : t ∈ l) :
    Conforms (w - t.value) w := by
  have hp := apart (fun _ ht ↦ h.conforms ht) ht
  rwa [h.sum] at hp

private theorem box {i : ι} {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b)
    (hh : y - x = 0 → u i = 0) (hh' : 0 ≤ u i * (y - x))
    (hr : 0 ≤ (y - x - u i) * (y - x)) : x + u i ≤ b ∧ y - u i ≤ b := by
  rcases lt_trichotomy (y-x) 0 with h | h | h
  · have h₁ := nonpos_of_mul_nonneg_left hh' h
    have h₂ := nonpos_of_mul_nonneg_left hr h
    constructor <;> linarith
  · rw [hh h, add_zero, sub_zero]
    exact ⟨hx, hy⟩
  have h₁ := nonneg_of_mul_nonneg_left hh' h
  have h₂ := nonneg_of_mul_nonneg_left hr h
  constructor <;> linarith

end

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {c : Fin n → ℤ}
variable {x y : Fin n → ℝ} {l : List (Term (Slot m n))} {t : Term (Slot m n)}

def poly (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | realMat A *ᵥ x ≤ b}

def Maximal (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (c : Fin n → ℤ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ poly A b ∧ ∀ y ∈ poly A b, realVec c ⬝ᵥ y ≤ realVec c ⬝ᵥ x

theorem exchange (hx : x ∈ poly A b) (hy : y ∈ poly A b)
    (h : Decomposes (columns (frame A c)) (lift A c y - lift A c x) l) (ht : t ∈ l) :
    ∃ d, lift A c d = t.value ∧ x + d ∈ poly A b ∧ y - d ∈ poly A b := by
  have hm : t.value ∈ columns (frame A c) :=
    (columns (frame A c)).smul_mem _ (h.terms _ ht).2.1.elementary.mem
  obtain ⟨d, hd⟩ := hm
  change lift A c d = t.value at hd
  have hc := h.conforms ht
  have hr := residual h ht
  rw [← hd] at hc hr
  have hi (i : Fin m) := box (hx i) (hy i) (hc (rowSlot i)).1 (hc (rowSlot i)).2 (hr (rowSlot i)).2
  refine ⟨d, hd, ?_, ?_⟩
  · intro i
    rw [mulVec_add, Pi.add_apply]
    exact (hi i).1
  intro i
  rw [mulVec_sub, Pi.sub_apply]
  exact (hi i).2

end GroupOptimization.LP
