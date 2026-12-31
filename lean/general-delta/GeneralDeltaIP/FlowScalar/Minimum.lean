import GeneralDeltaIP.FlowScalar.Boundary
import GeneralDeltaIP.FlowScalar.Rectangle

/-! # Finite minima and linearity under paired rerouting -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m : ℕ} {S : Finset ℕ} {H K A B : Height} {V W : Finset ℕ → ℤ}

def prices (p m : ℕ) (V : Finset ℕ → ℤ) (e : Arc p m) : ℤ :=
  if e.2.2 = 2 then diff V p e.1 e.2.1 else 0

def value (V : Finset ℕ → ℤ) (x : Arc p m → ℤ) := ∑ e, prices p m V e * x e

theorem value_eq (V : Finset ℕ → ℤ) (p m : ℕ) (H : Height) :
    value V (wire H : Arc p m → ℤ) = price V p m H := by
  simp [value,prices,wire,Fintype.sum_prod_type,price,
    ← Fin.sum_univ_eq_sum_range]

structure Minima (p m : ℕ) (V W : Finset ℕ → ℤ) : Prop where
  attains : ∀ {S}, Slots p m S → ∃ H, Admissible p m S H ∧ price V p m H = W S
  below : ∀ {S H}, Slots p m S → Admissible p m S H → W S ≤ price V p m H

theorem minima (p m : ℕ) (V : Finset ℕ → ℤ) : ∃ W, Minima p m V W := by
  classical
  have ex (S) : ∃ w, Slots p m S →
      (∃ H, Admissible p m S H ∧ price V p m H = w) ∧
        ∀ H, Admissible p m S H → w ≤ price V p m H := by
    by_cases h : Slots p m S
    · let L := {x : Arc p m → ℤ | (∀ e, Bit (x e)) ∧ net tail head x = demand p S}
      have fin : L.Finite :=
        (Set.Finite.pi fun _ : Arc p m ↦ Set.finite_Icc (0:ℤ) 1).subset
          fun _ hx i _ ↦ hx.1 i
      have ne : L.Nonempty :=
        ⟨_,(gridFlows _ h).mpr ⟨_,canonical_admissible h,rfl⟩⟩
      obtain ⟨x,hx,best⟩ := Set.exists_min_image L (value V) fin ne
      obtain ⟨H,g,rfl⟩ := (gridFlows _ h).mp hx
      refine ⟨price V p m H,fun _ ↦ ⟨⟨H,g,rfl⟩,fun K hk ↦ ?_⟩⟩
      simpa only [value_eq] using best (wire K) ((gridFlows _ h).mpr ⟨K,hk,rfl⟩)
    exact ⟨0,fun g ↦ False.elim (h g)⟩
  choose W h using ex
  exact ⟨W,fun {_} g ↦ (h _ g).1,fun {_ _} g k ↦ (h _ g).2 _ k⟩

theorem price_pair (p m : ℕ) (V : Finset ℕ → ℤ) (eq : ∀ r a, H r a + K r a = A r a + B r a) :
    price V p m H + price V p m K = price V p m A + price V p m B := by
  simp only [price,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun a _ ↦ congrArg _ ?_
  linarith only [eq r a,eq (r+1) (a+1)]

theorem value_pair {x y a b : Arc p m → ℤ} (V : Finset ℕ → ℤ)
    (eq : ∀ e, x e + y e = a e + b e) : value V x + value V y = value V a + value V b := by
  simp only [value,← sum_add_distrib,← mul_add,eq]

end GroupOptimization.GeneralDeltaIP.FlowScalar
