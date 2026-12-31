import GeneralDeltaChallenges.DeviceStar
import GeneralDeltaIP.DeviceGrade.Results

/-! # Lifting triangle pins to pins on touched spokes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device.Touch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}

/-- When a difference has appeared, both its endpoints have appeared. -/
def touch (e : Fin 3 → E) (A : Set E) :=
  {v | (v ∉ Set.range e ∧ v ∈ A) ∨
    (v ∈ Set.range e ∧ ∃ i, e i ∈ A ∧ v ≠ e i)}

theorem mono (e : Fin 3 → E) : Monotone (touch e) := by
  intro A B h v hv
  rcases hv with ⟨out,mem⟩ | ⟨mem,i,hi,ne⟩
  · exact .inl ⟨out,h mem⟩
  exact .inr ⟨mem,i,h hi,ne⟩

theorem empty (e : Fin 3 → E) : touch e ∅ = ∅ := by
  ext v
  simp [touch]

theorem full (inj : Injective e) : touch e Set.univ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  by_cases h : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨j,ne⟩ := exists_ne i
    exact .inr ⟨⟨i,rfl⟩,j,Set.mem_univ _,inj.ne ne.symm⟩
  exact .inl ⟨h,Set.mem_univ _⟩

theorem other {v : E} (h : v ∉ Set.range e) (x : Bits E) :
    omitOne e x v = x v := by simp [omitOne,shift,h]

theorem mate {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Bits E) (e : Fin 3 → E) : omitOne e x (e i) = x (e j) + x (e k) := by
  have law : ∀ (u : Fin 3 → ZMod 2) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      u i + (u 0 + u 1 + u 2) = u j + u k := by decide
  simpa [omitOne,shift,Set.mem_range_self,parity] using law (x ∘ e) i j k ij ik jk

theorem third (i j : Fin 3) : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide

theorem agrees (inj : Injective e) (A : Set E) (h : Set.EqOn x y (touch e A)) :
    Set.EqOn (omitOne e x) (omitOne e y) A := by
  intro v hv
  by_cases hit : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hit
    obtain ⟨j,ji⟩ := exists_ne i
    obtain ⟨k,ki,kj⟩ := third i j
    rw [mate ji.symm ki.symm kj.symm,mate ji.symm ki.symm kj.symm]
    exact congrArg₂ (· + ·) (h (.inr ⟨⟨_,rfl⟩,i,hv,inj.ne ji⟩))
      (h (.inr ⟨⟨_,rfl⟩,i,hv,inj.ne ki⟩))
  rw [other hit,other hit]
  exact h (.inl ⟨hit,hv⟩)

end GroupOptimization.GeneralDeltaIP.Device.Touch
