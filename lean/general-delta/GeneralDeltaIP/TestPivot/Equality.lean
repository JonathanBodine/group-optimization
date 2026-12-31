import GeneralDeltaIP.TestPivot.Basic

/-! # An unpaired pivot preserves the attainable mark space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}
    {D Z : Set E} {P Q : E → Set M}

variable [Fintype M]

theorem residual_change (e : E) (G F : Set M) (t : ZMod 2) (x : Bits (E ⊕ M)) :
    residual e (changeSet G F t) x = residual e G x + parity F (marks E M x) * t := by
  rw [residual_apply,residual_apply,parity_change,add_assoc]

theorem pivot_tests {w : Bits (E ⊕ M)} (hw : w ∈ pinned T Z) (clear : parity F (marks E M w) = 0)
    (same : ∀ e ∈ D, residual e (P e) w = residual e (P e) y) :
    tests T D Z P = tests T D Z (fun e ↦ changeSet (P e) F (residual e (P e) y)) := by
  have calc₁ : ∀ a b c t : ZMod 2, a + b*t + (b+c)*t = a + c*t := by decide
  have calc₂ : ∀ a k b c t : ZMod 2, a + b*t = k + c*t → a + (b+c)*t = k := by decide
  ext z
  rw [mem_tests,mem_tests]
  constructor
  · rintro ⟨x,hx,h⟩
    let c := parity F (marks E M x) + parity F z
    refine ⟨_,(pinned T Z).add_mem hx ((pinned T Z).smul_mem c hw),fun e he ↦ ?_⟩
    rw [map_add,map_smul,residual_change,residual_change,clear,zero_mul,add_zero,
      same e he,h e he,parity_change,smul_eq_mul]
    exact calc₁ ..
  rintro ⟨x,hx,h⟩
  let c := parity F (marks E M x) + parity F z
  refine ⟨_,(pinned T Z).add_mem hx ((pinned T Z).smul_mem c hw),fun e he ↦ ?_⟩
  specialize h e he
  rw [residual_change,parity_change] at h
  rw [map_add,map_smul,same e he,smul_eq_mul]
  exact calc₂ _ _ _ _ _ h

end GroupOptimization.GeneralDeltaIP.Relations
