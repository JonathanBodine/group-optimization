import GeneralDeltaIP.Paper5.Colors

/-! # Character propagation, including the case of consistently oriented edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}

def portBound (p h : ℕ) :=
  let n := 16*h*h
  guardCost (n + 2*stockBound n p + p) p + (2*n+4) + p

theorem testPorts [Fintype I] [Fintype V] [Fintype G] {p h : ℕ}
    (size : Fintype.card G = h) (pack : (lift (Set.range f)).Pack univ p)
    (sep : Separated τ) (leaves : Leaves f τ) (missing : ∃ g, ¬OpenWord f γ τ (h-1) g)
    (alternative : (∀ X : Finset V, X.card ≤ portBound p h →
       ∀ d : Bool, ∃ g, Passage f γ τ X d d g) ∨ (∃ b, Colors f τ b)) :
    ∃ X : Finset V, X.card ≤ portBound p h ∧ detected f γ τ X ≠ ⊤ := by
  by_contra! all
  let n := 16*h*h
  let B := guardCost (n + 2*stockBound n p + p) p
  have num : portBound p h = B + (2*n+4) + p := rfl
  obtain ⟨j,P,⟨g,ne⟩,short,eq⟩ := testsOfMissing f γ τ (by omega) missing
  have len : P.length ≤ 4*h := by omega
  obtain ⟨δ,basis⟩ := basis_exists V I
  have claim : ∃ s : Fn V I, s ≠ 0 ∧ (∀ e, δ e s = 0) ∧ (defect f γ τ j s).rank ≤ n := by
    rcases alternative with both | ⟨b,hc⟩
    · have detect : Detects f γ τ (portBound p h) ⊤ :=
        fun X small ↦ ⟨both X small,(all X small).ge⟩
      have big (d : Bool) : 2*n+4 < (principal (response f γ τ 1) d).rank := by
        have := large pack detect d
        omega
      have enough (d : Bool) : 8*h*h < (principal (response f γ τ 1) d).rank := by
        have e : n = 2*(8*h*h) := by unfold n; ring
        have := big d
        omega
      obtain ⟨s,ns,rank⟩ := responseRank (response f γ τ) 1 j P
        (by rw [AddChar.card_eq, size]) len eq enough
      exact ⟨s,ns,scaleFixed f γ τ j s δ basis ns rank (big false),rank⟩
    exact ⟨1,one_ne_zero,fun e ↦ by simp,hc.rank size.le γ j P len eq⟩
  obtain ⟨s,ns,fixed,rank⟩ := claim
  obtain ⟨X,lim,m,law⟩ := transmission f γ τ j s δ basis ns fixed pack sep leaves rank
  have small : X.card ≤ B := lim
  exact ne (propagation f γ τ j X s m ns law g (by rw [all X (by omega)]; trivial))

end GroupOptimization.GeneralDeltaIP.Paper.S5
