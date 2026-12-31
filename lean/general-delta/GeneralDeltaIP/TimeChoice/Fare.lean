import GeneralDeltaIP.TimeChoice.Prices
import GeneralDeltaIP.LooseLinkage.Results
import GeneralDeltaIP.ExtractPorts.Results

/-! # Unit cost for transitions outside the reference graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

theorem recoverLinkage : RecoverLinkage := by
  rintro V inst D S sheet ⟨σ,bij,step⟩
  obtain ⟨L,left,right,_⟩ := extractPorts sheet bij step
  refine ⟨L,?_,?_⟩
  · convert left.subset using 1
    congr 1
    exact Subsingleton.elim ..
  convert right.subset using 1
  congr 1
  exact Subsingleton.elim ..

namespace Prices

def fare (H : Digraph (State V)) (x y : State V) : ℤ := if Edge H x y then 0 else 1

theorem nonneg (H : Digraph (State V)) (x y) : 0 ≤ fare H x y := by
  unfold fare
  split <;> decide

theorem symmetric (d : Displays f H) (x y) : fare H x y = fare H y x := by
  simp only [fare,show Edge H x y ↔ Edge H y x from ⟨d.symmetric,d.symmetric⟩]

theorem free (a : H.Adj x y) : fare H x (mate y) = 0 := by
  exact ite_eq_left (show Edge H x (mate y) from Or.inr (by rw [mate_twice]; exact a))

theorem charged (ne : x ≠ y) (a : ¬ H.Adj x y) : fare H x (mate y) = 1 := by
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  unfold fare
  apply ite_eq_right
  rintro (e | e)
  · exact ne (inj e.symm)
  rw [mate_twice] at e
  exact a e

theorem base (H : Digraph (State V)) (x) : fare H x (mate x) = 0 :=
  ite_eq_left (show Edge H x (mate x) from Or.inl rfl)

theorem timetable (sub : H ≤ D) {L : Linkage D n} {u : State V → ℤ}
    (ok : ∀ ⦃x y⦄, Edge D x y → u x + u y ≤ 2 * fare H x y)
    (touch : ∀ ⦃x y⦄, L.arcGraph.Adj x y → x ≠ y ∧ u x + u (mate y) = 2 * fare H x (mate y))
    (skip : ∀ x, ¬ L.UsesVertex x → u x + u (mate x) = 0) :
    Timed H u L := by
  constructor
  · intro x
    have h := ok (show Edge D x (mate x) from Or.inl rfl)
    rw [base] at h
    unfold tin tout
    omega
  · intro x hx
    by_contra bad
    have := skip x bad
    unfold tin tout at hx
    omega
  · intro x y a
    have h := ok (show Edge D x (mate y) from Or.inr (by rw [mate_twice]; exact sub a))
    rw [free a] at h
    unfold tin tout
    omega
  · intro x y a
    have h := (touch a).2
    have := nonneg H x (mate y)
    unfold tin tout
    omega
  intro x y a b
  obtain ⟨ne,e⟩ := touch a
  rw [charged ne b] at e
  unfold tin tout
  omega

end Prices

end GroupOptimization.GeneralDeltaIP.Flow
