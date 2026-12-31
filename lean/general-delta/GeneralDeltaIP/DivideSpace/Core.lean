import GeneralDeltaIP.DivideSpace.Transport
import GeneralDeltaIP.WireOrientation.Links
import GeneralDeltaIP.WiredSheet.Read

/-! # Copying a regular coordinate leaves the literal graph unchanged -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.DivideSpace

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}
variable {i : Fin N} {q : ℕ}

def echo (D : Wiring V N) (i : Fin N) : Wiring V (N+1) where
  rev := D.rev
  inv := D.inv
  base := D.base
  fixed := D.fixed
  src := D.src ∘ copy i
  dst := D.dst ∘ copy i

theorem echo_rep (rep : D.Represents T B) (hi : i ∈ B) :
    (echo D i).Represents (T.submatrix id (copy i)) (core B i) := by
  refine transport rep i (fun j hj ↦ rep.1 _ ((mem_core j).mp hj)) ?_ ?_
  · intro z hz
    refine ⟨z,hz,?_⟩
    have read (j) : (echo D i).read z j = D.read z (copy i j) := rfl
    funext j
    simp [merge,read,rep.1.zero z hi]
  intro x p hp val
  refine ⟨p,hp,?_⟩
  intro j hj
  rw [mem_core] at hj
  cases j using Fin.cases with
  | zero => exact (hj hi).elim
  | succ j =>
    rw [copy_tail] at hj
    have ne : j ≠ i := fun e ↦ hj (e.symm ▸ hi)
    change x j.succ = D.read p (copy i j.succ)
    simpa [merge,ne] using val j hj

theorem echo_wired [Fintype V] (rep : D.Represents T B)
    (gr : D.Grounded A) (pack : D.graph.Pack univ q) (hi : i ∈ B) :
    Wired (T.submatrix id (copy i)) q A := by
  have links (v w) : (∃ j, D.Link j v w) ↔ ∃ j, (echo D i).Link j v w := by
    constructor
    · rintro ⟨j,link⟩
      obtain ⟨k,rfl⟩ := onto i j
      exact ⟨k,link⟩
    rintro ⟨j,link⟩
    exact ⟨copy i j,link⟩
  obtain ⟨eq,ground⟩ := Wiring.same_links (A := A) (D := D) (E := echo D i) rfl links
  exact ⟨V,inferInstance,_,_,echo_rep rep hi,ground gr,eq ▸ pack⟩

end GroupOptimization.GeneralDeltaIP.Gain.DivideSpace
