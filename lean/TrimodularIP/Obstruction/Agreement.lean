import TrimodularIP.Obstruction.JointMinimum

/-! # Equality at the midpoint forces both optima on every selected lift -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

omit [Fintype ι] in
theorem distinct_three (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j) :
    Injective (three p i j) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [three,hpi,hpj,hij,hpi.symm,hpj.symm,hij.symm]

omit [Fintype ι] in
theorem inside_three (hp : p ∈ S) (hi : i ∈ S) (hj : j ∈ S) :
    ∀ a, three p i j a ∈ S := by
  intro a
  fin_cases a <;> assumption

theorem agreement (h : LocalData D F γ I) (hn : NoTwo D I)
    (hp : p ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j) (hc : ¬ Marked D I {p,i,j})
    (hu : UnitForm D F P) (hv : UnitForm D F Q) (hf : Free D I P) (hg : Free D I Q)
    (h₀ : Lower D I P p 1) (h₁ : Lower D I P i 1) (h₂ : Lower D I P j (-1))
    (g₀ : Lower D I Q p 1) (g₁ : Lower D I Q i (-1)) (g₂ : Lower D I Q j 1)
    (hy : InQ3 D F y) (ho : Over D I y (mid p i j)) :
    ∃ u, Simultaneous D I (three p i j) u P ∧ Selected D I (three p i j) u Q := by
  have ht : Free D I (P+Q) := fun x hx ↦ add_nonneg (hf _ hx) (hg _ hx)
  obtain ⟨x,hx⟩ := best_exists h ht hp
  obtain ⟨u,hs,_⟩ := prescribe (s := 0) h (inside_three hp hi hj)
    (distinct_three hpi hpj hij) ht hx
  have hle := mid_lower h hi hj hp hpi hpj hij (small hn (by simp [hpi,hpj,hij]) hc) ht
    (hs.1.2.2 0) (hs.1.2.2 1) (hs.1.2.2 2) (fun l ↦ (hy.1 l).1) ho
  simp only [LinearMap.add_apply] at hle
  have hle' : P (u 0) + Q (u 0) + (P (u 1) + Q (u 1))/2 +
      (P (u 2) + Q (u 2))/2 ≤ 2 := by linarith [unit_hi hu hy,unit_hi hv hy]
  have hp' : u 0 ∈ fiber D I {p} := (hs.1.best 0).mem h
  have hi' : u 1 ∈ fiber D I {i} := (hs.1.best 1).mem h
  have hj' : u 2 ∈ fiber D I {j} := (hs.1.best 2).mem h
  have b₀ := h₀ _ hp'
  have b₁ := h₁ _ hi'
  have b₂ := h₂ _ hj'
  have c₀ := g₀ _ hp'
  have c₁ := g₁ _ hi'
  have c₂ := g₂ _ hj'
  refine ⟨u,⟨⟨hs.1.1,hf,?_⟩,hs.2⟩,hs.1.1,hg,?_⟩
  · intro t
    fin_cases t
    · exact fun y hy ↦ le_trans (by linarith : P (u 0) ≤ 1) (h₀ _ hy)
    · exact fun y hy ↦ le_trans (by linarith : P (u 1) ≤ 1) (h₁ _ hy)
    exact fun y hy ↦ le_trans (by linarith : P (u 2) ≤ -1) (h₂ _ hy)
  intro t
  fin_cases t
  · exact fun y hy ↦ le_trans (by linarith : Q (u 0) ≤ 1) (g₀ _ hy)
  · exact fun y hy ↦ le_trans (by linarith : Q (u 1) ≤ -1) (g₁ _ hy)
  exact fun y hy ↦ le_trans (by linarith : Q (u 2) ≤ 1) (g₂ _ hy)

end GroupOptimization.TrimodularIP.Obstruction
