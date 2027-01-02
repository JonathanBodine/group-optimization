import TrimodularIP.Negative.Dual

/-!
# Orientation and the representation change in Lemma 9.2

Orientation is global. Swapping both rows allows us to prove only the
P-mark case without losing the sign condition on pure faces.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {P Q h : ι → ℤ} {B C : ℝ}

structure Rep (V : Submodule ℝ (ι → ℝ)) (h P Q : ι → ℤ) : Prop where
  left : 0 ≤ P
  right : 0 ≤ Q
  form : (∀ y ∈ V, pay P y - pay Q y = pay h y) ∨
    (∀ y ∈ V, pay Q y - pay P y = pay h y)

theorem Rep.swap (hr : Rep V h P Q) : Rep V h Q P := ⟨hr.right,hr.left,hr.form.symm⟩

theorem Rep.eq_abs (hr : Rep V h P Q) {q : ι → ℤ} (hq : realVec q ∈ V) :
    |P ⬝ᵥ q - Q ⬝ᵥ q| = |h ⬝ᵥ q| := by
  rcases hr.form with hf|hf
  · have he := hf _ hq
    simp only [pay_cast] at he
    exact congrArg abs (show P ⬝ᵥ q - Q ⬝ᵥ q = h ⬝ᵥ q by exact_mod_cast he)
  have he := hf _ hq
  simp only [pay_cast] at he
  rw [abs_sub_comm]
  exact congrArg abs (show Q ⬝ᵥ q - P ⬝ᵥ q = h ⬝ᵥ q by exact_mod_cast he)

theorem Rep.change {P' Q' : ι → ℤ} (hr : Rep V h P Q) (hP : 0 ≤ P') (hQ : 0 ≤ Q')
    (he : ∀ y ∈ V, pay P' y - pay Q' y = pay P y - pay Q y) : Rep V h P' Q' := by
  refine ⟨hP,hQ,?_⟩
  rcases hr.form with hf|hf
  · exact Or.inl fun y hy ↦ (he y hy).trans (hf y hy)
  exact Or.inr fun y hy ↦ by linarith [he y hy, hf y hy]

/-- Express box optimality using the nonnegative pieces v and u.
The decrease is exactly P u + Q v. -/
theorem improve (hv : UnitSpace V) (hr : Rep V h P Q) (hx : x ∈ V) (hn : 0 ≤ x) :
    ∃ (P' Q' : ι → ℤ) (v u : ι → ℝ), Rep V h P' Q' ∧
      (∀ y ∈ V, pay P' y - pay Q' y = pay P y - pay Q y) ∧
      v ∈ V ∧ u ∈ V ∧ 0 ≤ v ∧ 0 ≤ u ∧ v + u = x ∧
      pay P x - pay P' x = pay P u + pay Q v := by
  have hdiff (y) : pay (P-Q) y = pay P y - pay Q y := by
    change realVec (P-Q) ⬝ᵥ y = realVec P ⬝ᵥ y - realVec Q ⬝ᵥ y
    rw [show realVec (P-Q) = realVec P - realVec Q by ext; simp, sub_dotProduct]
  obtain ⟨z,a,hz,hl,hu,he,_,hcost,_⟩ := integralBoxDuality hv (integral_row V (P-Q)) hn
  obtain ⟨P',Q',hP,hQ,hd,hs⟩ := parts a
  have hrep (y) (hy : y ∈ V) : pay P' y - pay Q' y = pay P y - pay Q y :=
    (hd y).trans ((he y hy).trans (hdiff y))
  let v := (1/2:ℝ) • (x+z)
  let u := (1/2:ℝ) • (x-z)
  refine ⟨P',Q',v,u,hr.change hP hQ hrep,hrep,V.smul_mem _ (V.add_mem hx hz),
    V.smul_mem _ (V.sub_mem hx hz),smul_nonneg (by norm_num) (neg_le_iff_add_nonneg'.mp hl),
    smul_nonneg (by norm_num) (sub_nonneg.mpr hu),?_,?_⟩
  · unfold v u
    module
  · have hc : pay P' x + pay Q' x = pay P z - pay Q z :=
      (hs x).trans (hcost.trans (hdiff z))
    simp only [u,v,map_smul,map_sub,map_add,smul_eq_mul]
    linarith [hrep x hx]

variable [Fintype (Dir V)]

/-- Uniform bound on a zero-Q face, in both global orientations. -/
def Pure (V : Submodule ℝ (ι → ℝ)) [Fintype (Dir V)] (h : ι → ℤ)
    (x : ι → ℝ) (B : ℝ) : Prop :=
  ∀ P Q, Rep V h P Q → Cap x (fun q : Dir V ↦ live h q ∧ Q ⬝ᵥ q.vec = 0) B

/-- The induction hypothesis over representations, with the smaller
position count truncated at k. -/
def Small (V : Submodule ℝ (ι → ℝ)) [Fintype (Dir V)] (h : ι → ℤ)
    (x : ι → ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ P Q, Rep V h P Q → Cap x (fun q : Dir V ↦
    live h q ∧ min (P ⬝ᵥ q.vec) (Q ⬝ᵥ q.vec) ≤ (k : ℤ)) B

theorem Pure.base (hp : Pure V h x B) : Small V h x 0 (B+B) := by
  intro P Q hr
  apply ((hp P Q hr).union (hp Q P hr.swap)).mono
  intro q hq
  have hP := dotProduct_nonneg_of_nonneg hr.left q.nn
  have hQ := dotProduct_nonneg_of_nonneg hr.right q.nn
  rcases hq with ⟨hl,hm⟩
  exact (show Q ⬝ᵥ q.vec = 0 ∨ P ⬝ᵥ q.vec = 0 by omega).imp (And.intro hl) (And.intro hl)

end GroupOptimization.TrimodularIP.Negative
