import TrimodularIP.Positive.Singleton

/-!
# The position face in a new tangent chart
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}


def On (D : Matrix ι (Fin n) ℤ) (S : Set ι) (x : Fin n → ℝ) : Prop :=
  support (realMat D *ᵥ x) ⊆ S

theorem On.off (h : On D S y) {i : ι} (hi : i ∉ S) : (realMat D *ᵥ y) i = 0 :=
  not_ne_iff.mp (fun hn ↦ hi (h hn))

theorem On.mono {S' : Set ι} (h : On D S y) (hs : S ⊆ S') : On D S' y :=
  Set.Subset.trans h hs

theorem On.sub (h : On D S y) (hv : On D S v) : On D S (y-v) := by
  intro i hi
  by_contra hn
  exact hi (by rw [mulVec_sub,Pi.sub_apply,h.off hn,hv.off hn,sub_zero])

theorem On.neg (h : On D S y) : On D S (-y) := by
  intro i hi
  by_contra hn
  exact hi (by rw [mulVec_neg,Pi.neg_apply,h.off hn,neg_zero])

def space (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v : Fin n → ℝ) (S : Set ι) :=
  inside (T D F v).range {i | i.elim (· ∈ S) (fun _ ↦ True)}

theorem in_space (hy : On D S y) : T D F v y ∈ space D F v S := by
  apply mem_inside.mpr
  refine ⟨⟨y,rfl⟩,?_⟩
  rintro (i|i) hi
  · change i ∈ S
    by_contra hn
    exact hi (by rw [T_eval];exact mul_eq_zero_of_right _ (hy.off hn))
  exact True.intro

theorem lift_space {x : ι ⊕ κ → ℝ} (hv : On D S v) (hx : x ∈ space D F v S) :
    ∃ y, T D F v y = x ∧ On D S y := by
  obtain ⟨⟨y,rfl⟩,hs⟩ := mem_inside.mp hx
  refine ⟨y,rfl,fun i hi ↦ ?_⟩
  by_contra hn
  apply hn
  apply @hs (.inl i)
  rw [mem_support,T_old (hv.off hn)]
  exact hi

def sumAt (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (y : Fin n → ℝ) :=
  ∑ i ∈ I, (realMat D *ᵥ y) i

def leafMap (κ : Type) (J : Finset ι) (i : J) : ι ⊕ κ := .inl i.val

structure Display (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (j : κ) (v : Fin n → ℝ) (S : Set ι) (A J : Finset ι) : Prop where
  base : On D S v
  leaf : ∀ i ∈ J, (realMat D *ᵥ v) i = 0
  eq : ∀ y, On D S y → gain F j y = sumAt D J y + sumAt D A y

variable [Fintype ι] [Fintype κ]

theorem Display.leaves (h : Display D F j v S A J) (y : Fin n → ℝ) :
    leaves (leafMap κ J) ⬝ᵥ T D F v y = sumAt D J y := by
  rw [leaves_eval,sumAt,Finset.sum_subtype J (p := fun i ↦ i ∈ J) (fun i ↦ Iff.rfl)]
  exact sum_congr rfl (fun i _ ↦ T_old (h.leaf _ i.property))

theorem Chart.form {p : ℤ} (h : Chart D F γ v p) (j : κ) :
    ∃ t : (ι ⊕ κ → ℝ) →ₗ[ℝ] ℝ, ∀ y, t (T D F v y) = gain F j y := by
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective (T D F v)
    (LinearMap.ker_eq_bot.mpr h.injective)
  refine ⟨((3:ℝ) • (LinearMap.proj j).comp F.mulVecLin).comp R,fun y ↦ ?_⟩
  have e : R (T D F v y) = y := LinearMap.congr_fun hR y
  rw [LinearMap.comp_apply,e]
  rfl

theorem Chart.form_integral (h : Chart D F γ v 3)
    {g : (ι ⊕ κ → ℝ) →ₗ[ℝ] ℝ} (hg : ∀ y, g (T D F v y) = gain F j y) :
    LatticeForm (T D F v).range g := by
  rintro q ⟨y,hy⟩
  obtain ⟨a,ha⟩ := h.steps _ ⟨q,hy.symm⟩ (.inr j)
  rw [← hy,hg]
  norm_num at ha
  exact ⟨a,ha⟩

end GroupOptimization.TrimodularIP.Positive
