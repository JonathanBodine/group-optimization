import TrimodularIP.Algorithm.Label
import TrimodularIP.Algorithm.PricePolytope

/-!
# The two nonzero residues of Lemma 3.4

The auxiliary problem omits fixed rows. Every charged integral point of
the cone contains a charged summand. The same fact will apply modulo two
when breaking ties in Lemma 3.5.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Margin
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n T : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ y : Fin n → ℤ} {z : Fin n → ℝ} {c : ι → ℝ}

theorem charged_summand (hd : HasIdentityRows D) (ht : D.IsTotallyUnimodular)
    (hy : 0 ≤ D *ᵥ y) {p : ℤ} (hc : ¬ p ∣ γ ⬝ᵥ y) :
    ∃ r, PositionRay D r ∧ ¬ p ∣ γ ⬝ᵥ r ∧ D *ᵥ r ≤ D *ᵥ y := by
  have hn : 0 ≤ realMat D *ᵥ realVec y := by
    rw [← realVec_mulVec]
    intro i
    rw [realVec_apply, Pi.zero_apply]
    exact_mod_cast (show 0 ≤ (D *ᵥ y) i from hy i)
  obtain ⟨s,hs,rfl⟩ := decomposePositionVector (hd.empty ht) ht hn
  have aux (t : Multiset (Fin n → ℤ)) (hh : ∀ r ∈ t, p ∣ γ ⬝ᵥ r) : p ∣ γ ⬝ᵥ t.sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons r t ih =>
      rw [Multiset.sum_cons,dotProduct_add]
      exact dvd_add (hh _ (by simp)) (ih (fun r hr ↦ hh _ (Multiset.mem_cons_of_mem hr)))
  obtain ⟨r,hr,hrc⟩ : ∃ r ∈ s, ¬ p ∣ γ ⬝ᵥ r := by
    by_contra! hh
    exact hc (aux s hh)
  refine ⟨r,hs r hr,hrc,fun i ↦ ?_⟩
  have hle := positionRaySum_le hs (Multiset.singleton_le.mpr hr)
  simp only [Multiset.sum_singleton, ← realVec_mulVec] at hle
  have hl := hle i
  simp only [realVec_apply] at hl
  exact_mod_cast hl

theorem Prices.pay (h : Prices D γ z T c) (hm : MassRows D F γ)
    (hy : 0 ≤ D *ᵥ y) (hc : Charged γ y) : 1 ≤ c ⬝ᵥ realVec (D *ᵥ y) := by
  obtain ⟨r,hr,hrc,hle⟩ := charged_summand hm.identityRows hm.tu hy hc
  refine (h.cover _ hr hrc).trans (dotProduct_le_dotProduct_of_nonneg_left ?_ h.lower)
  intro i
  simp only [realVec_apply]
  exact_mod_cast hle i

def innerLabel (D : Matrix ι (Fin n) ℤ) (γ : Fin n → ℤ) (a : ℤ) : Label ι n :=
  ⟨D,∅,γ,3,a⟩

def CheapBinary (D : Matrix ι (Fin n) ℤ) (γ : Fin n → ℤ) (c : ι → ℝ)
    (y : Fin n → ℤ) : Prop :=
  0 ≤ D *ᵥ y ∧ (∀ i, (D *ᵥ y) i ≤ 1) ∧ Charged γ y ∧ c ⬝ᵥ realVec (D *ᵥ y) < 1/2

/-- Check an optimum from either nonzero residue class. -/
def belowHalf (D : Matrix ι (Fin n) ℤ) (c : ι → ℝ) :
    Option (Fin n → ℤ) → Option (Fin n → ℤ)
  | none => none
  | some y => if c ⬝ᵥ realVec (D *ᵥ y) < 1/2 then some y else none

theorem belowHalf_spec {a : ℤ} (ha : a = 1 ∨ a = 2) {o}
    (ho : (innerLabel D γ a).Answer c o) :
    (∀ y, belowHalf D c o = some y → CheapBinary D γ c y) ∧
    (belowHalf D c o = none → ∀ y, (innerLabel D γ a).Feasible y →
      (1:ℝ)/2 ≤ c ⬝ᵥ realVec (D *ᵥ y)) := by
  cases o with
  | none =>
    exact ⟨fun _ e ↦ (by cases e),fun _ y hy ↦ (ho y hy).elim⟩
  | some y =>
    obtain ⟨hy,hm⟩ := ho
    by_cases hlt : c ⬝ᵥ realVec (D *ᵥ y) < 1/2
    · rw [belowHalf,ite_eq_left hlt]
      refine ⟨fun z e ↦ ?_,fun e ↦ by cases e⟩
      cases e
      refine ⟨hy.lower,hy.upper,?_,hlt⟩
      have hr : γ ⬝ᵥ y ≡ a [ZMOD 3] := hy.residue
      rw [Int.modEq_iff_dvd] at hr
      unfold Charged
      omega
    · rw [belowHalf,ite_eq_right hlt]
      exact ⟨fun _ e ↦ (by cases e),fun _ y hy ↦ (le_of_not_gt hlt).trans (hm y hy).1⟩

def nonzeroSearch (D : Matrix ι (Fin n) ℤ) (c : ι → ℝ)
    (first second : Option (Fin n → ℤ)) : Option (Fin n → ℤ) :=
  (belowHalf D c first).or (belowHalf D c second)

theorem nonzeroSearch_spec {o₁ o₂} (h₁ : (innerLabel D γ 1).Answer c o₁)
    (h₂ : (innerLabel D γ 2).Answer c o₂) :
    match nonzeroSearch D c o₁ o₂ with
    | some y => CheapBinary D γ c y
    | none => ∀ y, ¬CheapBinary D γ c y := by
  obtain ⟨h₁s,h₁n⟩ := belowHalf_spec (.inl rfl) h₁
  obtain ⟨h₂s,h₂n⟩ := belowHalf_spec (.inr rfl) h₂
  unfold nonzeroSearch
  cases e₁ : belowHalf D c o₁ with
  | some y => exact h₁s y e₁
  | none =>
    cases e₂ : belowHalf D c o₂ with
    | some y => exact h₂s y e₂
    | none =>
      change ∀ y, ¬CheapBinary D γ c y
      rintro y ⟨hn,hu,hc,hlt⟩
      apply hlt.not_ge
      have hor : γ ⬝ᵥ y ≡ 1 [ZMOD 3] ∨ γ ⬝ᵥ y ≡ 2 [ZMOD 3] := by
        unfold Charged at hc
        simp only [Int.modEq_iff_dvd]
        omega
      rcases hor with h|h
      · exact h₁n e₁ y ⟨hn,hu,fun _ hi ↦ hi.elim,h⟩
      · exact h₂n e₂ y ⟨hn,hu,fun _ hi ↦ hi.elim,h⟩

/-- The cut uses every position, including fixed ones. -/
theorem CheapBinary.sound {α : Type} {ok : α → Prop} {a : ι → ℚ}
    (h : CheapBinary D γ (toReal a) y) (hm : MassRows D F γ) :
    Sound {w | Prices D γ z T w} ok a (.inr (fun i ↦ ((D *ᵥ y) i : ℚ))) := by
  obtain ⟨hn,hu,hc,hlt⟩ := h
  constructor
  · intro i
    have h0 : 0 ≤ (D *ᵥ y) i := hn i
    simp only [Rat.cast_intCast,← Int.cast_abs]
    exact_mod_cast (abs_of_nonneg h0).trans_le (hu i)
  · intro w hw
    have hp := Prices.pay hw hm hn hc
    have he : toReal (fun i ↦ ((D *ᵥ y) i : ℚ)) = realVec (D *ᵥ y) :=
      funext fun i ↦ Rat.cast_intCast _
    rw [he,dotProduct_comm,sub_dotProduct]
    linarith

theorem cover_of_not_cheap (ht : D.IsTotallyUnimodular) (h : ∀ y, ¬CheapBinary D γ c y)
    (r) (hr : PositionRay D r) (hc : Charged γ r) :
    1 ≤ ((2:ℝ) • c) ⬝ᵥ realVec (D *ᵥ r) := by
  have ha : (1:ℝ)/2 ≤ c ⬝ᵥ realVec (D *ᵥ r) := by
    apply le_of_not_gt
    intro hlt
    exact h r ⟨hr.2,fun i ↦ by rcases hr.binary ht i with h|h <;> omega,hc,hlt⟩
  rw [smul_dotProduct,smul_eq_mul]
  linarith

end GroupOptimization.TrimodularIP
