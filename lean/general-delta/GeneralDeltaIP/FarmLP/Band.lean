import GeneralDeltaChallenges.FarmLP
import GeneralDeltaChallenges.Numbering
import GeneralDeltaChallenges.Complement

/-! # Pricing linear readings in a two-sided box -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix FiniteLP Stable

structure Band (I J : Type) where
  A : Matrix I J ℤ
  lo : I → ℤ
  hi : I → ℤ
  w : I → ℤ

namespace Band

variable {I J : Type} [Fintype I] [Fintype J] (P : Band I J)
  (e : Stable.Numbering I) (f : Stable.Numbering J)

def holds (p : ℕ) (z : J → ℤ) :=
  ∀ i, p * P.lo i ≤ (P.A *ᵥ z) i ∧ (P.A *ᵥ z) i ≤ p * P.hi i

def price (z : J → ℤ) := P.w ⬝ᵥ (P.A *ᵥ z)

def mat := P.A.submatrix e.e f.e

def model : Problem (Fin (e.n+e.n)) (Fin f.n) :=
  ⟨Gain.stack (P.mat e f) (-(P.mat e f)), Fin.append (P.hi ∘ e.e) (-(P.lo ∘ e.e)),
    (P.mat e f)ᵀ *ᵥ (P.w ∘ e.e)⟩

omit [Fintype I] [Fintype J] in
theorem small (h : ∀ i j, |P.A i j| ≤ 4) : (P.model e f).Small 3 := by
  intro i j
  have b (i : Fin e.n) : |P.mat e f i j| ≤ 4 := h _ _
  apply Nat.size_le.mpr
  change ((Fin.append (P.mat e f) (-(P.mat e f)) i) j).natAbs < _
  induction i using Fin.addCases with
  | left i => erw [Fin.append_left]; have := abs_le.mp (b i); omega
  | right i => erw [Fin.append_right,Matrix.neg_apply]; have := abs_le.mp (b i); omega

omit [Fintype I] [Fintype J] in
private theorem rows (z : Fin f.n → ℚ) (i : Fin e.n) :
    ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ z) (i.castAdd e.n) =
      ((P.mat e f).map (Int.castRingHom ℚ) *ᵥ z) i ∧
    ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ z) (i.natAdd e.n) =
      -((P.mat e f).map (Int.castRingHom ℚ) *ᵥ z) i := by
  have a := Fin.append_left (P.mat e f) (-(P.mat e f)) i
  have b := Fin.append_right (P.mat e f) (-(P.mat e f)) i
  simp only [model,Gain.stack,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,a,b]
  simp

omit [Fintype I] [Fintype J] in
theorem noRay : (P.model e f).noRay := by
  intro z hz
  have eq : (P.mat e f).map (Int.castRingHom ℚ) *ᵥ z = 0 := by
    funext i
    have a := hz (i.castAdd e.n)
    have b := hz (i.natAdd e.n)
    rw [(P.rows e f z i).1,Pi.zero_apply] at a
    rw [(P.rows e f z i).2,Pi.zero_apply] at b
    exact a.antisymm (neg_nonpos.mp b)
  let a := fun i ↦ (P.w (e.e i) : ℚ)
  have c : (fun j ↦ ((P.model e f).c j : ℚ)) =
      ((P.mat e f).map (Int.castRingHom ℚ))ᵀ *ᵥ a := by
    ext
    simp [model,a,mulVec,dotProduct]
  rw [c,mulVec_transpose,← dotProduct_mulVec,eq,dotProduct_zero]

private theorem fraction {r : ℕ} (v z : Fin r → ℤ) (p : ℕ) :
    (fun i ↦ (v i : ℚ)) ⬝ᵥ (fun i ↦ (z i : ℚ) / p) = ((v ⬝ᵥ z : ℤ) : ℚ) / p := by
  simp [dotProduct,Finset.sum_div,mul_div_assoc]

omit [Fintype I] in
theorem clear {p : ℕ} (pos : 0 < p) (z : Fin f.n → ℤ) :
    (P.model e f).holds (fun j ↦ (z j : ℚ) / p) ↔ P.holds p (z ∘ f.e.symm) := by
  let x := fun j ↦ (z j : ℚ) / p
  have eval (i : Fin e.n) : ((P.mat e f).map (Int.castRingHom ℚ) *ᵥ x) i =
      (((P.A *ᵥ (z ∘ f.e.symm)) (e.e i) : ℤ) : ℚ) / p := by
    have eq : (P.mat e f i) ⬝ᵥ z = (P.A *ᵥ (z ∘ f.e.symm)) (e.e i) :=
      Fintype.sum_equiv f.e _ _ fun j ↦ by simp [mat]
    rw [← eq]
    exact fraction _ _ _
  have pp : (0:ℚ) < p := by exact_mod_cast pos
  have lo (i : Fin e.n) :
      ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ x) (i.natAdd e.n) ≤
        ((P.model e f).b (i.natAdd e.n) : ℚ) ↔
        p * P.lo (e.e i) ≤ (P.A *ᵥ (z ∘ f.e.symm)) (e.e i) := by
    rw [(P.rows e f x i).2,eval,show (P.model e f).b (i.natAdd e.n) = -P.lo (e.e i)
      from Fin.append_right (P.hi ∘ e.e) (-(P.lo ∘ e.e)) i,Int.cast_neg,
      neg_le_neg_iff,le_div_iff₀ pp,mul_comm]
    exact_mod_cast Iff.rfl
  have hi (i : Fin e.n) :
      ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ x) (i.castAdd e.n) ≤
        ((P.model e f).b (i.castAdd e.n) : ℚ) ↔
        (P.A *ᵥ (z ∘ f.e.symm)) (e.e i) ≤ p * P.hi (e.e i) := by
    rw [(P.rows e f x i).1,eval,show (P.model e f).b (i.castAdd e.n) = P.hi (e.e i)
      from Fin.append_left (P.hi ∘ e.e) (-(P.lo ∘ e.e)) i,div_le_iff₀ pp,mul_comm]
    exact_mod_cast Iff.rfl
  constructor
  · intro h i
    obtain ⟨i,rfl⟩ := e.e.surjective i
    exact ⟨(lo i).mp (h _),(hi i).mp (h _)⟩
  intro h i
  induction i using Fin.addCases with
  | left i => exact (hi i).mpr (h _).2
  | right i => exact (lo i).mpr (h _).1

theorem price_eq (z : Fin f.n → ℤ) :
    (P.model e f).c ⬝ᵥ z = P.price (z ∘ f.e.symm) := by
  change ((P.mat e f)ᵀ *ᵥ (P.w ∘ e.e)) ⬝ᵥ z = _
  rw [mulVec_transpose,← dotProduct_mulVec]
  apply Fintype.sum_equiv e.e
  intro i
  change P.w (e.e i) * _ = P.w (e.e i) * _
  congr 1
  exact Fintype.sum_equiv f.e _ _ fun j ↦ by simp [mat]

theorem compare {p : ℕ} (pos : 0 < p) {z : Fin f.n → ℤ}
    (opt : (P.model e f).maximizes (fun i ↦ (z i : ℚ) / p)) {y : J → ℤ} (hy : P.holds 2 y) :
    p * P.price y ≤ 2 * P.price (z ∘ f.e.symm) := by
  have eq : (y ∘ f.e) ∘ f.e.symm = y := by ext; simp
  have lift := (P.clear e f (p := 2) (by decide) (y ∘ f.e)).mpr (eq.symm ▸ hy)
  have h := opt.2 _ lift
  rw [fraction,fraction,price_eq,price_eq,
    div_le_div_iff₀ (by norm_num) (by positivity),mul_comm,mul_comm _ ((2 : ℕ) : ℚ),eq] at h
  exact_mod_cast h

end Band
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
