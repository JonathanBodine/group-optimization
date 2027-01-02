import TrimodularIP.Positive.Patch

/-!
# Consequences of the projection and anchor lemmas on a patch

Only scalar inequalities on one, two, or three named sites are needed.
For a hit inequality, other site coefficients are at least −1/3.
For a unit cover, they are at least −1.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {p k l : ι} {P : Set ι}

def Link (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (P : Set ι) (I : Finset ι) (p k : ι) : Prop :=
  ∀ y, On D P y → InQ3 D F y →
    3 * ((realMat D *ᵥ y) p + (realMat D *ᵥ y) k) - sumAt D I y ≤ 1

def Joint (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (P : Set ι) (I : Finset ι) (p k l : ι) : Prop :=
  ∀ y, On D P y → InQ3 D F y →
    2 * ((realMat D *ᵥ y) p + (realMat D *ᵥ y) k + (realMat D *ᵥ y) l) - sumAt D I y ≤ 1

/-- The scalar consequences of Lemmas 5.7(b), 5.8(a) and 6.11.
No loss, cost or packing hypotheses enter these local site statements. -/
structure Anchors : Prop where
  hit : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {P : Set ι} {I : Finset ι},
    Patch D F γ j P I → ∀ p ∈ I, ∀ y, On D P y → InQ3 D F y →
      3 * (realMat D *ᵥ y) p - sumAt D I y ≤ 1
  vertex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {P : Set ι} {I : Finset ι},
    Patch D F γ j P I → ∀ p ∈ I, ∀ k ∈ I, p ≠ k → ¬Link D F P I p k →
      (∃ x, Fiber D F P I (pair p k) x) ∧ ProjectedVertex D F P I (pair p k)
  unit : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {P : Set ι} {I : Finset ι},
    Patch D F γ j P I → ∀ p ∈ I, ∀ k ∈ I, p ≠ k → ¬Link D F P I p k →
      ∀ y, On D P y → InQ3 D F y →
        2 * ((realMat D *ᵥ y) p + (realMat D *ᵥ y) k) - sumAt D I y ≤ 1

  finite : ∃ M : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {P : Set ι} {I : Finset ι},
    Patch D F γ j P I → M < I.card →
      (∃ p ∈ I, ∃ k ∈ I, p ≠ k ∧ Link D F P I p k) ∨
      (∃ p ∈ I, ∃ k ∈ I, ∃ l ∈ I, p ≠ k ∧ p ≠ l ∧ k ≠ l ∧ Joint D F P I p k l)

omit [Fintype ι] in
theorem pair_p (h : p ≠ k) : pair p k p = 2/3 := by simp [pair,single,h]
omit [Fintype ι] in
theorem pair_k (h : p ≠ k) : pair p k k = 1/3 := by simp [pair,single,Ne.symm h]
omit [Fintype ι] in
theorem pair_out (h : l ≠ p) (h' : l ≠ k) : pair p k l = 0 := by simp [pair,single,h,h']

omit [Fintype ι] [Fintype κ] in
theorem Fiber.pair_height (h : Fiber D F P I (pair p k) v) (hp : p ∈ I) (hk : k ∈ I) :
    sumAt D I v = 1 := by
  have he (i) (hi : i ∈ I) := h.readings i hi
  unfold sumAt
  rw [sum_congr rfl he]
  change ∑ i ∈ I, ((2/3:ℝ) * single p i + (1/3:ℝ) * single k i) = 1
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  norm_num [single,hp,hk]

omit [Fintype ι] [Fintype κ] in
theorem Fiber.no_link (h : Fiber D F P I (pair p k) v) (hp : p ∈ I) (hk : k ∈ I)
    (hne : p ≠ k) : ¬Link D F P I p k := by
  intro he
  have hh := he _ h.onFace h.slab
  rw [h.pair_height hp hk,h.readings p hp,h.readings k hk,pair_p hne,pair_k hne] at hh
  norm_num at hh

/-- Witnessing the pair price by a slab vertex with support budget. -/
def PairPoint (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (ℓ : ι → ℝ) (b : ℝ) (p k : ι) : Prop :=
  ∃ v, Vertex D F v ∧ Fiber D F S I (pair p k) v ∧ fee ℓ (supp D v) ≤ b

def TriplePoint (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (ℓ : ι → ℝ) (b : ℝ) (p k l : ι) : Prop :=
  ∃ v, Fiber D F S I (midpointAt p k l) v ∧ fee ℓ (supp D v) ≤ b

theorem Anchors.pairPoint (ha : Anchors) {U : Finset ι} (h : Patch D F γ j P U)
    (hw : Within P S I U) (_hu : U ⊆ I) (hp : p ∈ U) (hk : k ∈ U) (hne : p ≠ k)
    (hl : ¬Link D F P U p k) {ℓ : ι → ℝ} (hn : 0 ≤ ℓ) {b : ℝ} (hf : fee ℓ P ≤ b) :
    PairPoint D F S I ℓ b p k := by
  obtain ⟨⟨x,hx⟩,hv⟩ := ha.vertex h p hp k hk hne hl
  obtain ⟨v,hc,_⟩ := hx.corner h.data.rows 0
  have he := hc.vertex hc.1.onFace hv (Subset.refl U) (fun _ h₁ h₂ ↦ (h₂ h₁).elim)
  refine ⟨v,he,hw.fiber ?_ hc.1,(fee_mono hn hc.1.onFace).trans hf⟩
  intro i _ hi
  exact pair_out (fun e ↦ hi (e.symm ▸ hp)) (fun e ↦ hi (e.symm ▸ hk))

end GroupOptimization.TrimodularIP.Positive
