import TrimodularIP.Positive.Sampling

/-!
# A single support patch containing all selected witnesses
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b : ℝ} {p k l : ι}

variable {U : Finset ι}

theorem join_supports {α : Type} [Fintype α] (hl : 0 ≤ ℓ) (hb : 0 ≤ b)
    (A : α → Prop) (R : α → (Fin n → ℝ) → Prop)
    (h : ∀ i, A i → ∃ x, R i x ∧ Within (supp D x) S I U ∧ fee ℓ (supp D x) ≤ b) :
    ∃ P, Within P S I U ∧ fee ℓ P ≤ Fintype.card α * b ∧
      ∀ i, A i → ∃ x, R i x ∧ On D P x := by
  have he (i) : ∃ Q, Within Q S I U ∧ fee ℓ Q ≤ b ∧
      (A i → ∃ x, R i x ∧ On D Q x) := by
    by_cases hi : A i
    · obtain ⟨x,hx,hw,hf⟩ := h i hi
      exact ⟨_,hw,hf,fun _ ↦ ⟨_,hx,fun _ h' ↦ h'⟩⟩
    exact ⟨∅,⟨Set.empty_subset _,fun _ _ e ↦ False.elim e⟩,by rw [fee_empty];exact hb,
      fun h' ↦ False.elim (hi h')⟩
  choose Q hw hf hr using he
  let P := ⋃ i ∈ (univ : Finset α), Q i
  have hP (i : α) : Q i ⊆ P := fun _ he ↦
    Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_univ i,he⟩⟩
  have hp (i) (hi : i ∈ P) : ∃ j, i ∈ Q j := by simpa [P] using hi
  refine ⟨P,⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hp _ hi
    exact (hw j).1 hj
  · intro i hi hi'
    obtain ⟨j,hj⟩ := hp _ hi'
    exact (hw j).2 i hi hj
  · apply (fee_iUnion hl univ Q).trans
    simpa only [card_univ,nsmul_eq_mul] using
      (sum_le_card_nsmul univ (fun i ↦ fee ℓ (Q i)) b (fun i _ ↦ hf i))
  intro i hi
  obtain ⟨x,hx,hx'⟩ := hr i hi
  exact ⟨x,hx,hx'.mono (hP _)⟩

omit [Fintype ι] [Fintype κ] in
theorem Fiber.within {a : ι → ℝ} (h : Fiber D F S I a y)
    (hz : ∀ i, i ∉ U → a i = 0) : Within (supp D y) S I U := by
  refine ⟨h.onFace,fun i hi he ↦ ?_⟩
  by_contra hn
  exact he ((h.readings _ hi).trans (hz i hn))

omit [Fintype ι] [Fintype κ] in
theorem Fiber.down {a : ι → ℝ} (h : Fiber D F S I a y) (hu : U ⊆ I)
    (ho : On D P y) : Fiber D F P U a y :=
  ⟨ho,h.slab,fun i hi ↦ h.readings i (hu hi)⟩


omit [Fintype κ] in
theorem pair_supports (hl : 0 ≤ ℓ) (hb : 0 ≤ b) (U : Finset ι) :
    ∃ P, Within P S I U ∧ fee ℓ P ≤ (U.card:ℝ)^2 * b ∧
      ∀ p ∈ U, ∀ k ∈ U, PairPoint D F S I ℓ (b/4) p k →
        ∃ x, Fiber D F S I (pair p k) x ∧ On D P x := by
  let A : U × U → Prop := fun a ↦ PairPoint D F S I ℓ (b/4) a.1 a.2
  let R : U × U → (Fin n → ℝ) → Prop := fun a ↦ Fiber D F S I (pair a.1 a.2)
  have hs (a) (ha : A a) : ∃ x, R a x ∧ Within (supp D x) S I U ∧ fee ℓ (supp D x) ≤ b := by
    obtain ⟨x,_,hx,hf⟩ := ha
    exact ⟨x,hx,hx.within (fun i hi ↦ pair_out (fun e ↦ hi (e.symm ▸ a.1.property))
      (fun e ↦ hi (e.symm ▸ a.2.property))),by linarith⟩
  obtain ⟨P,hw,hf,h⟩ := join_supports hl hb A R hs
  exact ⟨P,hw,by simpa [pow_two] using hf,fun p hp k hk ↦ h (⟨p,hp⟩,⟨k,hk⟩)⟩

omit [Fintype κ] in
theorem triple_supports (hl : 0 ≤ ℓ) (hb : 0 ≤ b) (U : Finset ι) :
    ∃ P, Within P S I U ∧ fee ℓ P ≤ (U.card:ℝ)^3 * b ∧
      ∀ p ∈ U, ∀ k ∈ U, ∀ l ∈ U, TriplePoint D F S I ℓ b p k l →
        ∃ x, Fiber D F S I (midpointAt p k l) x ∧ On D P x := by
  let A : U × U × U → Prop := fun a ↦ TriplePoint D F S I ℓ b a.1 a.2.1 a.2.2
  let R : U × U × U → (Fin n → ℝ) → Prop := fun a ↦ Fiber D F S I (midpointAt a.1 a.2.1 a.2.2)
  have hs (a) (ha : A a) : ∃ x, R a x ∧ Within (supp D x) S I U ∧ fee ℓ (supp D x) ≤ b := by
    obtain ⟨x,hx,hf⟩ := ha
    refine ⟨x,hx,hx.within (fun i hi ↦ ?_),hf⟩
    have h₁ : i ≠ a.1.val := fun e ↦ hi (e.symm ▸ a.1.property)
    have h₂ : i ≠ a.2.1.val := fun e ↦ hi (e.symm ▸ a.2.1.property)
    have h₃ : i ≠ a.2.2.val := fun e ↦ hi (e.symm ▸ a.2.2.property)
    simp [midpointAt,single,h₁,h₂,h₃]
  obtain ⟨P,hw,hf,h⟩ := join_supports hl hb A R hs
  exact ⟨P,hw,by simpa [pow_succ,mul_assoc] using hf,
    fun p hp k hk l hl ↦ h (⟨p,hp⟩,⟨k,hk⟩,⟨l,hl⟩)⟩

end GroupOptimization.TrimodularIP.Positive
