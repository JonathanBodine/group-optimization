import TrimodularIP.RepresentativeCode.Names

/-! # Computing the component labels in Lemma 4.3(c)

Restrict the rational internal space to the two colors, negating one class.
Its annihilator equates the ends of every edge. Each component indicator
belongs to this annihilator by the descent of the exchange forms.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

variable {A : Mat ℚ m n} {V : Submodule ℝ (Fin n → ℝ)} {I : Finset (Fin n)}
    {r : Fin n → ℤ} {c : Fin n → Fin p} {a b : Fin p}

def Describes (A : Mat ℚ m n) (V : Submodule ℝ (Fin n → ℝ)) :=
  ∀ z : Fin n → ℚ, A *ᵥ z = 0 ↔ (fun i ↦ (z i : ℝ)) ∈ V

theorem mem_paired {ι : Type} {I : Finset ι} {c : ι → Fin p} {a b : Fin p} {i : ι} :
    i ∈ paired I c a b ↔ i ∈ part I c a ∨ i ∈ part I c b := mem_union

def weight (I : Finset (Fin n)) (c : Fin n → Fin p) (a b : Fin p) (i : Fin n) : ℚ :=
  if i ∈ paired I c a b then (side c a i : ℚ) else 0

def componentMatrix (A : Mat ℚ m n) (I : Finset (Fin n)) (c : Fin n → Fin p) (a b : Fin p) :
    Mat ℚ n n := Matrix.of fun i j ↦ Resign.project A j i * weight I c a b j

theorem annihilates {x : Fin n → ℚ} (hx : componentMatrix A I c a b *ᵥ x = 0)
    (z : Fin n → ℚ) (hz : A *ᵥ z = 0) : z ⬝ᵥ (fun j ↦ weight I c a b j * x j) = 0 := by
  have h : (fun j ↦ weight I c a b j * x j) ᵥ* Resign.project A = 0 := by
    ext i
    simpa [componentMatrix,vecMul,mulVec,dotProduct,mul_assoc,mul_comm,mul_left_comm]
      using congrFun hx i
  rw [dotProduct_comm,← project_fix hz,dotProduct_mulVec,h,zero_dotProduct]

theorem equal_edge (ha : Describes A (inside V I)) (hc : Valid V I c) (hab : a ≠ b)
    {i j : Fin n} (h : colorEdge V I c a b i j)
    {x : Fin n → ℚ} (hx : componentMatrix A I c a b *ᵥ x = 0) : x i = x j := by
  obtain ⟨hi,hj,q,hq,hn,hqi,hqj⟩ := h
  have hz : A *ᵥ (fun l ↦ (q l : ℚ)) = 0 :=
    (ha _).mpr (by
      rw [show (fun i ↦ ((q i : ℚ) : ℝ)) = Circuits.realVec q by ext; simp]
      exact hq.elementary.mem)
  have e := annihilates hx _ hz
  have hne := parts_ne hab hi hj
  have hi' : i ∈ paired I c a b := mem_paired.mpr (.inl hi)
  have hj' : j ∈ paired I c a b := mem_paired.mpr (.inr hj)
  have hbj := (mem_filter.mp hj).2
  have hbj' : c j ≠ a := hbj.symm ▸ hab.symm
  have hu (d : Fin p) (k : Fin n) (hk : k ∈ part I c d) (hqk : q k = 1) :
      ∀ l ∈ part I c d, l ≠ k → q l = 0 := by
    obtain ⟨l,_,_,hl⟩ := hc.unique hq hn d
    have : k = l := by by_contra hh; exact one_ne_zero (hqk.symm.trans (hl k hk hh))
    exact this.symm ▸ hl
  unfold dotProduct at e
  rw [← sum_subset (subset_univ ({i,j} : Finset (Fin n))) (by
    intro l _ hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    by_cases hp : l ∈ paired I c a b
    · have hq0 := (mem_paired.mp hp).elim
        (fun he ↦ hu a i hi hqi l he hl.1) (fun he ↦ hu b j hj hqj l he hl.2)
      simp [hq0]
    simp [weight,hp])] at e
  simp [hne,hqi,hqj,weight,hi',hj',side,(mem_filter.mp hi).2,hbj'] at e
  linarith

theorem component_indicator (ha : Describes A (inside V I)) {L : Fin n → Fin n}
    {F : Fin n → Fin n → ℤ} (hf : ExchangeForms V I c a b L F) (j : Fin n) :
    componentMatrix A I c a b *ᵥ (fun l ↦ if L l = j then 1 else 0) = 0 := by
  ext i
  let z := (Resign.project A).col i
  let y := fun k ↦ (z k : ℝ)
  have hy : y ∈ inside V I := (ha _).mp (Resign.lands A i)
  have h : realVec (exchangeRow I c a b L j) ⬝ᵥ y = 0 := by
    rw [← (hf j).eq _ hy.1]
    apply sum_eq_zero
    intro k _
    by_cases hk : k ∈ I
    · simp [(hf j).exterior _ hk]
    have hz : y k = 0 := by
      by_contra he
      exact hk ((mem_inside.mp hy).2 he)
    rw [hz,mul_zero]
  apply Rat.cast_injective (α := ℝ)
  simp only [componentMatrix, mulVec,dotProduct,of_apply,Pi.zero_apply,Rat.cast_sum,
    Rat.cast_zero,Rat.cast_mul]
  rw [← h]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ∈ paired I c a b <;> by_cases he : L k = j <;>
    simp [exchangeRow,weight,hk,he,y,z,col,mul_comm]

theorem labels_spec (ha : Describes A (inside V I)) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hab : a ≠ b) :
    Labels V I c a b (names (componentMatrix A I c a b)) := by
  intro i j
  rw [names_iff]
  constructor
  · intro h
    obtain ⟨L,hl⟩ := label_exists V I c a b
    obtain ⟨F,hf⟩ := hl.descend s hc hab
    have e := h _ (component_indicator ha hf (L j))
    exact (hl i j).mp (by simpa using e)
  intro h x hx
  induction h with
  | rel i j h => exact equal_edge ha hc hab h hx
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end GroupOptimization.TrimodularIP.RepresentativeCode
