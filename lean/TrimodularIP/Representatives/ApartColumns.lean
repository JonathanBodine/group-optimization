import TrimodularIP.Representatives.BalancedSigns
import TrimodularIP.Toolkit.Minor

/-! # Simultaneous inverse columns for separate components, Lemma 4.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites Toolkit
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ}

omit [Fintype κ] in
/-- Choose one pivot per distinct witness and keep all ordinary coordinates
outside their supports. A circuit on the union belongs to just one block,
so these readings separate the entire space. -/
theorem Apart.pivots {A : Finset (ι → ℤ)} (ha : Apart V A) (hv : UnitSpace V)
    (hc : ∀ q ∈ A, Circuit V q) :
    ∃ S : Set ι, Separates V S ∧
      ∀ q ∈ A, ∃ i ∈ S, q i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → q j = 0 := by
  have nz (q : A) : ∃ i, q.val i ≠ 0 := by
    obtain ⟨i,hi⟩ := exists_coord (hc _ q.property).elementary.ne
    exact ⟨i,by simpa using hi⟩
  choose p hp using nz
  let S := Set.range p ∪ (blocks A)ᶜ
  refine ⟨S,?_,?_⟩
  · intro z hz he
    by_contra hn
    obtain ⟨i,hi⟩ := exists_coord hn
    obtain ⟨r,hr,hconf,_⟩ := conformalAt hv.stable hz hi
    have hoff (j) (hj : j ∈ S) : realVec r j = 0 := (hconf j).1 (he j hj)
    have hs : support r ⊆ blocks A := by
      intro j hj
      by_contra h
      exact hj (by simpa using hoff j (.inr h))
    obtain ⟨q,hq,hsub⟩ := ha.subset hr hs
    let a : A := ⟨q,hq⟩
    exact hr.elementary.ne (elementary_zero (hc _ hq).elementary hr.elementary.mem
      (by simpa using hsub) (show realVec q (p a) ≠ 0 by simpa [a] using hp a)
      (hoff _ (.inl ⟨a,rfl⟩)))
  · intro q hq
    let a : A := ⟨q,hq⟩
    refine ⟨p a,.inl ⟨a,rfl⟩,hp a,?_⟩
    rintro j (⟨b,rfl⟩|hj) hne
    · by_contra h
      have hab : q ≠ b.val := fun e ↦ hne (congrArg p (Subtype.ext e.symm))
      exact ha q hq _ b.property hab _ h _ (hp b) ⟨q,hc _ hq,h,h⟩
    exact by_contra fun h ↦ hj ⟨q,hq,h⟩

/-- The common basis uses only ordinary coordinates. Evaluations on the
appended rows are therefore entries of its inverse columns, up to sign. -/
theorem Apart.inverseColumns {A : Finset (ι → ℤ)} (ha : Apart V A)
    (hv : UnitSpace V) (hg : UnitSpace (graph V F)) (hc : ∀ q ∈ A, Circuit V q) :
    ∃ (B : Set (ι ⊕ κ)) (H : CoordBasis (graph V F) B),
      B ⊆ Set.range Sum.inl ∧
      ∀ q ∈ A, ∃ (j : B) (s : ℤ), |s| = 1 ∧ graphVec F q = s • (coord H).col j := by
  obtain ⟨S,hs,hp⟩ := ha.pivots hv hc
  have hsep : Separates (graph V F) (Sum.inl '' S) := by
    rintro _ ⟨x,hx,rfl⟩ he
    rw [hs _ hx (fun i hi ↦ he _ ⟨i,hi,rfl⟩),map_zero]
  obtain ⟨B,hB,H⟩ := chooseBasis hg hsep
  refine ⟨B,H,fun _ hi ↦ Set.image_subset_range _ _ (hB hi),?_⟩
  intro q hq
  obtain ⟨i,_,hi,hoff⟩ := hp q hq
  have hz (k) (hk : k ∈ B) (hne : k ≠ Sum.inl i) : graphVec F q k = 0 := by
    obtain ⟨l,hl,rfl⟩ := hB hk
    exact hoff _ hl (fun e ↦ hne (congrArg Sum.inl e))
  have hm := (baseCircuit F (hc _ hq)).elementary
  have hb : Sum.inl i ∈ B := by
    by_contra h
    apply hm.ne
    apply H.sep _ hm.mem
    intro k hk
    simp [hz k hk (fun e ↦ h (e ▸ hk))]
  let j : B := ⟨Sum.inl i,hb⟩
  have hu := hv.unit q (hc _ hq) i
  refine ⟨j,q i,le_antisymm hu (Int.add_one_le_of_lt (abs_pos.mpr hi)),realVec_injective ?_⟩
  have he : realVec (q i • (coord H).col j) = (q i : ℝ) • realVec ((coord H).col j) := by
    ext k
    simp
  rw [he]
  apply H.sep.ext hm.mem ((graph V F).smul_mem _ (coord_spec H j).1.elementary.mem)
  intro k hk
  by_cases e : k = j.val
  · rw [e]
    simp only [realVec_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
      (coord_spec H j).2.1,Int.cast_one,mul_one]
    rfl
  simp only [realVec_apply,hz k hk e,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    (coord_spec H j).2.2 k hk e,Int.cast_zero,mul_zero]

/-- Submatrix selectors may repeat a witness or an exchange form. -/
theorem apartColumns {n : ℕ} (hv : UnitSpace V) (hg : UnitSpace (graph V F))
    (Q : Fin n → ι → ℤ) (hc : ∀ i, Circuit V (Q i)) (ha : Apart V (Finset.univ.image Q))
    (g : Fin n → κ) : |(Matrix.of (fun i j ↦ F (g i) ⬝ᵥ Q j)).det| ≤ 1 := by
  obtain ⟨B,H,_,hcol⟩ := ha.inverseColumns hv hg (by
    rintro q hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact hc j)
  choose b s hs he using fun j ↦ hcol (Q j) (mem_image_of_mem Q (mem_univ j))
  let M := (coord H).submatrix (fun i ↦ Sum.inr (g i)) b
  have ht : M.IsTotallyUnimodular := (coord_tu H hg).submatrix _ _
  have hd : |M.det| ≤ 1 :=
    (Polyhedra.sign_iff_abs_le _).mp (ht n id id injective_id injective_id)
  have eq : Matrix.of (fun i j ↦ F (g i) ⬝ᵥ Q j) = Matrix.of (fun i j ↦ s j * M i j) := by
    ext i j
    exact congrFun (he j) (Sum.inr (g i))
  rw [eq, det_mul_row, abs_mul, Finset.abs_prod]
  simpa [hs] using hd

end GroupOptimization.TrimodularIP.Representatives
