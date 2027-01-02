import TrimodularIP.Representatives.Trivial

/-! # Signed copies and their projection

Adjoin one coordinate for each internal copy, then hide the original
internal positions. Zero padding preserves the original index type.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {h k r q : ι → ℤ} {p : ℕ} {D : Set ι}
  {x b : ι → ℝ} {δ β : ℝ}

def Copies (F : κ → ι → ℤ) : Prop :=
  ∀ j, F j = 0 ∨ ∃ i t, |t| ≤ (1 : ℤ) ∧ F j = Pi.single i t

theorem Copies.circuit (hf : Copies F) (hq : Circuit (graph V F) (graphVec F q)) :
    Circuit V q := by
  have hm := graph_base hq.elementary.mem
  have he := hq.elementary
  rw [real_graphVec] at he
  refine ⟨⟨fun h ↦ he.ne (by rw [h,map_zero]),hm,?_⟩,?_⟩
  · intro y hy hn hs
    have hy' : graphMap F y ≠ 0 := fun h ↦ hn (graphMap_injective F (h.trans (map_zero _).symm))
    have sub : support (graphMap F y) ⊆ support (graphMap F (realVec q)) := by
      intro i hi
      cases i with
      | inl i => exact hs hi
      | inr j =>
        simp only [mem_support,graphMap_inr] at hi ⊢
        rcases hf j with h|⟨i,t,_,h⟩
        · simp [h] at hi
        have ht : realVec (F j) = Pi.single i (t : ℝ) := by
          ext k
          by_cases hk : k = i <;> simp [h,hk]
        rw [ht,single_dotProduct] at hi ⊢
        exact mul_ne_zero (left_ne_zero_of_mul hi) (hs (right_ne_zero_of_mul hi))
    have eq := he.minimal _ (graphMap_mem _ hy) hy' sub
    have ht : support (graphMap F (realVec q)) ⊆ support (graphMap F y) := eq.symm.subset
    exact Set.Subset.antisymm hs (fun i hi ↦ ht (a := Sum.inl i) hi)
  · apply Nat.eq_one_of_dvd_one
    rw [← hq.primitive]
    apply Finset.dvd_gcd
    intro i _
    cases i with
    | inl i => exact gcd_dvd (f := fun a ↦ (q a).natAbs) (mem_univ i)
    | inr j =>
      rcases hf j with h|⟨i,t,_,h⟩
      · simp [h]
      rw [graphVec_inr,h,single_dotProduct,Int.natAbs_mul]
      exact dvd_mul_of_dvd_right (gcd_dvd (f := fun a ↦ (q a).natAbs) (mem_univ i)) _

theorem Copies.unit (hf : Copies F) (hv : UnitSpace V) : UnitSpace (graph V F) := by
  refine ⟨stable_graph hv.stable _,fun w hw j ↦ ?_⟩
  obtain ⟨q,_,rfl⟩ := graph_lattice hw.elementary.mem
  have hu := hv.unit _ (hf.circuit hw)
  cases j with
  | inl i => exact hu i
  | inr j =>
    rcases hf j with h|⟨i,t,ht,h⟩
    · simp [h]
    rw [graphVec_inr,h,single_dotProduct,abs_mul]
    exact (mul_le_mul ht (hu i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

def internal (ι κ : Type) [Fintype κ] : Finset (ι ⊕ κ) :=
  univ.map ⟨Sum.inr,Sum.inr_injective⟩

omit [Fintype ι] in
@[simp] theorem internal_left (i : ι) : (Sum.inl i : ι ⊕ κ) ∉ internal ι κ := by
  simp [internal]

omit [Fintype ι] in
@[simp] theorem internal_right (j : κ) : (Sum.inr j : ι ⊕ κ) ∈ internal ι κ := by
  simp [internal]

def expanded (V : Submodule ℝ (ι → ℝ)) (D : Set ι) (F : κ → ι → ℤ) :=
  project (graph V F) (Sum.inl '' D)

def expandVec (D : Set ι) (F : κ → ι → ℤ) (q : ι → ℤ) :=
  hide (Sum.inl '' D) (graphVec F q)

omit [Fintype κ] in
@[simp] theorem expanded_left (D : Set ι) (F : κ → ι → ℤ) (q : ι → ℤ) (i : ι) :
    expandVec D F q (.inl i) = hide D q i := by simp [expandVec,hide]

omit [Fintype κ] in
@[simp] theorem expanded_right (D : Set ι) (F : κ → ι → ℤ) (q : ι → ℤ) (j : κ) :
    expandVec D F q (.inr j) = F j ⬝ᵥ q := by simp [expandVec,hide]

omit [Fintype κ] in
theorem expand_mem (D : Set ι) (F : κ → ι → ℤ) (hq : realVec q ∈ V) :
    realVec (expandVec D F q) ∈ expanded V D F := by
  rw [expandVec,← hide_realVec,real_graphVec]
  exact hide_mem _ (graphMap_mem _ hq)

theorem hide_expand (D : Set ι) (F : κ → ι → ℤ) (q : ι → ℤ) :
    hide (internal ι κ : Set (ι ⊕ κ)) (expandVec D F q) =
      graphVec (0 : κ → ι → ℤ) (hide D q) := by
  ext i
  cases i <;> simp [hide]

theorem expanded_project (V : Submodule ℝ (ι → ℝ)) (D : Set ι) (F : κ → ι → ℤ) :
    project (expanded V D F) (internal ι κ) = graph (project V D) (0 : κ → ι → ℤ) := by
  have he (x : ι → ℝ) :
      hide (internal ι κ : Set (ι ⊕ κ)) (hide (Sum.inl '' D) (graphMap F x)) =
        graphMap (0 : κ → ι → ℤ) (hide D x) := by
    ext i
    cases i <;> simp [hide]
  ext w
  rw [mem_project, graph_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hy
    obtain ⟨x,hx,rfl⟩ := graph_mem.mp hz
    exact ⟨_,hide_mem D hx,(he x).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    exact ⟨_,hide_mem _ (graphMap_mem F hx),he x⟩

end GroupOptimization.TrimodularIP.Representatives
