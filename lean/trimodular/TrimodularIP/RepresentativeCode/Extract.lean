import TrimodularIP.RepresentativeCode.Expanded

/-! # Pulling a computed majorant back to the original coordinates -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Function
namespace Slots

variable {k : ℕ} {A : Mat ℚ n m} {D : Finset (Fin n)} {F : Fin k → Fin n → ℤ}
    {J : Finset (Fin k)} {r h a x : Fin n → ℤ} {b : Fin n → ℚ}

def extract (D : Finset (Fin n)) (g : Fin (n+k) → ℤ) := hide D fun i : Fin n ↦ g (i.castAdd k)

theorem extract_dot (g : Fin (n+k) → ℤ) (x : Fin n → ℤ) :
    extract D g ⬝ᵥ x = g ⬝ᵥ extendZeros k (hide D x) := by
  rw [extract,hide_dot,← blocks_dot (n := n) (k := k) g,blocks_zeros]
  simp [dotProduct,Fintype.sum_sum_type,pad]

theorem extract_real (g : Fin (n+k) → ℤ) (x : Fin n → ℝ) :
    realVec (extract D g) ⬝ᵥ x = realVec g ⬝ᵥ extendZeros k (hide D x) := by
  rw [extract,← hide_realVec,hide_dot,← blocks_dot (n := n) (k := k) (realVec g),blocks_zeros]
  simp [dotProduct,Fintype.sum_sum_type,pad]

theorem zero_mem (h : Padded F J) {y : Fin n → ℝ} (hy : y ∈ image A) :
    extendZeros k (hide D y) ∈ project (image (joined A D F)) (marks n J) := by
  rw [exterior h _,blocks_zeros]
  have he : pad (Fin k) (hide D y) = graphMap (0 : Fin k → Fin n → ℤ) (hide D y) := by
    ext i
    cases i <;> simp [pad]
  rw [he]
  exact graphMap_mem _ (hide_mem _ hy)

/-- Original indices omitted from E′, including every internal coordinate
and the discarded exterior component indices from the expanded problem. -/
def omittedRows (D : Finset (Fin n)) (R : Finset (Fin (n+k))) :=
  univ.filter fun i : Fin n ↦ i ∈ D ∨ i.castAdd k ∈ R

theorem extract_vanish {R : Finset (Fin (n+k))} {g : Fin (n+k) → ℤ}
    (hg : ∀ j ∈ R, g j = 0) (i : Fin n) (hi : i ∈ omittedRows D R) :
    extract D g i = 0 := by
  by_cases h : i ∈ D
  · simp [extract, h]
  have he := ((mem_filter.mp hi).2).resolve_left h
  simp [extract, h, hg _ he]

/-- A projected exterior point need only lift to the original space, not
to its intersection with the box. The box is imposed after projection. -/
theorem projected_mem (h : Padded F J) (R : Finset (Fin (n+k)))
    {v : Fin n → ℝ} (hv : v ∈ project (image A) (omittedRows D R)) :
    extendZeros k (hide D v) ∈ project (project (image (joined A D F)) (marks n J)) R := by
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hv
  refine mem_project.mpr ⟨_,zero_mem (D := D) h hy,?_⟩
  ext i
  cases i using Fin.addCases with
  | left i =>
    by_cases hi : i ∈ D <;> by_cases hr : i.castAdd k ∈ R <;>
      simp [extendZeros,hide,omittedRows,hi,hr]
  | right i => simp [extendZeros,hide]

namespace ExpansionData

variable (e : ExpansionData A D F J p r h a)
    (hb : 0 ≤ b) (hc : Covers (project (image A) D) p a (fun i ↦ (b i : ℝ)) 18)
    (hx : realVec x ∈ image A) (hn : 0 ≤ x)

abbrev start (e : ExpansionData A D F J p r h a)
    (hb : 0 ≤ b) (hc : Covers (project (image A) D) p a (fun i ↦ (b i : ℝ)) 18)
    (hx : realVec x ∈ image A) (hn : 0 ≤ x) : Batch where
  n := n+k
  m := m
  p := p
  A := joined A D F
  I := marks n J
  r := extendZeros k r
  h := extendZeros k a
  b := extendZeros k b
  x := extendZeros k (hide D x)
  setup := e.setup
  desc := e.descent
  prices := e.prices hb hc
  price_nn := extend_nn k hb
  nonneg := extend_nn k (hide_nonneg D hn)
  member := by
    rw [extend_real,← hide_realVec]
    exact zero_mem e.padded hx

theorem extracted {g : Fin (n+k) → ℤ} (hg : (e.start hb hc hx hn).Result g)
    (v : Fin n → ℤ) (hv : realVec v ∈ image A) :
    extract D g ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p] := by
  let w := expandVec D F v ∘ finSumFinEquiv.symm
  have he : blocks (n := n) (k := k) w = expandVec D F v := by ext; simp [blocks,w]
  have hm : realVec w ∈ image (joined A D F) := by
    rw [joined_matches _]
    change realVec (blocks w) ∈ _
    rw [he]
    exact expand_mem _ _ hv
  have eq : extendZeros k (hide D v) = hide (marks n J) w := by
    apply blocks_inj n k
    rw [blocks_zeros,hide_int e.padded hm,he,hide_expand,graph_zero]
  rw [extract_dot,eq,← e.value hv he]
  exact hg.1 w hm

private theorem limit_of_bound {g : Fin (n+k) → ℤ} {W : Submodule ℝ (Fin (n+k) → ℝ)}
    (hg : Bound W (extendZeros k (hide D x)) g (support (extendZeros k r))ᶜ
      (charge (extendZeros k b)) (1/12)) (hn : 0 ≤ x)
    (v : Fin n → ℝ) (hv : extendZeros k (hide D v) ∈ W)
    (hl : -realVec x ≤ v) (hu : v ≤ realVec x) :
    realVec (extract D g) ⬝ᵥ v ≤ 3 * cost (realVec r) (realVec (hide D x)) +
      36 * charge b (realVec (hide D x)) := by
  rw [extract_real]
  have hl' : -realVec (extendZeros k (hide D x)) ≤ extendZeros k (hide D v) := by
    have he : -extendZeros k (hide D (realVec x)) = extendZeros k (hide D (-realVec x)) := by
      rw [hide_neg]
      ext i;cases i using Fin.addCases <;> simp [extendZeros]
    rw [extend_real,← hide_realVec,he]
    exact extend_mono k (hide_mono D hl)
  have hu' : extendZeros k (hide D v) ≤ realVec (extendZeros k (hide D x)) := by
    rw [extend_real,← hide_realVec]
    exact extend_mono k (hide_mono D hu)
  refine (hg _ hv hl' hu').trans ?_
  change majorant (support (extendZeros k r))ᶜ (charge (extendZeros k b)) (1/12)
    (realVec (extendZeros k (hide D x))) ≤ _
  simp only [majorant_eval,compl_compl,show 3 / (1 / 12 : ℝ) = 36 by norm_num,extend_real]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hn' : 0 ≤ realVec (hide D x) := fun i ↦ by simpa using hide_nonneg D hn i
    refine (restricted_mass _ (extend_nn k hn')).trans_eq ?_
    rw [extend_real,cost,cost,← Equiv.sum_comp (finSumFinEquiv (m := n) (n := k))]
    simp [Fintype.sum_sum_type,extendZeros]
  · apply le_of_eq
    congr 1
    change (fun i ↦ ((extendZeros k b i : ℚ) : ℝ)) ⬝ᵥ _ = (fun i ↦ (b i : ℝ)) ⬝ᵥ _
    rw [← blocks_dot,blocks_zeros]
    simp [dotProduct,Fintype.sum_sum_type,extendZeros,pad]

theorem limit {g : Fin (n+k) → ℤ} (hg : (e.start hb hc hx hn).Result g)
    (v : Fin n → ℝ) (hv : v ∈ image A) (hl : -realVec x ≤ v) (hu : v ≤ realVec x) :
    realVec (extract D g) ⬝ᵥ v ≤ 3 * cost (realVec r) (realVec (hide D x)) +
      36 * charge b (realVec (hide D x)) := by
  exact limit_of_bound hg.2 hn v (zero_mem e.padded hv) hl hu

include e hn in
theorem projectedLimit {g : Fin (n+k) → ℤ} {R : Finset (Fin (n+k))}
    (hg : Bound (project (project (image (joined A D F)) (marks n J)) R)
      (extendZeros k (hide D x)) g (support (extendZeros k r))ᶜ
      (charge (extendZeros k b)) (1/12))
    (v : Fin n → ℝ) (hv : v ∈ project (image A) (omittedRows D R))
    (hl : -realVec x ≤ v) (hu : v ≤ realVec x) :
    realVec (extract D g) ⬝ᵥ v ≤ 3 * cost (realVec r) (realVec (hide D x)) +
      36 * charge b (realVec (hide D x)) := by
  exact limit_of_bound hg hn v (projected_mem e.padded R hv) hl hu

end ExpansionData
end Slots
end GroupOptimization.TrimodularIP.RepresentativeCode
