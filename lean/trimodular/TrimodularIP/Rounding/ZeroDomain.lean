import TrimodularIP.Sites.Shade
import TrimodularIP.Representatives.Copies

/-! # The zero face and the section clearing three marks in Appendix A.4

The integral dual row a of Lemma 5.4 represents H = s − 2X₀. Its
nonnegativity makes H = 0 a coordinate face. The three incident
pairs let us clear the other marks in any lift without changing its
projection. The remaining coordinate reads −H in this section.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset Function Representatives Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a v x : ι → ℤ}

def zeroDomain (V : Submodule ℝ (ι → ℝ)) (a : ι → ℤ) : Set ι :=
  {i | ∃ y ∈ V, 0 ≤ y ∧ realVec a ⬝ᵥ y = 0 ∧ y i ≠ 0}

theorem fullZero (V : Submodule ℝ (ι → ℝ)) (a : ι → ℤ) :
    ∃ y ∈ V, 0 ≤ y ∧ realVec a ⬝ᵥ y = 0 ∧ support y = zeroDomain V a := by
  have ex (i) : ∃ y ∈ V, 0 ≤ y ∧ realVec a ⬝ᵥ y = 0 ∧ (i ∈ zeroDomain V a → y i ≠ 0) := by
    by_cases hi : i ∈ zeroDomain V a
    · obtain ⟨y,hy,hn,he,hi⟩ := hi
      exact ⟨y,hy,hn,he,fun _ ↦ hi⟩
    exact ⟨0,V.zero_mem,le_rfl,dotProduct_zero _,fun h ↦ (hi h).elim⟩
  choose y hy hn he hi using ex
  have hm := V.sum_mem (t := univ) (f := y) (fun i _ ↦ hy i)
  have hp : 0 ≤ ∑ i, y i := sum_nonneg fun i _ ↦ hn i
  have hz : realVec a ⬝ᵥ (∑ i, y i) = 0 := by rw [dotProduct_sum];simp [he]
  refine ⟨_,hm,hp,hz,Set.Subset.antisymm (fun i h ↦ ⟨_,hm,hp,hz,h⟩) ?_⟩
  intro i h
  change (∑ j, y j) i ≠ 0
  rw [Finset.sum_apply]
  exact ((lt_of_le_of_ne (hn i i) (hi i h).symm).trans_le
    (single_le_sum (f := fun j ↦ y j i) (fun j _ ↦ hn j i) (mem_univ i))).ne'

theorem offZero (ha : 0 ≤ a) {i : ι} (hi : i ∈ zeroDomain V a) : a i = 0 := by
  obtain ⟨y,_,hn,he,hi⟩ := hi
  have h := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) ↦
    mul_nonneg (show 0 ≤ realVec a j by simpa using ha j) (show 0 ≤ y j from hn j))).mp
    he i (mem_univ i)
  simpa using (mul_eq_zero.mp h).resolve_right hi

theorem visible (ha : 0 ≤ a) (y : ι → ℝ) :
    realVec a ⬝ᵥ hide (zeroDomain V a) y = realVec a ⬝ᵥ y := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ zeroDomain V a
  · simp [offZero ha hi]
  simp [hi]

def cleared (m : Fin 4 → ι) := {i | ∀ j, j ≠ 0 → i ≠ m j}

theorem clearLeaves (ha : Shade V m 0 a) (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q)
    (y : ι → ℝ) (hy : y ∈ V) :
    ∃ z ∈ inside V (cleared m), hide (zeroDomain V a) z = hide (zeroDomain V a) y := by
  obtain ⟨p,hp⟩ := hadj 1 (by decide)
  obtain ⟨q,hq⟩ := hadj 2 (by decide)
  obtain ⟨r,hr⟩ := hadj 3 (by decide)
  have hzero {t : ι → ℤ} {j : Fin 4} (h : PairRay V m 0 j t) (hj : 0 ≠ j) :
      hide (zeroDomain V a) (realVec t) = 0 := by
    apply hide_eq_zero.mpr
    intro i hi
    refine ⟨_,h.point.1,fun l ↦ by simpa using h.point.2 l,?_,hi⟩
    rw [realVec_dot,ha.eval h.point.1,h.total hj,h.2.2]
    norm_num
  let z := y - y (m 1) • realVec p - y (m 2) • realVec q - y (m 3) • realVec r
  refine ⟨z,mem_inside.mpr ⟨V.sub_mem (V.sub_mem (V.sub_mem hy (V.smul_mem _ hp.point.1))
    (V.smul_mem _ hq.point.1)) (V.smul_mem _ hr.point.1),?_⟩,?_⟩
  · rintro i hi j hj rfl
    apply hi
    fin_cases j <;> simp_all only [Fin.zero_eta,ne_eq,not_true_eq_false]
    all_goals simp [z,hp.2.2,hq.2.2,hr.2.2]
  · simp only [z,hide_sub,hide_smul,hzero hp (by decide),hzero hq (by decide),
      hzero hr (by decide),smul_zero,sub_zero]

theorem negative_center (ha : Shade V m 0 a) {z : ι → ℝ} (hz : z ∈ inside V (cleared m)) :
    realVec a ⬝ᵥ hide (zeroDomain V a) z = -z (m 0) := by
  obtain ⟨hz,hs⟩ := mem_inside.mp hz
  have e (j : Fin 4) (hj : j ≠ 0) : z (m j) = 0 := by
    by_contra h
    exact hs h j hj rfl
  rw [visible ha.pos,ha.reads _ hz,sum_eq_single 0 (fun j _ h ↦ e j h) (by simp)]
  ring

end GroupOptimization.TrimodularIP.Neighbors
