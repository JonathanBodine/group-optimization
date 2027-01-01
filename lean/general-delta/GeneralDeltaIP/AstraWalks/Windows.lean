import GeneralDeltaIP.AstraWalks.Heavy

/-! # Three successive intervals per deletion window

Bin vertices by the charge strictly before them. At a boundary at most
one unit can overshoot, even for many cycles charged at the same vertex.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open Finset GainGraphs GroupConstrainedIP roundingCycles_aux_Rounding
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G} {C : Fin t → SimpleCycle D}
  {w : Fin t → ℝ} {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)}
  (H : Contacts C U)

def mark (w : Fin t → ℝ) (v : Fin n) :=
  ∑ i ∈ H.S with refIndex H.R (H.x i) < refIndex H.R v, w i

def band (w : Fin t → ℝ) (l r : ℝ) :=
  H.R.verts.filter fun v ↦ l ≤ H.mark w v ∧ H.mark w v < r

def charged (T : Finset (Fin n)) := H.S.filter fun i ↦ H.x i ∈ T

theorem mono (h : Supply C w d a) {u v : Fin n} (le : refIndex H.R u ≤ refIndex H.R v) :
    H.mark w u ≤ H.mark w v := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ (h.mass i).le)
  intro i hi
  obtain ⟨hi,lt⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,lt.trans_le le⟩

omit [AddCommGroup G] in
private theorem inj {u v : Fin n} (hu : u ∈ H.R.verts) (hv : v ∈ H.R.verts)
    (eq : refIndex H.R u = refIndex H.R v) : u = v := by
  simp only [SimpleCycle.verts,List.mem_toFinset] at hu hv
  have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
  have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
  rw [← a,← b]
  congr 1

private def before (w : Fin t → ℝ) (r : ℝ) := H.S.filter fun i ↦ H.mark w (H.x i) < r

private theorem lower (h : Supply C w d a) (r : ℝ) (big : r ≤ ∑ i ∈ H.S, w i) :
    r ≤ ∑ i ∈ H.before w r, w i := by
  by_cases he : H.before w r = H.S
  · rwa [he]
  have ne := sdiff_nonempty.mpr (show ¬H.S ⊆ H.before w r from
    fun l ↦ he (Subset.antisymm (filter_subset _ _) l))
  obtain ⟨i,hi,le⟩ := exists_min_image _ (fun i ↦ refIndex H.R (H.x i)) ne
  obtain ⟨mem,no⟩ := mem_sdiff.mp hi
  have b : r ≤ H.mark w (H.x i) := le_of_not_gt (fun lt ↦ no (mem_filter.mpr ⟨mem,lt⟩))
  refine b.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ (h.mass j).le))
  intro j hj
  obtain ⟨m,l⟩ := mem_filter.mp hj
  exact by_contra (fun bad ↦ l.not_ge (le j (mem_sdiff.mpr ⟨m,bad⟩)))

private theorem upper (h : Supply C w d a) (r : ℝ) (nn : 0 ≤ r) :
    (∑ i ∈ H.before w r, w i) ≤ r+1 := by
  by_cases ne : (H.before w r).Nonempty
  · obtain ⟨i,hi,le⟩ := exists_max_image _ (fun i ↦ refIndex H.R (H.x i)) ne
    obtain ⟨m,l⟩ := mem_filter.mp hi
    refine le_trans ?_ (add_le_add l.le (h.load (H.x i)))
    rw [mark,sum_filter,sum_filter,← sum_filter_add_sum_filter_not (H.before w r)
      (fun j ↦ refIndex H.R (H.x j) < refIndex H.R (H.x i))]
    apply add_le_add
    · rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        (fun j _ _ ↦ (h.mass j).le)
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ (h.mass j).le)
    intro j hj
    obtain ⟨mj,nl⟩ := mem_filter.mp hj
    obtain ⟨sj,_⟩ := mem_filter.mp mj
    have eq := H.inj (H.onRef j sj) (H.onRef i m) (le_antisymm (le _ mj) (le_of_not_gt nl))
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ H.touch j sj⟩
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
  linarith

theorem full (h : Supply C w d a) (l r : ℝ) (nn : 0 ≤ l) (le : l ≤ r)
    (big : r ≤ ∑ i ∈ H.S, w i) :
    r-l-1 ≤ ∑ i ∈ H.charged (H.band w l r), w i := by
  have eq : H.charged (H.band w l r) = H.before w r \ H.before w l := by
    ext i
    by_cases hi : i ∈ H.S
    · simp [charged,band,before,hi,H.onRef i hi,and_comm]
    simp [charged,before,hi]
  have sub : H.before w l ⊆ H.before w r :=
    fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le le⟩
  rw [eq,sum_sdiff_eq_sub sub]
  linarith [H.lower h r big,H.upper h l nn]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
