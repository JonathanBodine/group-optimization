import GeneralDeltaChallenges.AstraPrepare
import GeneralDeltaIP.AstraSystems.Selection

/-! # Theorem 11.3. Partition the greedy basis into public and private rows. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

theorem matrix_left (i : Fin F.f) :
    matrix F (finSumFinEquiv (.inl i)) = overQ F.M i := by
  ext j; simp [matrix]

theorem matrix_right (i : Fin F.t) :
    matrix F (finSumFinEquiv (.inr i)) = overQ F.P i := by
  ext j; simp [matrix]

theorem as_row : matrix F = overQ (Systems.combine F.M F.P) := by
  ext i j
  simp only [Systems.combine,matrix,overQ,submatrix_apply,map_apply]
  cases (finSumFinEquiv.symm i) <;> rfl

theorem span_keep : Greedy.span (matrix F) (keep F) = F.space := by
  have gen : Greedy.span (matrix F) (keep F) =
      Submodule.span ℚ (Set.range (matrix F)) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_subset_range _ _))
    have li := (Greedy.extend_spec (matrix F) (first F)).2.1
    change finrank ℚ (Submodule.span ℚ (Set.range (matrix F).row)) ≤
      finrank ℚ (Submodule.span ℚ ((matrix F).row '' (keep F : Set _)))
    have f : LinearIndependent ℚ (fun i : (keep F : Set _) ↦ (matrix F).row i.val) := li
    rw [Set.image_eq_range,finrank_span_eq_card f]
    change _ ≤ Fintype.card ↥(keep F)
    rw [Fintype.card_coe,keep,(Greedy.extend_spec _ _).2.2]
    exact (rank_eq_finrank_span_row _).ge
  rw [gen,as_row]
  exact Systems.combine_space _ _

theorem spans_private (i : Fin F.f) :
    overQ F.M i ∈ Greedy.span (matrix F) (Greedy.basis (matrix F) (first F)) := by
  rw [(Greedy.basis_spec _ _).2.2,← matrix_left]
  exact Greedy.subset_span _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem kept_nonzero (i : Fin F.f) (hi : finSumFinEquiv (.inl i) ∈ keep F) :
    ∃ j, F.M i j ≠ 0 := by
  have li := (Greedy.extend_spec (matrix F) (first F)).2.1
  have ne : matrix F (finSumFinEquiv (.inl i)) ≠ 0 :=
    li.ne_zero hi
  rw [matrix_left] at ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact ⟨j,fun h ↦ hj (by simp [overQ,h])⟩

theorem member (b) (i) : pr F b i ∈ rows F b := (rows F b).orderEmbOfFin_mem rfl i

theorem unique_block (h : Coupled F) {b c : Fin n} {i}
    (a : i ∈ rows F b) (d : i ∈ rows F c) : b = c := by
  obtain ⟨j,hj,nz⟩ := (mem_filter.mp a).2.2
  obtain ⟨l,hl,ne⟩ := (mem_filter.mp d).2.2
  obtain ⟨s,hs⟩ := h.privateRows i
  exact ((h.partition j).unique hj (by_contra fun bad ↦ nz (hs j bad))).trans
    ((h.partition l).unique (by_contra fun bad ↦ ne (hs l bad)) hl)

theorem zeros (h : Coupled F) {b} (i) {j} (out : j ∉ F.S b) : F.M (pr F b i) j = 0 := by
  by_contra ne
  obtain ⟨c,hc,_⟩ := h.partition j
  have e : b = c := unique_block F h (member F b i)
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (member F b i)).2.1,j,hc,ne⟩)
  exact out (e ▸ hc)

def index : Fin (verts F).card ⊕ PortMinor.Rows (height F) → Fin (F.f + F.t) :=
  Sum.elim (fun j ↦ finSumFinEquiv (.inr (vr F j)))
    (fun i ↦ finSumFinEquiv (.inl (pr F i.1 i.2)))

theorem range_index (h : Coupled F) : Set.range (index F) = (keep F : Set _) := by
  ext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  constructor
  · rintro ⟨t,eq⟩
    rw [← eq]
    rcases t with t|⟨b,t⟩
    · exact (mem_filter.mp ((verts F).orderEmbOfFin_mem rfl t)).2
    exact (mem_filter.mp (member F b t)).2.1
  intro hi
  rcases j with j|j
  · obtain ⟨l,hl⟩ := kept_nonzero F j hi
    obtain ⟨b,hb,_⟩ := h.partition l
    obtain ⟨s,rfl⟩ := (show j ∈ Set.range (pr F b) by
      rw [pr,range_orderEmbOfFin]; exact mem_filter.mpr ⟨mem_univ _,hi,l,hb,hl⟩)
    exact ⟨.inr ⟨b,s⟩,rfl⟩
  obtain ⟨s,rfl⟩ := (show j ∈ Set.range (vr F) by
    rw [vr,range_orderEmbOfFin]; exact mem_filter.mpr ⟨mem_univ _,hi⟩)
  exact ⟨.inl s,rfl⟩

theorem injective_index (h : Coupled F) : Injective (index F) := by
  rintro (i|⟨b,i⟩) (j|⟨c,j⟩) e <;>
    simp only [index,Sum.elim_inl,Sum.elim_inr,Equiv.apply_eq_iff_eq,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq] at e
  · exact congrArg _ ((vr F).injective e)
  have eq := unique_block F h (member F b i) (e.symm ▸ member F c j)
  subst c
  rw [(pr F b).injective e]

end GroupOptimization.GeneralDeltaIP.Astra.Three
