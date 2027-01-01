import GeneralDeltaChallenges.AstraHostCut
import GroupOptimization.GroupConstrainedIP.Lemmas.BinaryTreeConstruction
import GeneralDeltaIP.BitPrograms.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

open BinaryMatroids findingSeparation_aux_search IP.Greedy IP.Near

variable {d n k : ℕ} {A : Mat ℚ d n} {X : Finset (Fin n)}

def matroid (A : Mat ℚ d n) :=
  (BinaryMatroids.exists_column_matroid A Set.univ).exists.choose

theorem ground (A : Mat ℚ d n) : (matroid A).E = Set.univ :=
  (BinaryMatroids.exists_column_matroid A Set.univ).exists.choose_spec.1

theorem represents (A : Mat ℚ d n) : Represents A (matroid A) :=
  (BinaryMatroids.exists_column_matroid A Set.univ).exists.choose_spec.2

theorem rk_univ (A : Mat ℚ d n) : rk A Finset.univ = A.rank := by
  rw [rk,spanAt,Finset.coe_univ,Set.image_univ,Matrix.rank_eq_finrank_span_cols]

theorem rk_cols (A : Mat ℚ d n) (X : Finset (Fin n)) :
    rk A X = (A.submatrix id (X.orderEmbOfFin rfl)).rank := by
  rw [rank_eq_finrank_span_cols]
  have he : Set.range (A.submatrix id (X.orderEmbOfFin rfl)).col =
      A.col '' (X : Set (Fin n)) := by
    change Set.range (A.col ∘ X.orderEmbOfFin rfl) = _
    rw [Set.range_comp,Finset.range_orderEmbOfFin]
  rw [he]
  rfl

theorem rk_rep {M : Matroid (Fin n)} (g : M.E = Set.univ) (r : Represents A M)
    (X : Finset (Fin n)) : rk A X = BinaryMatroids.rank M X :=
  (rank_columns r (by rw [g]; exact Set.subset_univ _)).symm

theorem order_rep {M : Matroid (Fin n)} (g : M.E = Set.univ) (r : Represents A M)
    (X : Finset (Fin n)) : order A X = connectivity M X := by
  rw [order,← rk_univ,rk_rep g r,rk_rep g r,rk_rep g r,connectivity]
  rw [g,show Set.univ \ (X : Set (Fin n)) = (X : Set (Fin n))ᶜ by ext; simp,Finset.coe_compl,Finset.coe_univ]

theorem witness (hk : k ≤ 2) (h : k < rk A X) :
    ∃ L : Finset (Fin n), L.card ≤ 3 ∧ L ⊆ X ∧ k < rk A L := by
  rw [rk_rep (ground A) (represents A)] at h
  obtain ⟨I,hI⟩ := (matroid A).exists_isBasis (X : Set (Fin n)) (by rw [ground]; simp)
  have hle : k+1 ≤ I.ncard := h.trans_eq (congrArg ENat.toNat hI.eRk_eq_encard)
  obtain ⟨J,hj,_,he⟩ := Set.exists_subset_ncard_eq hle
  have hr := indep_iff_rank.mp (hI.indep.subset hj)
  refine ⟨J.toFinset,by rw [← Set.ncard_eq_toFinset_card']; omega,?_,?_⟩
  · exact fun i hi ↦ hI.subset (hj (Set.mem_toFinset.mp hi))
  rw [rk_rep (ground A) (represents A),Set.coe_toFinset]
  omega

theorem rk_mono (A : Mat ℚ d n) {Y : Finset (Fin n)} (s : X ⊆ Y) : rk A X ≤ rk A Y :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono s))

/-- Schrijver minimization replaces matroid intersection. We use
nonzero-rank anchors even for order zero, so loops are harmless. -/
theorem find_trial (hk : k ≤ 2) (min : Earlier A k) (h : Sep A k X) :
    ∃ Y ∈ list (matroid A) id, Sep A k Y := by
  obtain ⟨L,hl,ls,lrank⟩ := witness hk h.1
  obtain ⟨R,hr,rs,rrank⟩ := witness hk h.2.1
  obtain ⟨l,ht,rfl⟩ := findingSeparation_aux_exact_word L hl
  obtain ⟨r,hu,rfl⟩ := findingSeparation_aux_exact_word R hr
  let L := findingSeparation_aux_marked l
  let R := findingSeparation_aux_marked r
  let F := Schrijver.solve n (score (matroid A) id L R)
  let U := shore id L R F
  have hi := Schrijver.correct n (score (matroid A) id L R)
    (findingSeparation_aux_submodular (ground A)) X
  have eq : shore id L R X = X := by
    ext i
    simp only [findingSeparation_aux_mem_shore,id_eq]
    exact ⟨fun z ↦ z.elim (@ls i) And.left,fun e ↦
      .inr ⟨e,fun f ↦ Finset.mem_compl.mp (rs f) e⟩⟩
  have le : order A U ≤ k := by
    change (connectivity (matroid A) U : ℚ) ≤ (connectivity (matroid A) (shore id L R X) : ℚ) at hi
    rw [eq,← order_rep (ground A) (represents A),← order_rep (ground A) (represents A),h.2.2] at hi
    exact_mod_cast hi
  have lr : k < rk A U := lt_of_lt_of_le lrank (rk_mono A
    (fun i hi ↦ (findingSeparation_aux_mem_shore ..).mpr (.inl hi)))
  have rr : k < rk A Uᶜ := by
    apply lt_of_lt_of_le rrank
    apply rk_mono
    intro i hi
    rw [Finset.mem_compl]
    intro h
    exact ((findingSeparation_aux_mem_shore ..).mp h).elim
      (fun z ↦ Finset.mem_compl.mp (rs hi) (ls z)) (fun z ↦ z.2 hi)
  refine ⟨U,List.mem_map.mpr ⟨(l,r),List.mem_product.mpr ⟨ht,hu⟩,rfl⟩,lr,rr,le.antisymm ?_⟩
  exact le_of_not_gt fun lt ↦ min _ lt U ⟨le.trans_lt lr,le.trans_lt rr,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Host
