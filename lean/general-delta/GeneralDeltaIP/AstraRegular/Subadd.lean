import GeneralDeltaChallenges.AstraRegularLink
import GeneralDeltaIP.AstraRegular.Superadd
import GeneralDeltaIP.DisjointCap.Minors

/-! # Subadditivity via ranks on disjoint rectangles -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Function Binary Relations Triangular Module
open scoped Classical

variable {E I : Type} [Fintype I] [Fintype E] {r s : ℕ} {A : Matrix (Fin r) E ℤ}
  {B : Matrix (Fin s) I ℤ} {U : Space E} {V : Space I} {k : ℕ}

namespace Cross

theorem rank_le (X : Fin k → Bits E) (T : Fin k → Bits (Fin r))
    (hx : ∀ i, X i ∈ dual (Binary.rowSpace A)) (apart : ∀ i j, Apart (X i) (cocycle A (T j))) :
    (table A X T).rank ≤ fullLength A := by
  let M := table A X T
  obtain ⟨D,sub,span,li⟩ := exists_linearIndependent (ZMod 2) (Set.range M.row)
  have card : M.rank = Fintype.card D := by
    rw [Matrix.rank_eq_finrank_span_row,← span,← finrank_span_eq_card li,Subtype.range_coe]
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin M.rank) = Fintype.card D by
    rw [Fintype.card_fin,card])
  choose f hf using fun i ↦ sub (e i).property
  let N := M.submatrix f id
  have ind : LinearIndependent (ZMod 2) N.row := by
    rw [show N.row = Subtype.val ∘ e from funext hf]
    exact li.comp _ e.injective
  choose w hw using fun j ↦ ind.mulVec_surjective (Pi.single j 1)
  let T' := fun j ↦ w j ᵥ* Matrix.of T
  have entry (i j) : pairing A (X (f i)) (T' j) = (Pi.single j 1 : Bits (Fin M.rank)) i := by
    rw [pairing,← dotProduct_mulVec,dotProduct_comm]
    exact congrFun (hw j) i
  have dis (i j) : Apart (X (f i)) (cocycle A (T' j)) := by
    intro b hb
    rw [cocycle,vecMul_vecMul]
    have col : ((Matrix.of T) * A.map (Int.castRingHom (ZMod 2))).col b = 0 := funext fun a ↦ apart _ a _ hb
    exact (congrArg (dotProduct (w j)) col).trans (dotProduct_zero _)
  have list : FullList A (X ∘ f) T' := by
    refine ⟨⟨fun i ↦ hx _,fun i j _ ↦ dis i j,?_,?_⟩,dis⟩
    · intro i
      simp [entry]
    intro i j lt
    simp [entry,lt.ne]
  exact list.le_fullLength

theorem rank_sum (M N : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (M+N).rank ≤ M.rank + N.rank := by
  rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,rfl⟩,
    _,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

open Cap.DisjointCap

def l (t : Bits (Fin (r+s))) := t ∘ finSumFinEquiv ∘ Sum.inl (β := Fin s) (α := Fin r)
def q (t : Bits (Fin (r+s))) := t ∘ finSumFinEquiv ∘ Sum.inr (β := Fin s) (α := Fin r)

omit [Fintype E] [Fintype I] in
theorem split_word (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) I ℤ) (t) :
    cocycle (block A B) t = Sum.elim (cocycle A (l t)) (cocycle B (q t)) := by
  funext e
  rw [cocycle,vecMul,dotProduct,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  cases e <;> simp [l,q,cocycle,vecMul,dotProduct,block]

theorem split_value (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) I ℤ) (x t) :
    pairing (block A B) x t = pairing A (x ∘ Sum.inl) (l t) + pairing B (x ∘ Sum.inr) (q t) := by
  rw [pairing,dotProduct,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp [l,q,pairing,dotProduct,block,halfCycle,mulVec,Fintype.sum_sum_type,digits]

theorem block_lift (a : Lifts A U) (b : Lifts B V) :
    Lifts (block A B) (directSum U V) := by
  have eq : Binary.rowSpace (block A B) = directSum U V := by
    ext x
    rw [mem_rowSpace_iff,mem_directSum,← a.2,← b.2,mem_rowSpace_iff,mem_rowSpace_iff]
    constructor
    · rintro ⟨t,rfl⟩
      rw [split_word]
      exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    rintro ⟨⟨t,ht⟩,⟨u,hu⟩⟩
    refine ⟨Sum.elim t u ∘ finSumFinEquiv.symm,?_⟩
    rw [split_word]
    ext (i|j)
    · simpa [l,Function.comp_def] using congrFun ht i
    simpa [q,Function.comp_def] using congrFun hu j
  refine ⟨?_,eq⟩
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_fin]
  change _ = finrank (ZMod 2) (Binary.rowSpace (block A B))
  rw [eq,Binary.finrank_directSum,← a.2,← b.2,Binary.rowSpace,Binary.rowSpace,
    finrank_span_eq_card a.1,finrank_span_eq_card b.1,Fintype.card_fin,Fintype.card_fin]

theorem subadd (U : Space E) (V : Space I) :
    sigma (directSum U V) ≤ sigma U + sigma V := by
  obtain ⟨r,A,a,ea⟩ := exists_optimal_full U
  obtain ⟨s,B,b,eb⟩ := exists_optimal_full V
  have lifted := block_lift a b
  apply lifted.sigma_le.trans
  obtain ⟨X,T,list⟩ := exists_longest_full (block A B)
  have cyc (i) : X i ∈ dual (directSum U V) := lifted.2 ▸ list.cycle i
  let M := table A (fun i ↦ X i ∘ Sum.inl) (fun i ↦ l (T i))
  let N := table B (fun i ↦ X i ∘ Sum.inr) (fun i ↦ q (T i))
  have sum : M + N = table (block A B) X T := by
    ext i j
    exact (split_value _ _ _ _).symm
  have le : fullLength (block A B) = (M+N).rank := by
    rw [sum,Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (nonsingular list))),Fintype.card_fin]
  have cross (i j) := list.cross i j
  simp only [split_word] at cross
  apply le.trans_le
  refine (rank_sum M N).trans (Nat.add_le_add (le_trans ?_ ea.le) (le_trans ?_ eb.le))
  · refine rank_le _ _ ?_ (fun i j e ↦ cross i j (.inl e))
    intro i
    rw [a.2,mem_dual]
    intro y hy
    have h := mem_dual.mp (cyc i) (Sum.elim y 0) (mem_directSum.mpr ⟨hy,V.zero_mem⟩)
    simpa [dotProduct,Fintype.sum_sum_type] using h
  refine rank_le _ _ ?_ (fun i j e ↦ cross i j (.inr e))
  intro i
  rw [b.2,mem_dual]
  intro y hy
  have h := mem_dual.mp (cyc i) (Sum.elim 0 y) (mem_directSum.mpr ⟨U.zero_mem,hy⟩)
  simpa [dotProduct,Fintype.sum_sum_type] using h

end Cross
end GroupOptimization.GeneralDeltaIP.Astra.Regular
