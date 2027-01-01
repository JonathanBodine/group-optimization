import GeneralDeltaIP.AstraPacking.MatrixSlots
import GeneralDeltaIP.MatrixTables.Size

/-! # Combining matrix atoms in disjoint low slots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
open Finset Matrix Packing Assembly Gain
open scoped Classical

variable {I G : Type} [AddCommGroup G] {a r m q : ℕ}
    {P : Book I a G} {A : Matrix (Fin r) (Fin a) ℤ}


theorem request {T : Page G} (hm : m ≤ q) {f : Fin m → Transfer} {b : Fin m → G}
    (ok : ∀ j, T.allow (f j) (b j))
    (one : ∀ i j, i ≠ j → f i ∉ T.high → f j ∈ T.high) :
    T.Request q (∑ j, f j) (∑ j, b j) := by
  by_cases all : ∀ i, f i ∈ T.high
  · exact ⟨0,0,T.zero,Fin m,inferInstance,univ,f,b,by simpa using hm,
      fun j _ ↦ ok j,fun j _ ↦ all j,(zero_add _).symm,(zero_add _).symm⟩
  obtain ⟨i,low⟩ := not_forall.mp all
  refine ⟨f i,b i,ok i,Fin m,inferInstance,univ.erase i,f,b,?_,fun j _ ↦ ok j,
    fun j hj ↦ one i j (ne_of_mem_erase hj).symm low,
    (add_sum_erase _ _ (mem_univ i)).symm,(add_sum_erase _ _ (mem_univ i)).symm⟩
  exact (card_le_univ _).trans ((Fintype.card_fin m).le.trans hm)

variable [Fintype I]

theorem test {S : Set G} (shape : P.Shape (.matrix r A))
    (rule : P.Rule (.matrix r A) q S)
    (hm : m ≤ q) (x : Fin m → Fin a → ℤ) (b : Fin m → I → G)
    (ker : ∀ j, A *ᵥ x j = 0) (ok : ∀ j i, (P.entry i).allow (P.read (x j) i) (b j i))
    (disj : Pairwise (fun j k ↦ Disjoint (low P (x j)) (low P (x k)))) :
    ∑ j, ∑ i, b j i ∈ S := by
  have total : Kernel (.matrix r A) (∑ j, x j) := by
    rw [MatrixPorts.matrix_kernel,mulVec_sum]
    exact sum_eq_zero fun j _ ↦ ker j
  rw [sum_comm]
  refine rule _ (fun i ↦ ∑ j, b j i) total fun i ↦ ?_
  rw [read_sum shape.2.2]
  refine request hm (fun j ↦ ok j i) ?_
  intro j k ne hj
  by_contra hk
  exact disjoint_left.mp (disj ne) (mem_filter.mpr ⟨mem_univ i,hj⟩)
    (mem_filter.mpr ⟨mem_univ i,hk⟩)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
