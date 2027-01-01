import GeneralDeltaIP.AstraPacking.MatrixSlots
import GeneralDeltaIP.MatrixTables.Size

/-! # A matrix atom outside the prescribed subgroup -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
open Finset Matrix Packing Assembly Gain
open scoped Classical

variable {I G : Type} [AddCommGroup G] {a r m q : ℕ}
    {P : Book I a G} {A : Matrix (Fin r) (Fin a) ℤ}


variable [Fintype I]

/-- Choose an atom whose label remains outside H. At a low position
it reads exactly the original coordinate. -/
theorem select (H : AddSubgroup G) (shape : P.Shape (.matrix r A))
    {z : Fin a → ℤ} {τ : I → G} (ker : Kernel (.matrix r A) z)
    (ok : ∀ i, (P.entry i).allow (P.read z i) (τ i)) (nz : ∑ i, τ i ∉ H) :
    ∃ (x : Fin a → ℤ) (b : I → G), A *ᵥ x = 0 ∧
      (∀ i, (P.entry i).allow (P.read x i) (b i)) ∧
      (∑ i, b i) ∉ H ∧ low P x ⊆ low P z ∧ (low P x).card ≤ 6 := by
  have short : ∀ i, (P.slot i).short := shape.2.2
  choose e full part using fun i ↦ charge short (ok i)
  obtain ⟨m,f,atoms,total,_,box⟩ := atomization A shape.1 z ((MatrixPorts.matrix_kernel z).mp ker)
  have eq : ∑ j, f j = z := by
    funext l
    rw [Finset.sum_apply,total]
  have sum : ∑ j, ∑ i, e i (f j) = ∑ i, τ i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← map_sum,eq,full]
  have mark : ∃ j, (∑ i, e i (f j)) ∉ H := by
    by_contra! no
    exact nz (sum ▸ H.sum_mem (fun j _ ↦ no j))
  obtain ⟨j,ne⟩ := mark
  refine ⟨f j,fun i ↦ e i (f j),(atoms j).ker,?_,ne,?_,
    (low_card short _).trans (MatrixTables.size shape.1 shape.2.1 (atoms j))⟩
  · intro i
    dsimp only
    rcases part i (f j) (box j) with ⟨zero,tag⟩ | ⟨read,tag⟩
    · rw [zero, tag]
      exact (P.entry i).zero
    rw [read,tag]
    exact ok i
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun h ↦ (mem_filter.mp hi).2 ?_⟩
  rcases part i (f j) (box j) with ⟨zero,_⟩ | ⟨read,_⟩
  · rw [zero]
    exact (P.entry i).free
  rwa [read]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
