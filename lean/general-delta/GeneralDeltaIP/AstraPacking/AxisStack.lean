import GeneralDeltaIP.AstraPacking.TripleLinks

/-! # Reorienting the stacked value equations -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}

open Binary.Glue

variable {T : Links o s → Triple (Slot o s)} {α : Slot o s → ℤ}

def turned (o : Output) (s : Finset (Index o)) (α : Slot o s → ℤ) :=
  Matrix.of fun (i : Rows o s) e ↦ stack o s i e * α e

theorem Aligned.tu (a : Aligned T α) (h : Valid o n) :
    (turned o s α).IsTotallyUnimodular := by
  rw [tu_iff_rows]
  intro x
  obtain ⟨u,g,k⟩ := (tu_iff_rows _).mp (h.allKernels s).1 x
  refine ⟨u,g,fun e ↦ ?_⟩
  have eq : activity (turned o s α) u e = activity (stack o s) u e * α e := by
    simp only [activity,turned,of_apply,Finset.sum_mul]
    exact sum_congr rfl fun i _ ↦ mul_right_comm ..
  rw [eq]
  exact ternary_scale (k e) (a.1 e)

theorem local_row (o : Output) (s : Finset (Index o)) (α x : Slot o s → ℤ)
    (i : ↥s) (r : Fin (data o i.val).rows) :
    turned o s α ⟨i,r⟩ ⬝ᵥ x =
    ((data o i.val).matrix *ᵥ
      (fun k ↦ signed ((bag o i.val).neg k) (α (column o s i k) * x (column o s i k)))) r := by
  let y := fun e ↦ if h : e ∈ labels o s then α ⟨e,h⟩ * x ⟨e,h⟩ else 0
  have eq : reading o i.val y =
      (fun k ↦ signed ((bag o i.val).neg k) (α (column o s i k) * x (column o s i k))) := by
    ext k
    have hm : (bag o i.val).label k ∈ labels o s := (column o s i k).property
    simp [reading,y,hm,column]
  have dot := entry_dot i.val r (labels o s) y (fun e m ↦ by simp [y,m])
  rw [eq,← Finset.sum_coe_sort] at dot
  simpa [turned,stack,dotProduct,y,mul_assoc] using dot

theorem Aligned.ann (a : Aligned T α) (ord : Ordered T) (h : Valid o n) (j : Links o s) :
    turned o s α *ᵥ Triple.chi T j = 0 := by
  funext ⟨i,r⟩
  change turned o s α ⟨i,r⟩ ⬝ᵥ _ = 0
  rw [local_row]
  obtain ⟨v,_,e⟩ := a.2.2 j i
  have eq :
      (fun k ↦ signed ((bag o i.val).neg k)
        (α (column o s i k) * Triple.chi T j (column o s i k))) =
      v • (keys o i.val j.val).indicator (fun _ ↦ (1 : ℤ)) := by
    ext k
    have iff : (T j).has (column o s i k) ↔ k ∈ keys o i.val j.val := ord.at_slot _ _
    by_cases z : (T j).has (column o s i k)
    · simp [Triple.chi,z,iff.mp z,e k z]
    simp [Triple.chi,z,mt iff.mpr z,signed]
  rw [eq,mulVec_smul]
  by_cases z : (keys o i.val j.val).Nonempty
  · obtain ⟨k,hk⟩ := z
    have inc := ord.inc h j i k ((ord.at_slot j _).mpr hk)
    rw [h.positive _ (info j).1 inc (info j).2.1,smul_zero]
    rfl
  simp [Set.not_nonempty_iff_eq_empty.mp z,← Pi.zero_def]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins