import GeneralDeltaChallenges.AstraPins
import GeneralDeltaIP.Paper6.SignedComponent

/-! # Lemma 18.3. Signed components and their maximum unbalanced packings exist. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pins

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S6
open Terminals (Frame)
open Paper.S6.Signed Gain.Reading Stable.Clause

variable {t m n c r p D q : ℕ} {A : Mat ℤ m t} {F : Frame n}
    {T : Mat ℤ r n} {C : Fin c → Finset (Fin t)}

def cell (A : Mat ℤ m t) (i : Fin t) :=
  univ.filter fun j ↦ ∀ V, Signed.Closed A V → (i ∈ V ↔ j ∈ V)

theorem own (i : Fin t) : i ∈ cell A i :=
  mem_filter.mpr ⟨mem_univ _,fun _ _ ↦ Iff.rfl⟩

theorem at_cell {i j : Fin t} (h : j ∈ cell A i) : cell A i = cell A j := by
  have cut := (mem_filter.mp h).2
  ext l
  simp only [cell,mem_filter,mem_univ,true_and]
  exact ⟨fun m V v ↦ (cut _ v).symm.trans (m V v),fun m V v ↦ (cut _ v).trans (m V v)⟩

theorem components (A : Mat ℤ m t) :
    ∃ c, ∃ C : Fin c → Finset (Fin t), Signed.Components A C := by
  let S := univ.image (cell A)
  let f := (Fintype.equivFin ↥S).symm
  let B := fun i ↦ (f i).val
  have eq (i) : ∃ j, B i = cell A j := by
    obtain ⟨j,_,h⟩ := mem_image.mp (f i).property
    exact ⟨_,h.symm⟩
  refine ⟨_,B,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := f.surjective ⟨cell A j,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
    have same : B i = cell A j := congrArg Subtype.val hi
    refine ⟨i,by change j ∈ B i; rw [same]; exact own _,fun l hl ↦ f.injective (Subtype.ext ?_)⟩
    change B l = B i
    obtain ⟨v,hv⟩ := eq l
    change j ∈ B l at hl
    rw [hv] at hl
    rw [hv,same,at_cell hl]
  · intro i
    obtain ⟨v,hv⟩ := eq i
    exact ⟨v,by rw [hv]; exact own _⟩
  · intro i u v e
    obtain ⟨w,hw⟩ := eq i
    simp only [hw,cell,mem_filter,mem_univ,true_and]
    exact ⟨fun h S hs ↦ (h _ hs).trans (hs _ _ e),
      fun h S hs ↦ (h _ hs).trans (hs _ _ e).symm⟩
  intro i V h j hj k hk
  obtain ⟨v,hv⟩ := eq i
  rw [hv] at hj hk
  exact ((mem_filter.mp hj).2 _ h).symm.trans ((mem_filter.mp hk).2 _ h)

theorem maxPack (A : Mat ℤ m t) (V : Finset (Fin t)) :
    ∃ p, Signed.Maximum A V p := by
  let D := fun p ↦ ∃ U : Fin p → Finset (Fin t), Signed.PackIn A V U
  have start : D 0 := ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  let d := Nat.findGreatest D t
  refine ⟨d,Nat.findGreatest_spec (Nat.zero_le _) start,?_⟩
  intro k U ok
  have ne (i) : (U i).Nonempty := by
    by_contra! h
    apply (ok.2 i).2
    rw [h]
    exact ⟨fun _ ↦ true,by simp⟩
  choose v hv using ne
  have inj : Injective v := by
    intro i j e
    exact by_contra fun h ↦ disjoint_left.mp (ok.1 h) (hv i) (e.symm ▸ hv j)
  have le : k ≤ t := by simpa using Fintype.card_le_of_injective v inj
  exact Nat.le_findGreatest le (show D k from ⟨U,ok⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Pins
