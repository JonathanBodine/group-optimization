import GeneralDeltaIP.GridWindow.Basic

/-! # One strand before an interval and a gap for each selected strand -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid.Selection

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {P : Set (Set E)} {R : Set E} {u : ℕ → ℕ}
    {t l : ℕ} {z : E → RowType t} {Z : Set (RowType t)}

theorem run_palette (f : E → ℕ) (mono : StrictMono u) (hl : 1 ≤ l)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    z '' run R u l f = Z := by
  apply Set.Subset.antisymm
  · rintro a ⟨r,⟨rr,lo,hi⟩,rfl⟩
    have first : u 0 ≤ f r := (mono.monotone (by decide : 0 ≤ 1)).trans lo
    have someCut : ∃ i, f r < u i := ⟨_,hi⟩
    let j := Nat.find someCut
    have up : f r < u j := Nat.find_spec someCut
    have last : j ≤ 2*l+1 := Nat.find_min' someCut hi
    have pos : j ≠ 0 := fun eq ↦ first.not_gt (eq ▸ up)
    have low : u (j-1) ≤ f r := le_of_not_gt (Nat.find_min someCut (show j-1 < j by omega))
    rw [← colors (j-1) (by omega)]
    exact ⟨r,⟨rr,low,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩,rfl⟩
  intro a mem
  rw [← colors 1 (by omega)] at mem
  obtain ⟨r,⟨rr,lo,hi⟩,eq⟩ := mem
  exact ⟨r,⟨rr,lo,hi.trans_le (mono.monotone (by omega))⟩,eq⟩

theorem build_window (f : E → ℕ) (hl : 1 ≤ l) (parts : Pieces P)
    (slots : Slots P f u (2*l+1))
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    ∃ Q W σ, Q.ncard = l ∧ Window P Q R W f z Z σ := by
  have mono := slots.1
  choose C part take using fun i : Fin l ↦ slots.2 (2*i.val+2) (by omega)
  have ok : AtSlots C f u := take
  have inj := ok.inj mono (fun i ↦ parts.nonempty _ (part i))
  let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  let σ := fun D ↦ (invFun C D).val
  have val (i : Fin l) : σ (C i) = i.val := congrArg Fin.val (leftInverse_invFun inj i)
  refine ⟨Set.range C,run R u l f,σ,by rw [Set.ncard_range_of_injective inj]; simp,
    Set.range_subset_iff.mpr part,Set.inter_subset_left,run_palette f mono hl colors,?_,?_,?_,?_,?_⟩
  · obtain ⟨D,d,prior⟩ := slots.2 0 (by omega)
    exact ⟨D,d,fun _ hr _ he ↦ (prior he).2.trans_le hr.2.1⟩
  · intro r rr out
    by_cases h : f r < u 1
    · exact Or.inl fun _ he ↦ h.trans_le (ok.bound mono he).1
    have late : u (2*l+1) ≤ f r := le_of_not_gt fun small ↦
      out ⟨rr,le_of_not_gt h,small⟩
    exact Or.inr fun _ he ↦ (ok.bound mono he).2.trans_le late
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [val,val] at eq
    exact congrArg C (Fin.ext eq)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ lt _ he _ hj
    rw [val,val] at lt
    exact ok.ordered mono (show i < j from lt) he hj
  rintro _ ⟨i,rfl⟩ a ha
  obtain ⟨r,rw',eq,good⟩ := ok.gap mono colors i ha
  refine ⟨r,rw',eq,?_⟩
  rintro _ ⟨j,rfl⟩ x hx
  rw [val,val]
  exact good j x hx

end GroupOptimization.GeneralDeltaIP.Grid.Selection
