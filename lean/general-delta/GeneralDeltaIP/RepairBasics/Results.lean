import GeneralDeltaChallenges.RepairThree
import GeneralDeltaIP.WingCost.Basic

/-! # Coordinate lists on binary sections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem mem_cut : x ∈ center U A ↔ x ∈ U ∧ zeroOn A x := Wing.mem_center_iff

theorem cut_le (U : Space I) (A : Set I) : center U A ≤ U := inf_le_left

theorem cut_empty (U : Space I) : center U ∅ = U := by
  ext z
  simp [mem_cut,zeroOn]

theorem cut_all (U : Space I) : center U Set.univ = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  exact (show z = 0 from funext fun i ↦ (mem_cut.mp hz).2 i trivial)

theorem cut_union (U : Space I) (A B : Set I) :
    center U (A ∪ B) = center (center U A) B := by
  ext z
  simp only [mem_cut,zeroOn,Set.mem_union]
  grind

theorem cut_sub (u : U ≤ V) (s : A ⊆ B) : center U B ≤ center V A := by
  intro z hz
  obtain ⟨hu,pin⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨u hu,fun i hi ↦ pin i (s hi)⟩

theorem section_le (s : Section U V) : V ≤ U := by
  obtain ⟨A,rfl⟩ := s
  exact cut_le _ _

theorem section_cut (s : Section U V) (A : Set I) : Section U (center V A) := by
  obtain ⟨B,rfl⟩ := s
  exact ⟨B ∪ A,(cut_union ..).symm⟩

theorem sees.restrict (h : sees U A) (le : V ≤ U) : sees V A :=
  fun x hx ↦ h x (le hx)

theorem sees.more (h : sees U A) (sub : A ⊆ B) : sees U B :=
  fun x hx z ↦ h x hx (fun i hi ↦ z i (sub hi))

theorem sees.agree (h : sees U A) (hx : x ∈ U) (hy : y ∈ U)
    (eq : ∀ i ∈ A, x i = y i) : x = y :=
  sub_eq_zero.mp (h _ (U.sub_mem hx hy) (fun i hi ↦ sub_eq_zero.mpr (eq i hi)))

theorem Three.restrict (h : Three U O) (le : V ≤ U) : Three V O := by
  obtain ⟨B,dis,info⟩ := h
  exact ⟨B,dis,fun i ↦ ⟨(info i).1,(info i).2.restrict le⟩⟩

theorem Three.more (h : Three U O) (sub : O ⊆ P) : Three U P := by
  obtain ⟨B,dis,info⟩ := h
  exact ⟨B,dis,fun i ↦ ⟨(info i).1.trans sub,(info i).2⟩⟩

theorem Large.lower (h : Large U O m) (le : n ≤ m) : Large U O n :=
  fun x hx nx ↦ le.trans_lt (h x hx nx)

theorem Large.restrict (h : Large U O m) (le : V ≤ U) : Large V O m :=
  fun x hx ↦ h x (le hx)

theorem sees_of_bot (A : Set I) : sees ⊥ A := fun _ h _ ↦ h

theorem three_bot (O : Set I) : Three ⊥ O :=
  ⟨fun _ ↦ ∅,fun _ _ _ ↦ Set.disjoint_empty _,fun _ ↦ ⟨Set.empty_subset _,sees_of_bot _⟩⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
