import GeneralDeltaChallenges.AstraDiskUnique
import GeneralDeltaIP.UniqueWidth.Results

/-! # Terminal charts, path extraction and the obstruction to infinite lines -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Function Module Relations Block PairRepair Strip Border Timed
open scoped Classical

theorem uniquePartitions : UniquePartitions := by
  intro h w _ bound I _ U A D small unique
  obtain ⟨B,v,frame⟩ := findFrame U A D unique
  have side : Fintype.card A ≤ h := by rwa [Set.fintypeCard_eq_ncard]
  have other : Fintype.card B ≤ h := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard frame.terminals).trans small
  exact (chartWidth U A D B v frame).trans (Nat.add_le_add
    (bound _ side other (presentValid U A D B v unique frame)) (Nat.mul_le_mul_left _ small))

private theorem basis_any {I : Type} [Fintype I] (U : Space I) (A D B : Set I)
    (unique : uniqueOn U A Aᶜ D) (sub : B ⊆ A)
    (ch : chart (response U D A) (Subtype.val ⁻¹' B)) :
    chart U (D ∪ B) := by
  constructor
  · intro x hx zero
    have cut : x ∈ center U D := mem_cut.mpr ⟨hx,fun i hi ↦ zero _ (.inl hi)⟩
    have term : restrictCoords (ZMod 2) A x = 0 :=
      ch.1 _ (mem_project.mpr ⟨x,cut,rfl⟩) (fun i hi ↦ zero _ (.inr hi))
    apply seesTerminals U A D unique x hx
    rintro i (hi|hi)
    · exact zero _ (.inl hi)
    exact congrFun term ⟨i,hi⟩
  intro x
  obtain ⟨y,hy,e⟩ := freeRows U A D unique x
  obtain ⟨v,hv,read⟩ := ch.2 (restrictCoords (ZMod 2) A (x-y))
  obtain ⟨z,hz,rfl⟩ := mem_project.mp hv
  obtain ⟨hz,off⟩ := mem_cut.mp hz
  refine ⟨y + z,U.add_mem hy hz,?_⟩
  rintro i (hi|hi)
  · rw [Pi.add_apply, off i hi, add_zero, e i hi]
  have eq : z i = x i - y i := read ⟨i,sub hi⟩ hi
  rw [Pi.add_apply,eq,add_sub_cancel]

private theorem reduced_valid {I : Type} [Fintype I] (U : Space I) (A D B : Set I)
    (v : I → Bits I) (unique : uniqueOn U A Aᶜ D) (frame : Frame U A D B v) :
    valid (reduced A D B v) := by
  rintro X Y _ _ p q ip iq ⟨pos,eq,det,sil⟩
  apply presentValid U A D B v unique frame p q ip iq
  refine ⟨pos,eq,det,?_⟩
  intro t
  obtain ⟨x,hx,zero⟩ := sil t
  refine ⟨x,hx,?_⟩
  funext a
  by_cases ha : a.val ∈ B
  · apply Finset.sum_eq_zero
    intro i _
    have ne : a.val ≠ (p i).val := fun e ↦ Set.disjoint_left.mp frame.away
      (e.symm ▸ (p i).property) a.property
    have entry := (frame.basis.2 _ (Or.inl (p i).property)).2 a.val (Or.inr ha)
    rw [ite_eq_right ne] at entry
    exact mul_eq_zero_of_right _ entry
  exact congrFun zero ⟨a.val,a.property,ha⟩

theorem uniqueCharts : UniqueCharts := by
  intro I _ U A D unique
  refine ⟨freeRows U A D unique, ?_⟩
  intro B sub ch
  have basis := basis_any U A D B unique sub ch
  choose! v mem unit using (onUnits U (D ∪ B)).mp basis.2
  refine ⟨basis,v,⟨Set.disjoint_left.mpr (fun _ h ↦ unique.1 h),sub,basis,
    fun i hi ↦ ⟨mem i hi, unit i hi⟩⟩,?_⟩
  intro u frame
  exact ⟨reduced_valid U A D B u unique frame, chartWidth U A D B u frame⟩

theorem admissiblePaths : AdmissiblePaths := by
  intro h _ wide d hd
  have many (t : ℕ) : ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
      Jump.path B ∧ valid (tile B t) := by
    obtain ⟨w,find⟩ := Jump.extraction h d t hd
    by_contra fail
    apply wide w
    intro R C S T _ _ _ _ A hs ht good
    apply le_of_not_gt
    intro large
    obtain ⟨p,q,B,ip,iq,eq,bpath⟩ := find A hs ht good large
    exact fail (Timed.pad B hs ht bpath (Track.uniformValid A B p q good ip iq eq))
  obtain ⟨B,hpath,freq⟩ := Timed.chooseBand h d many
  exact ⟨fromBand B,readPath B hpath,readBand B freq⟩

theorem localTests : LocalTests :=
  Alignment.localTests Alignment.contactBound Alignment.singleTest

theorem noLine : NoLine := by
  intro R C S T _ _ A adm u v line
  obtain ⟨r,bound⟩ := Timed.pathBound (max (Fintype.card S) (Fintype.card T))
  let f : Fin (r+2) → R := fun i ↦ u i.val
  let g : Fin (r+1) → C := fun j ↦ v j.val
  apply Nat.not_succ_le_self r
  refine bound (sub A f g) (le_max_left ..) (le_max_right ..) ?_ (Timed.restrict A f g adm)
  intro i j
  change A.jump (u i.val) (v j.val) = _
  have cond := line i.val j.val
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  split
  · apply cond.mpr
    omega
  have ne : A.jump (u i.val) (v j.val) ≠ 1 := fun hit ↦ by have := cond.mp hit; omega
  exact (by decide : ∀ b : ZMod 2, b ≠ 1 → b = 0) _ ne

theorem pairReadings : PairReadings := by
  intro h
  obtain ⟨k,bound⟩ := Timed.pathBound h
  refine ⟨k, ?_⟩
  intro n S T _ _ P hs ht walk adm
  have small := bound P hs ht walk adm
  let M : Mates.Matching n :=
    ⟨fun i ↦ (i.1,!i.2), by intro i; simp, by rintro ⟨i,b⟩; cases b <;> simp⟩
  refine ⟨M,?_,?_⟩
  · have eq : Mates.breaks M = ∅ := by
      ext e
      simp [Mates.breaks,Mates.adjacent,M]
    simp [eq]
  apply le_trans (Submodule.finrank_le _)
  rw [finrank_pi,Fintype.card_fin]
  exact small

end GroupOptimization.GeneralDeltaIP.Astra.Disk
