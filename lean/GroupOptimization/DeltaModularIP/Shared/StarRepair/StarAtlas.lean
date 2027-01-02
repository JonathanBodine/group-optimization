import GroupOptimization.DeltaModularIP.Shared.SignLift.Unit
import GroupOptimization.DeltaModularIP.Shared.StarRepair.StarSpan

/-! # Lifting individual stars through their clean sections -/

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Binary Saturation Subdivision
open scoped Classical

private theorem star_diff {E V : Type} (a z : E → V) (v : V) (e : E) :
    diff (ZMod 2) a z (Pi.single v 1) e ≠ 0 ↔ e ∈ star a z v := by
  change (Pi.single v 1 : V → ZMod 2) (z e) - (Pi.single v 1 : V → ZMod 2) (a e) ≠ 0 ↔
    a e ≠ z e ∧ (a e = v ∨ z e = v)
  by_cases loop : a e = z e
  · simp [loop]
  by_cases left : a e = v
  · have right : z e ≠ v := fun h ↦ loop (left.trans h.symm)
    simp [left,right,Ne.symm right]
  by_cases right : z e = v <;> simp [left,right]

theorem stars :
    open Finset Matrix Module Function Cap in
    open Relations Replication in
    ∀ {E V : Type} [Fintype E] (a z : E → V) (L : Submodule ℚ (E → ℚ)) (S : Finset V),
      (∀ v ∉ S, clean L (tension (ZMod 2) a z) (star a z v)) →
      ∃ M, Marked a z S M ∧ generated M ≤ L := by
  intro E V _ a z L S pass
  have lift (v : V) : ∃ x ∈ L, ∀ e, if v ∉ S ∧ e ∈ star a z v then
      x e = 1 ∨ x e = -1 else x e = 0 := by
    by_cases hv : v ∈ S
    · exact ⟨0,L.zero_mem,fun e ↦ by simp [hv]⟩
    obtain ⟨cap,same⟩ := pass v hv
    let y := diff (ZMod 2) a z (Pi.single v 1)
    have mem : restrictCoords (ZMod 2) (star a z v) y ∈ modTwo (sectionSpace L (star a z v)) := by
      rw [same,mem_sectionSpace]
      refine ⟨y,⟨_,rfl⟩,?_,rfl⟩
      funext e
      exact not_not.mp (fun h ↦ e.property ((star_diff a z v e.val).mp h))
    obtain ⟨w,hw,unit⟩ := SignLift.unitLift _ cap.le _ mem
    obtain ⟨x,hx,off,onStar⟩ := mem_sectionSpace.mp hw
    refine ⟨x,hx,fun e ↦ ?_⟩
    by_cases he : e ∈ star a z v
    · have ne : restrictCoords (ZMod 2) (star a z v) y ⟨e,he⟩ ≠ 0 :=
        (star_diff a z v e).mpr he
      rw [ite_eq_left ⟨hv,he⟩]
      have hit := unit ⟨e,he⟩
      rw [ite_eq_right ne,← onStar] at hit
      exact hit
    rw [ite_eq_right (fun h ↦ he h.2)]
    exact congrFun off ⟨e,he⟩
  choose M mem values using lift
  refine ⟨M,values,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨v,rfl⟩
  exact mem v

end GroupOptimization.DeltaModularIP.Shared.StarRepair

/-! # Lifting signed stars on each trial domain -/

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Finset Binary Cap Saturation Subdivision Module
open scoped Classical

variable {E V : Type}

private theorem tension_on (a z : E → V) (Y : Set E) :
    project (tension (ZMod 2) a z) Y =
      tension (ZMod 2) (a ∘ (Subtype.val : Y → E)) (z ∘ Subtype.val) := by
  rw [project,tension,← LinearMap.range_comp]
  rfl

private theorem generated_on (M : V → E → ℚ) (Y : Set E) :
    project (generated M) Y = generated (fun v (e : Y) ↦ M v e.val) := by
  rw [project,generated,Submodule.map_span,← Set.range_comp]
  rfl

private theorem extend (a z : E → V) (Y : Set E) (S : Finset V) (m : V → Y → ℚ)
    (signs : Marked (a ∘ (Subtype.val : Y → E)) (z ∘ Subtype.val) S m) :
    ∃ M, Marked a z S M ∧ project (generated M) Y = generated m := by
  let M (v : V) (e : E) : ℚ := if h : e ∈ Y then m v ⟨e,h⟩
    else if v ∉ S ∧ e ∈ star a z v then 1 else 0
  have eq (v) (e : Y) : M v e.val = m v e := by simp [M,e.property]
  refine ⟨M,?_,?_⟩
  · intro v e
    by_cases h : e ∈ Y
    · rw [show M v e = m v ⟨e,h⟩ from eq v ⟨e,h⟩]
      exact signs v ⟨e,h⟩
    simp only [M,dite_eq_right h]
    split <;> simp
  rw [generated_on]
  exact congrArg generated (funext fun v ↦ funext (eq v))

theorem localAtlas :
    open Matrix Function in
    open Relations Replication in
    ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
      (a z : E → V) (L : Submodule ℚ (E → ℚ)),
      rho L ≤ D → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ h : ℕ, ∃ (A : Fin h → Finset V) (M : Fin h → V → E → ℚ),
        Atlas L a z A M (D * budget D k) := by
  intro E V _ _ D k a z L cap close h
  obtain ⟨A,trials⟩ := repeatTrials L _ cap close (star a z) h
  have localLift (i : Fin h) :
      ∃ M, Marked a z (removed A) M ∧ project (generated M) (domain (star a z) (A i)) ≤
        project L (domain (star a z) (A i)) := by
    let Y := domain (star a z) (A i)
    let l := a ∘ (Subtype.val : Y → E)
    let r := z ∘ (Subtype.val : Y → E)
    have pass (v) (hv : v ∉ removed A) :
        clean (project L Y) (tension (ZMod 2) l r) (star l r v) := by
      have test := trials.pass i v hv
      rw [tension_on] at test
      exact test
    obtain ⟨m,signs,sub⟩ := stars l r _ _ pass
    obtain ⟨M,good,eq⟩ := extend a z Y _ m signs
    exact ⟨M,good,eq.trans_le sub⟩
  choose M good sub using localLift
  refine ⟨A,M,trials.apart,trials.small,?_,good,sub⟩
  simpa only [removed,card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ A _ (fun i _ ↦ trials.small i)

theorem near_of (rank : (
    open Matrix Function in
    open Relations Replication in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (S : Finset V)
      (M : V → E → ℚ), Marked a z S M →
        distance (modTwo (generated M)) (tension (ZMod 2) a z) ≤
          S.card + (finrank ℚ (generated M) - finrank (ZMod 2) (tension (ZMod 2) a z)) ∧
        finrank (ZMod 2) (tension (ZMod 2) a z) ≤ finrank ℚ (generated M) + S.card)) :
    open Matrix Function in
    open Relations Replication in
    ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
      (a z : E → V) (L : Submodule ℚ (E → ℚ)),
      rho L ≤ D → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ (S : Finset V) (M : V → E → ℚ), Marked a z S M →
      ∀ Y : Set E, project (generated M) Y ≤ project L Y →
        distance (project L Y) (project (generated M) Y) ≤ k + Nat.log 2 D + S.card := by
  intro E V _ _ D k a z L cap close S M signs Y sub
  have loss := rank_loss_le_log_of_atMost (rho_le_iff.mp cap) Y
  have cmp := (distance_project_le _ _ Y).trans close
  have dim := finrank_le_finrank_add_distance (project (modTwo L) Y)
    (project (tension (ZMod 2) a z) Y)
  have marked : Marked (a ∘ (Subtype.val : Y → E)) (z ∘ Subtype.val) S
      (fun v (e : Y) ↦ M v e.val) := fun v e ↦ signs v e.val
  have bound := (rank _ _ _ _ marked).2
  rw [← generated_on,← tension_on] at bound
  change finrank (ZMod 2) (project (tension (ZMod 2) a z) Y) ≤
    finrank ℚ (project (generated M) Y) + S.card at bound
  rw [distance_comm,distance_of_le sub]
  omega

end GroupOptimization.DeltaModularIP.Shared.StarRepair

/-! # Local signed comparisons with all vertex labels retained -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem near :
    open Relations Replication Subdivision in
    ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
      (a z : E → V) (L : Submodule ℚ (E → ℚ)),
      rho L ≤ D → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ (S : Finset V) (M : V → E → ℚ), Marked a z S M →
      ∀ Y : Set E, project (generated M) Y ≤ project L Y →
        distance (project L Y) (project (generated M) Y) ≤ k + Nat.log 2 D + S.card := near_of binarySpan

end GroupOptimization.DeltaModularIP.Shared.StarRepair

end
