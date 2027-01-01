import GeneralDeltaChallenges.Paper3Width
import GeneralDeltaIP.FlagTangle.Split
import GeneralDeltaIP.Width.Minor
import GeneralDeltaIP.Cost.Cut

/-!
# Linear regular-distance bound from a branch decomposition (Proposition 3.3)

Use the rooted binary layout underlying the definition of branch-width.
Its root is the full ground set, so no separate root-leaf case is needed.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Replication Module GroupOptimization.GeneralDeltaIP.Flag

variable {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2))

/-- Splitting off the projection, while retaining the complementary section,
costs at most one cut order in the max distance. -/
theorem projection_section (S : Set E) :
    regularDistance U ≤ cutOrder U S +
      (regularDistance (project U S) + regularDistance (sectionSpace U Sᶜ)) := by
  classical
  let W := cutSum S (project U S) (sectionSpace U Sᶜ)
  have eq : finrank (ZMod 2) W = finrank (ZMod 2) U := by
    have h := finrank_sectionSpace_add_finrank_project U Sᶜ
    rw [compl_compl] at h
    unfold W
    rw [finrank_cutSum, add_comm]
    exact h
  have h₁ := codimSum_add_twice_finrank_inf U W
  have h₂ : codimSum U W ≤ 2 * cutOrder U S := codimSum_cutSum_project_section_le U S
  refine (regularDistance_triangle U W).trans
    (Nat.add_le_add ?_ (regularDistance_cutSum_le S _ _))
  rw [distance, eq, max_self]
  omega

omit [Fintype E] in
theorem regular_projection_inside {S Y : Set E} {T : Set S}
    (h : Regular (project U Y)) (inside : ∀ i : T, i.val.val ∈ Y) :
    Regular (project (project U S) T) := by
  let p : T → Y := fun i ↦ ⟨i.val.val, inside i⟩
  have eq : project (project U S) T = copies (project U Y) p := by
    rw [project, project, copies, project, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  exact eq.symm ▸ Replication.regular p h

/-- Choose a deepest nonregular node of the decomposition. -/
theorem find_piece {w : ℕ} {S : Set E} (tree : Layout U w S)
    (h : ¬ Regular (project U S)) :
    ∃ A : Set E, cutOrder U A ≤ w ∧ ¬ Regular (project U A) ∧
      regularDistance (project U A) ≤ w := by
  classical
  induction tree with
  | @leaf A small _ =>
    have ha := regularDistance_le_corank (project U A)
    have hb := regularDistance_le_finrank (project U A)
    rw [Nat.card_eq_fintype_card] at small
    exact (h (regularDistance_eq_zero_iff.mp (by omega))).elim
  | @fork A B _ ta _ hc ia ib =>
    by_cases ha : Regular (project U A)
    · by_cases hb : Regular (project U B)
      · let T : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
        have left : Regular (project (project U (A ∪ B)) T) :=
          regular_projection_inside U ha (fun i ↦ i.property)
        have right : Regular (project (project U (A ∪ B)) Tᶜ) :=
          regular_projection_inside U hb (fun i ↦ i.val.property.resolve_left i.property)
        have hr := (GroupOptimization.GeneralDeltaIP.Flag.split (project U (A ∪ B)) T).1
        rw [left.zero, right.zero, zero_add, zero_add] at hr
        exact ⟨A ∪ B, hc, h, hr.trans ((cutOrder_project_le U _ A).trans ta.cut_le)⟩
      exact ib hb
    exact ia ha

theorem distance_at (k w : ℕ) :
    ∀ {ι : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2)),
      nonregularity V = k → branchWidth V ≤ w → regularDistance V ≤ 2 * k * w := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ι _ V hk hw
    by_cases hv : Regular V
    · rw [hv.zero]
      exact Nat.zero_le _
    have top : ¬ Regular (project V Set.univ) := by
      intro h
      let p : ι → ↥(Set.univ : Set ι) := fun i ↦ ⟨i, Set.mem_univ _⟩
      have eq : copies (project V Set.univ) p = V := by
        rw [copies, project, ← Submodule.map_comp]
        exact copies_id V
      exact hv (eq ▸ Replication.regular p h)
    obtain ⟨A, ha, hb, hc⟩ := find_piece V ((branchWidth_le_iff V w).mp hw) top
    have hp : nonregularity (project V A) ≠ 0 := mt (vanishing _).mp hb
    have hs := concat V A
    have hlt : nonregularity (sectionSpace V Aᶜ) < k := by omega
    have hr := ih _ hlt _ rfl ((branchWidth_section_le V Aᶜ).trans hw)
    have hm := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 hlt)
    rw [Nat.mul_succ, Nat.add_mul] at hm
    exact (projection_section V A).trans (by omega)

theorem linearDistance : LinearDistance := by
  intro E _ V
  have h := distance_at _ _ V rfl le_rfl
  refine ⟨h, (regularCost_le_twice_regularDistance V).trans ?_⟩
  have hm := Nat.mul_le_mul_left 2 h
  rwa [← Nat.mul_assoc, ← Nat.mul_assoc] at hm

end GroupOptimization.GeneralDeltaIP.Paper.S3
