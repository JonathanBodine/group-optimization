import GeneralDeltaChallenges.WingChart
import GeneralDeltaIP.BlockChoose.Results
import GeneralDeltaIP.BlockSimple.Results
import GeneralDeltaIP.Binary.CutOrder

/-! # Small shores in a three-connected binary space

Projections onto one or two labels have full rank. In the dual this
forces at least three independent readings on any set of four or more
labels. Their number is the number of slots left after private clearing.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Block Module
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}

private theorem full_small (h : ThreeConnected U) (S : Set ι) (size : Nat.card S ≤ 2) :
    project U S = ⊤ := by
  have total := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  have := h.1
  have := h.2 S
  have := cutOrder_le_finrank_project U S
  have upper := (project U S).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi,← Nat.card_eq_fintype_card]
  omega

theorem simple_connected (h : ThreeConnected U) : Block.Simple U := by
  refine ⟨fun i _ ↦ ?_,fun i _ j _ same ↦ ?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · have one : 1 ∈ project U {i} := by
      rw [full_small h _ (by rw [Nat.card_coe_set_eq,Set.ncard_singleton]; decide)]
      exact Submodule.mem_top
    obtain ⟨x,hx,eq⟩ := mem_project.mp one
    have hi : x i = 1 := congrFun eq ⟨i,rfl⟩
    exact ⟨x,hx,by rw [hi]; exact one_ne_zero⟩
  by_contra ne
  let S : Set ι := {i,j}
  have size : Nat.card S = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_eq_two.mpr ⟨i,j,ne,rfl⟩
  have sep : (fun a : S ↦ if a.val = i then 1 else 0) ∈ project U S := by
    rw [full_small h S size.le]
    exact Submodule.mem_top
  obtain ⟨x,hx,eq⟩ := mem_project.mp sep
  have hi : x i = 1 := by simpa using congrFun eq ⟨i,Or.inl rfl⟩
  have hj : x j = 0 := by simpa [Ne.symm ne] using congrFun eq ⟨j,Or.inr rfl⟩
  exact one_ne_zero (hi.symm.trans ((same x hx).trans hj))

theorem residual_three {D : Set ι} (h : ThreeConnected U) (hn : 4 ≤ Nat.card D)
    (P : Chart U D) : 3 ≤ Nat.card ↥(D \ P.slots) := by
  have hd : ThreeConnected (dual U) := ⟨h.1,fun S ↦ by rw [cutOrder_dual]; exact h.2 S⟩
  have bound := simpleBound _ (simple_connected hd) D
  have rank : 3 ≤ finrank (ZMod 2) (project (dual U) D) := by
    by_contra! small
    have pow := Nat.pow_le_pow_right (n := 2) (by decide)
      (show finrank (ZMod 2) (project (dual U) D) ≤ 2 by omega)
    exact (hn.trans_lt bound).not_ge pow
  rw [← dual_sectionSpace] at rank
  have dim := finrank_add_finrank_dual (sectionSpace U D)
  rw [← Nat.card_eq_fintype_card] at dim
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard D P.slots
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,P.basis.card] at total
  omega

theorem no_detached {X : Set ι} (h : ThreeConnected U) (hn : X.Nonempty)
    (hc : Xᶜ.Nonempty) (hx : ∀ x ∈ U, X.indicator x ∈ U) : False := by
  have zero : cutOrder U X = 0 := by
    apply (cutOrder_eq_zero_iff U X).mpr
    apply le_antisymm (sectionSpace_le_project _ _)
    intro y hy
    obtain ⟨x,mem,rfl⟩ := mem_project.mp hy
    exact mem_sectionSpace.mpr ⟨_,hx x mem,
      funext fun i ↦ Set.indicator_of_notMem i.property x,
      funext fun i ↦ Set.indicator_of_mem i.property x⟩
  have low := h.2 X
  rw [zero,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  have := (Set.ncard_pos X.toFinite).mpr hn
  have := (Set.ncard_pos Xᶜ.toFinite).mpr hc
  omega

end GroupOptimization.GeneralDeltaIP.Wing
