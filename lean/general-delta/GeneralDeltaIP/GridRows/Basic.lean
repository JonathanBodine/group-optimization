import GeneralDeltaChallenges.GridRows
import GeneralDeltaIP.GridBasisOrder.Results

/-! # Reading words on a coordinate basis -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {B : Set E} {w : E → Bits E}

theorem IsBasis.unique (h : IsBasis U B) {x y : Bits E} (hx : x ∈ U) (hy : y ∈ U)
    (same : ∀ i ∈ B, x i = y i) : x = y := by
  have pin : x - y ∈ center U B := by
    refine ⟨U.sub_mem hx hy,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact sub_eq_zero.mpr (same i i.property)
  funext e
  have mem : e ∈ hull U B := by
    have top : rk U B = rk U Set.univ := h.2
    exact le_antisymm ((Linking.mono U (Set.subset_univ (insert e B))).trans_eq top.symm)
      (Linking.mono U (Set.subset_insert e B))
  exact sub_eq_zero.mp ((mem_hull U B e).mp mem _ pin)

theorem IsBasis.axes (h : IsBasis U B) : ∃ w, Axes U B w := by
  have full : project U B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact h.1
  have lift (r : E) : ∃ x ∈ U, restrictCoords (ZMod 2) B x =
      fun i ↦ if i.val = r then 1 else 0 :=
    mem_project.mp (full.ge Submodule.mem_top)
  choose w mem eval using lift
  exact ⟨w,fun r _ ↦ ⟨mem r,fun i hi ↦ congrFun (eval r) ⟨i,hi⟩⟩⟩

theorem IsBasis.expand (h : IsBasis U B) (axes : Axes U B w) {x : Bits E} (hx : x ∈ U) :
    x = ∑ r ∈ B.toFinset, x r • w r := by
  apply h.unique hx (U.sum_mem fun r hr ↦ U.smul_mem _ (axes r (Set.mem_toFinset.mp hr)).1)
  intro i hi
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · simp [Pi.smul_apply,(axes i hi).2 i hi]
  intro r hr diff
  rw [Pi.smul_apply,(axes r (Set.mem_toFinset.mp hr)).2 i hi,ite_eq_right diff.symm,smul_zero]

theorem readBasis : ReadBasis :=
  fun _ _ h ↦ ⟨h.axes,fun _ axes _ hx ↦ h.expand axes hx⟩

theorem Axes.zero_of_hull (axes : Axes U B w) {S : Set E} {r e : E}
    (hr : r ∈ B) (sub : S ⊆ B) (off : r ∉ S) (mem : e ∈ hull U S) : w r e = 0 := by
  apply (mem_hull U S e).mp mem
  refine ⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩
  funext i
  change w r i = 0
  rw [(axes r hr).2 i (sub i.property),ite_eq_right (show i.val ≠ r from fun eq ↦ off (eq ▸ i.property))]

end GroupOptimization.GeneralDeltaIP.Grid
