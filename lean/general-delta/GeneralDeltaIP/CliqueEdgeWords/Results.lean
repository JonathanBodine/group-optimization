import GeneralDeltaIP.CliqueEdgeWords.Triangle
import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.CellOrder.Parity

/-! # Local words for the edges of a specified clique

Restrict the lifted relation to the cell of the chosen edge. This
removes all other clique labels. The public trace cannot vanish, since
that would express the chosen edge solely in terms of the pins.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Binary Function Relations Block Replication
open scoped Classical

namespace EdgeLift

variable {E M C : Type} [Fintype E] [Fintype M] {W A : Space E} {P : Set E}
    {n : ℕ} {q : Edge n → E} {tag : E → C} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem choose_word (spec : Specified W q P) (large : 3 ≤ n) (inj : Injective (tag ∘ q))
    (eq : dual W = A ⊓ LinearMap.ker f) (cells : Pair.Cells A tag f) (e : Edge n) :
    ∃ w, LocalWord A P tag (q e) w := by
  obtain ⟨x,hx,one,sub⟩ := lift spec large e
  have mem : x ∈ A := (show x ∈ A ⊓ LinearMap.ker f from eq ▸ hx).1
  let S := tag ⁻¹' {tag (q e)}
  refine ⟨S.indicator x,cells.1 _ _ mem,(Set.indicator_of_mem (show q e ∈ S from rfl) x).trans one,?_⟩
  intro i hi
  have cell : i ∈ S := by_contra fun out ↦ hi (Set.indicator_of_notMem out _)
  refine ⟨?_,cell⟩
  have hit : i ∈ support x := fun zero ↦ hi ((Set.indicator_of_mem cell x).trans zero)
  rcases sub hit with ⟨d,rfl⟩ | pin
  · exact .inl (congrArg q (inj cell))
  exact .inr pin

omit [Fintype M] in
theorem visible (spec : Specified W q P) (eq : dual W = A ⊓ LinearMap.ker f)
    (e : Edge n) {w : Bits E} (word : LocalWord A P tag (q e) w) : f w ≠ 0 := by
  intro zero
  have mem : w ∈ dual W := by
    rw [eq]
    exact ⟨word.1,LinearMap.mem_ker.mpr zero⟩
  have dep : (Pi.single (q e) 1 : Bits E) ∈ dual (center W P) := by
    refine Mark.PanelDuality.dual_center.mpr ⟨w,mem,?_⟩
    intro i out
    by_cases hit : i = q e
    · subst i
      simpa using word.2.1
    rw [Pi.single_eq_of_ne hit]
    exact by_contra fun nz ↦ (word.2.2 nz).1.elim hit out
  let y : Bits (Fin n) := Pi.single e.val.1 1
  have live : difference n y ∈ copies (center W P) q := spec.2.2.ge ⟨y,rfl⟩
  obtain ⟨x,hx,read⟩ := mem_copies.mp live
  have bit := mem_dual.mp dep x hx
  rw [dotProduct_single,mul_one] at bit
  have bad : difference n y e = 0 := (congrFun read e).symm.trans bit
  simp [difference,y,e.property.ne.symm] at bad

end EdgeLift

theorem edgeWords : EdgeWords := by
  intro E M C _ _ W A P tag f n q large eq cells spec inj
  choose w words using EdgeLift.choose_word spec large inj eq cells
  have ends (e : Edge n) : ∃ a b, a ≠ b ∧ f (w e) = pair a b := by
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (EdgeLift.visible spec eq e (words e))
    have even := cells.2.1 _ (words e).1
    obtain ⟨T,small,inside⟩ := cells.2.2 (tag (q e))
    have inc := inside _ (words e).1 ((words e).2.2.trans Set.inter_subset_right)
    have bound : Nat.card (support (f (w e))) ≤ 3 := by
      rw [Nat.card_coe_set_eq] at small ⊢
      exact (Set.ncard_le_ncard inc).trans small
    have light : wt (f (w e)) ≤ 2 := by
      rw [wt,← Nat.card_coe_set_eq]
      exact Pair.support_le_two even bound
    obtain ⟨a,ne,same⟩ := light_pair even light hb
    exact ⟨a,b,ne,same⟩
  choose a b pairwise using ends
  exact ⟨w,a,b,fun e ↦ ⟨words e,pairwise e⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique
