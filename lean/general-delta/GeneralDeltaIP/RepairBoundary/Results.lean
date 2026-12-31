import GeneralDeltaChallenges.RepairDisk
import GeneralDeltaIP.WallGraphSector.Results
import GeneralDeltaIP.GroupFresh.Basic

/-! # Boundary vertices of a common colour in an elementary disk cut -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations WallGraph Function
open scoped Classical

variable {E I : Type} {a b : E → I} {S : Set E} {n : ℕ} {p : Fin (n+1) → I}

/-- A recolouring constant on every monochromatic edge cannot add a new gap. -/
private theorem smaller_cut (disk : DiskOrder a b S p) (u v : Bits I)
    (keep : ∀ x y, Adj a b S x y → u x = u y → v x = v y) :
    support (gapRead a b S p v) ⊆ support (gapRead a b S p u) := by
  have transfer (x y) (edge : Adj a b S x y) (zero : u x + u y = 0) :
      v x + v y = 0 := by
    have eq := (by decide : ∀ c d : ZMod 2, c + d = 0 → c = d) _ _ zero
    rw [keep x y edge eq,CharTwo.add_self_eq_zero]
  rintro (e|k) hit zero
  · change edgeRead a b p S v (.inl e) ≠ 0 at hit
    change edgeRead a b p S u (.inl e) = 0 at zero
    by_cases he : e ∈ S
    · simp only [edgeRead,LinearMap.pi_apply,Sum.elim_inl,ite_eq_left he,
        LinearMap.add_apply,LinearMap.proj_apply] at hit zero
      exact hit (transfer _ _ ⟨e,he,.inl ⟨rfl,rfl⟩⟩ zero)
    simp [edgeRead,he] at hit
  exact hit (transfer _ _ (disk.rim k) zero)

theorem boundaryComponent_of_cycle (laws : CycleLaws) : BoundaryComponent := by
  intro E I _ _ a b S n p disk u elem i j diff
  let C := {v | u v = u (p i)}
  let A := sector a b S C {p i}
  have single : Tied a b S {p i} := by
    rintro _ _ _ rfl _ rfl
    rfl
  have comp : Component a b S C {p i} A :=
    makeComponent a b S C _ (Set.singleton_subset_iff.mpr rfl) single
  have start : p i ∈ A := comp.contains rfl
  have out : p j ∉ A := fun h ↦ diff.symm (comp.within h)
  let v := flag A
  have one : v (p i) = 1 := by simp [v,flag,start]
  have off : v (p j) = 0 := by simp [v,flag,out]
  have sub : support (gapRead a b S p v) ⊆ support (gapRead a b S p u) := by
    apply smaller_cut disk
    intro x y edge same
    have iff : x ∈ A ↔ y ∈ A :=
      ⟨fun hx ↦ comp.extend x hx y (same.symm.trans (comp.within hx)) edge,
       fun hy ↦ comp.extend y hy x (same.trans (comp.within hy)) edge.flip⟩
    simp only [v,flag,Set.indicator,iff]
  have live : gapRead a b S p v ≠ 0 := by
    intro zero
    have gap : cyclic n (v ∘ p) = 0 := funext fun k ↦ congrFun zero (.inr k)
    obtain ⟨c,constant⟩ := (laws n).1 _ gap
    exact one_ne_zero (one.symm.trans ((constant i).trans ((constant j).symm.trans off)))
  have mem : gapRead a b S p v ∈ edgeGaps a b S p :=
    ⟨edgeRead a b p S v,⟨v,rfl⟩,rfl⟩
  have eq := bits_equal (Set.Subset.antisymm sub (elem.2.2 _ mem live sub))
  have gap : cyclic n (v ∘ p - u ∘ p) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact funext fun k ↦ congrFun eq (.inr k)
  obtain ⟨c,constant⟩ := (laws n).1 _ gap
  refine ⟨A,comp.within,comp.tied,?_⟩
  intro k same
  have val : v (p k) - u (p k) = v (p i) - u (p i) := (constant k).trans (constant i).symm
  rw [same,sub_left_inj,one] at val
  by_contra miss
  simp [v,flag,miss] at val

end GroupOptimization.GeneralDeltaIP.PairRepair
