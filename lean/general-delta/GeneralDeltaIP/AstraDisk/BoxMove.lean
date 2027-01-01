import GeneralDeltaIP.AstraDisk.MarksOnGrid
import GeneralDeltaIP.SwitchContract.Results

/-! # D.9. Moving one chosen owned vertex per separated wall site -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}
    {I : Type} {S : I → Site r} {L R : I → Grid.Vertex n}
    {F : I → Bool → Site r → Prop} {d e : I}
    {D : Link r → ℕ} {v : I → Mark D}

open Grid Relations

lemma Placement.column {w : I → Bool → Vertex n} {q : (I → Bool) → Mark D → Vertex n}
    (p : Placement c D v w q) {G : Type} (N : Matrix G (Mark D) (ZMod 2))
    (ξ : Bits I) (d : I) (f : G) :
    Switch.collect N (q (fun i ↦ decide (ξ i = 1))) f (w d true) =
      Switch.collect N (q (fun _ ↦ false)) f (w d true) + ξ d * N f (v d) := by
  let a := fun i ↦ decide (ξ i = 1)
  have add (x : Mark D) :
      (@ite (ZMod 2) (q a x = w d true) (Classical.propDecidable _) (N f x) 0) =
      (@ite (ZMod 2) (q (fun _ ↦ false) x = w d true) (Classical.propDecidable _) (N f x) 0) +
        (if x = v d then ξ d * N f (v d) else 0) := by
    by_cases h : x = v d
    · subst x
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) (ξ d) with eq|eq <;>
        simp [p.read,a,eq,(p.diff d).symm]
    rw [ite_eq_right h,add_zero]
    by_cases m : q a x = w d true
    · rw [ite_eq_left m,ite_eq_left ((p.same d a x h).mp m)]
    rw [ite_eq_right m,ite_eq_right (mt (p.same d a x h).mpr m)]
  unfold Switch.collect
  refine (Finset.sum_congr rfl (fun x _ ↦ add x)).trans ?_
  rw [Finset.sum_add_distrib]
  apply congrArg (fun z : ZMod 2 ↦ _ + z)
  rw [Finset.sum_eq_single_of_mem (v d) (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  exact fun x _ ne ↦ ite_eq_right ne

end Switching
open Switching

theorem moveWallVertex : MoveWallVertex := by
  intro c r _ large D I _ v ok far
  have proper : Proper r (r/100 - 1) := by unfold Proper; omega
  obtain ⟨w,q,p⟩ := placement proper large ok far
  refine ⟨fun i ↦ w i true,fun _ _ e ↦ p.unique e,p.separated,p.depth,?_⟩
  intro G N even
  refine ⟨Matrix.of fun f i ↦ Switch.collect N (q (fun _ ↦ false)) f (w i true),?_⟩
  intro ξ
  let a := fun i ↦ decide (ξ i = 1)
  exact ⟨Matrix.of (Switch.collect N (q a)),(Switch.collectRows N (q a)).2 even,
    Switch.contract N _ _ _ _ _ (p.model a),p.column N ξ⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
