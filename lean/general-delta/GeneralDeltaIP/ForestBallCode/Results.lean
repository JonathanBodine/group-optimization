import GeneralDeltaChallenges.ForestSearch
import GeneralDeltaIP.StarMachine.Results

/-! # Computing layers of a forest by iterating a vertex mask -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open GroupSFM GroupSFM.Machine StarCode ForestLift
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m r j : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {x y : ∀ i, Fin (m i)}
    {F G : ∀ i, Finset (Fin (m i))}

theorem neighborsCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (left : SP E (fun i ↦ .idx (x i).val)) (right : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (neighbors (a i) (z i) (x i) (y i)))) := by
  have ends := src.snd.snd
  refine (ends.fst.len.any (R := fun i e ↦ adjacent (a i) (z i) e (x i) (y i)) ?_).iff
    fun _ ↦ Iff.rfl
  intro _ l e
  have p := (ends.fst.pull l).get (i := fun i ↦ i.2) e
  have q := (ends.snd.pull l).get (i := fun i ↦ i.2) e
  have forward := (p.eqFin (left.pull l)).conj (q.eqFin (right.pull l))
  have backward := (q.eqFin (left.pull l)).conj (p.eqFin (right.pull l))
  exact (forward.disj backward).iff fun _ ↦ Iff.rfl

private theorem expandCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (seen : SP E (fun i ↦ .mask (G i))) :
    SP E (fun i ↦ .mask (expand (a i) (z i) (F i) (G i))) := by
  refine seen.len.mask fun _ l v ↦ ?_
  have old := (seen.pull l).mem v
  have outside := ((avoid.pull l).mem v).neg
  have hit := (seen.len.pull l).any (R := fun (i : Steps m) u ↦
    u ∈ G i.1 ∧ neighbors (a i.1) (z i.1) i.2 u) ?_
  · exact (old.disj (outside.conj hit)).iff fun _ ↦ by simp [expand]
  intro _ k u
  exact ((seen.pull (k.trans l)).mem u).conj (neighborsCode (src.pull (k.trans l)) (v.pull k) u)

theorem ballCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i)))
    (count : SP E (fun i ↦ .idx (j i))) :
    SP E (fun i ↦ .mask (ball (a i) (z i) (F i) (G i) (j i))) := by
  let state := fun i ↦ ball (a i) (z i) (F i) (G i)
  have store : Storage E j (fun i t ↦ .mask (state i t)) (fun _ _ _ ↦ True) :=
    Storage.masks roots.len.idx_time
  have init : SP E (fun i ↦ .mask (state i 0)) := roots
  refine count.fold init store fun _ l _ current ↦ ?_
  exact expandCode (G := fun i : Steps j ↦ state i.1 i.2.val) (src.pull l) (avoid.pull l) current

end GroupOptimization.GeneralDeltaIP.ForestCode
