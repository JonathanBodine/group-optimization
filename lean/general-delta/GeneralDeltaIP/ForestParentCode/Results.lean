import GeneralDeltaChallenges.ForestSearch
import GeneralDeltaIP.ForestBallCode.Results

/-! # Computing depths and parent pointers from the reachable sets -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open GroupSFM GroupSFM.Machine StarCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {x : ∀ i, Fin (m i)}
    {F G S : ∀ i, Finset (Fin (m i))}

theorem preferCode (key : SP E (fun i ↦ .idx (x i).val))
    (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .idx (prefer (x i) (S i)).val) := by
  -- A sweep step starting from the empty set selects just the least member.
  have first := stepCode mask.len.empty mask
  have pick := mask.len.sumIdx (x := fun i v ↦ if v ∈ step ∅ (S i) then v.val else 0)
    fun D l j ↦ (((first.pull l).mem j).ite j (Run.zero D)).congr fun _ ↦ by split <;> rfl
  have hit := mask.len.any (R := fun i v ↦ v ∈ S i) fun _ l v ↦ (mask.pull l).mem v
  refine (hit.ite pick key).congr fun i ↦ ?_
  by_cases h : (S i).Nonempty
  · have yes : ∃ v, v ∈ S i := h
    simp [yes,step,prefer,h]
  have no : ¬∃ v, v ∈ S i := h
  simp [no,prefer,h]

theorem layerCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i))) :
    SP E (fun i ↦ Value.indices (layer (a i) (z i) (F i) (G i))) := by
  refine src.fst.vec fun _ l v ↦ ?_
  unfold layer
  refine Run.card (P := fun _ _ ↦ True) ?_
  refine (avoid.len.pull l).mask fun _ k j ↦ ?_
  have reach := ballCode (src.pull (k.trans l)) (avoid.pull (k.trans l))
    (roots.pull (k.trans l)) j
  exact (reach.mem (v.pull k)).neg.iff fun _ ↦ by simp

private theorem earlierCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i)))
    (v : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .mask (earlier (a i) (z i) (F i) (G i) (x i))) := by
  have reach := ballCode src avoid roots src.fst
  have depth := layerCode src avoid roots
  have d := depth.get (i := x) v
  refine src.fst.mask fun _ l u ↦ ?_
  have adj := neighborsCode (src.pull l) (v.pull l) u
  have low := ((depth.pull l).get (i := fun i ↦ i.2) u).lt (d.pull l)
  exact (((reach.pull l).mem u).conj (adj.conj low)).iff fun _ ↦ by simp [earlier]

theorem parentCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (F i))) (roots : SP E (fun i ↦ .mask (G i))) :
    SP E (fun i ↦ Gain.Reading.Path.labels (parent (a i) (z i) (F i) (G i))) := by
  have reach := ballCode src avoid roots src.fst
  refine src.fst.vec fun _ l v ↦ ?_
  have options := earlierCode (src.pull l) (avoid.pull l) (roots.pull l) v
  refine (((reach.pull l).mem v).ite (preferCode v options) v).congr fun i ↦ ?_
  unfold parent
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.ForestCode
