import GeneralDeltaChallenges.StarMachine
import GeneralDeltaIP.StarTrialCode.Results

/-! # Masks for stars, retained columns and failed trials -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open GroupSFM GroupSFM.Machine StarRepair
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r N m : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))}

theorem starCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask (star (a i) (z i) (v i)).toFinset) := by
  have ends := src.snd.snd
  refine ends.fst.len.mask fun _ l e ↦ ?_
  have p := (ends.fst.pull l).get (i := fun i ↦ i.2) e
  have q := (ends.snd.pull l).get (i := fun i ↦ i.2) e
  refine ((p.eqFin q).neg.conj ((p.eqFin (key.pull l)).disj (q.eqFin (key.pull l)))).iff
    fun i ↦ ?_
  rw [Set.mem_toFinset]
  rfl

theorem domainCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (mask : SP E (fun i ↦ .mask (T i))) :
    SP E (fun i ↦ .mask (domain (star (a i) (z i)) (T i)).toFinset) := by
  refine src.snd.snd.fst.len.mask fun _ l e ↦ ?_
  refine ((mask.len.pull l).all (R := fun (i : Steps N) v ↦ v ∈ T i.1 →
    i.2 ∉ star (a i.1) (z i.1) v) ?_).iff fun _ ↦ by rw [Set.mem_toFinset]; rfl
  intro _ k v
  have hit := (starCode (src.pull (k.trans l)) v).mem (e.pull k)
  exact (((mask.pull (k.trans l)).mem v).imp hit.neg).iff fun _ ↦ by rw [Set.mem_toFinset]

theorem failuresCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (B i))) (mask : SP E (fun i ↦ .mask (T i))) :
    SP E (fun i ↦ .mask (failures (H i) (a i) (z i) (B i) (T i))) := by
  have cols := domainCode src mask
  refine src.fst.mask fun _ l v ↦ ?_
  have eligible := (((avoid.pull l).mem v).disj ((mask.pull l).mem v)).neg
  have ok := acceptsCode (src.snd.fst.pull l) (cols.pull l) (starCode (src.pull l) v)
  exact (eligible.conj ok.neg).iff fun _ ↦ by simp [failures]

end GroupOptimization.GeneralDeltaIP.StarCode
