import GroupOptimization.Minimization.Seed.PotentialSolver

namespace GroupOptimization.GroupSFM.Machine.Seed.Pot

open GroupOptimization.GroupSFM.Height Height.Instance
attribute [local instance] IndexedLabels.add

section
variable {n k : ℕ}

def output : Status n → Value
  | .infeasible => .bit false
  | .unbounded _ _ => .bit true
  | .optimal z _ => .vec n fun v ↦ .signedBinary (z v)

def tally (Y : Finset (Fin (k*n))) (v : Fin n) : ℕ :=
  ∑ i : Fin k, if v ∈ slice Y i then 1 else 0

theorem tally_le (Y : Finset (Fin (k*n))) (v : Fin n) : tally Y v ≤ k := by
  unfold tally
  apply le_trans (b := ∑ _i : Fin k, (1 : ℕ))
  · exact Finset.sum_le_sum fun _ _ ↦ by split <;> omega
  · simp

theorem project_eq (Y : Finset (Fin (k*n))) (o v : Fin n) :
    project k o Y v = (tally Y v : ℤ) - tally Y o := by
  simp [project,realize,Finset.sum_apply,layer,ind,tally,Finset.sum_sub_distrib]

end

section
variable {Ω : Type*} {E : Env Ω} {n m : Ω → ℕ}
variable {o v : ∀ u, Fin (n u)} {Y : ∀ u, Finset (Fin (m u * n u))}

theorem counts (hn : SP E (fun u ↦ .idx (n u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hy : SP E (fun u ↦ .mask (Y u))) (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .idx (tally (Y u) (v u))) := by
  refine hm.sumIdx (x := fun u i ↦ if v u ∈ slice (Y u) i then 1 else 0) ?_
  intro D l hi
  exact (((hn.pull l).sliceMask hi (hy.pull l)).mem (hv.pull l)).iteIdx (.one D) (.zero D)

theorem heights (hn : SP E (fun u ↦ .idx (n u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hy : SP E (fun u ↦ .mask (Y u))) (ho : SP E (fun u ↦ .idx (o u).val))
    (K : ℕ) (size : ∀ u, m u ≤ K) :
    SP E (fun u ↦ .vec (n u) fun i ↦ .signedBinary (project (m u) (o u) (Y u) i)) := by
  have a := counts hn hm hy ho
  refine hn.vec fun D l hi ↦ ?_
  have b := counts (hn.pull l) (hm.pull l) (hy.pull l) (v := fun i ↦ i.2) hi
  refine (b.binaryDiff (a.pull l) K (fun i ↦ (tally_le _ _).trans (size i.1))
    (fun i ↦ (tally_le _ _).trans (size i.1))).congr fun i ↦ ?_
  rw [project_eq]

theorem decodeProgram {a : ∀ u, Reply (Fin ((m u-1)*n u)) ℚ} {b : ∀ u, Reply (Fin (n u)) ℚ}
    (hn : SP E (fun u ↦ .idx (n u))) (hm : SP E (fun u ↦ .idx (m u)))
    (ho : SP E (fun u ↦ .idx (o u).val)) (ha : SP E (fun u ↦ .reply (a u)))
    (hb : SP E (fun u ↦ .reply (b u))) (K : ℕ) (size : ∀ u, m u - 1 ≤ K) :
    SP E (fun u ↦ output (decode (o u) (m u) (a u) (b u))) := by
  have hz := heights hn (hm.sub (.one E)) ha.snd.fst ho K size
  have r := hb.snd.snd
  have zero := (r.subQ r).congr (y := fun _ ↦ .rat 0) fun _ ↦ by simp
  have ans := (r.ltQ zero).ite (Run.yes E) hz
  refine (ha.fst.holds.ite ans (Run.no E)).congr fun _ ↦ ?_
  dsimp only [decode]
  split_ifs <;> rfl

end

def small (K : ℕ) := Height.Instance.env.on fun I : Instance.{0} ↦ k I ≤ K

theorem bounded (K : ℕ) : SP (small K) (fun u ↦ output (result u.1)) := by
  have l := liftOn Height.Instance.env fun I : Instance.{0} ↦ k I ≤ K
  have h : SP (small K) (fun u ↦ u.val.input) := Run.arg _
  have vals := program.pull l
  exact decodeProgram h.fst.snd.fst.len h.fst.groupOrder h.snd.fst vals.fst vals.snd K fun u ↦ u.2

end GroupOptimization.GroupSFM.Machine.Seed.Pot
