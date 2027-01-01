import GeneralDeltaChallenges.Paper6TU
import GroupOptimization.GroupConstrainedIP.TotalUnimodularity
import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds
import TrimodularIP.BitCode.TabulateAct

/-! # Proposition 6.10

We use the previously verified general TU algorithm of Paper II, Theorem 1.1,
as allowed in the first paragraph of §6.6. Its costs are rational and its
endpoints may be infinite. Finite endpoints rule out the improving-ray case
here. The repeated calls, including changing targets, are part of the program. -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program

variable {G : Type} [AddCommGroup G] [Fintype G] (I : TUInput G)

private theorem feasible (r : G) (x : Vec ℤ I.n) :
    (I.data r).problem.Feasible x ↔ I.Feasible r x := by
  simp [TUInput.data, Center.Data.problem, Instance.Feasible, System.Contains,
    Within, TUInput.Feasible, Pi.le_def, and_assoc]
  rfl

private theorem cost (r : G) (x : Vec ℤ I.n) :
    evaluate (I.data r).problem.c x = ((evaluate I.c x : ℤ) : ℚ) := by
  simp [TUInput.data, Center.Data.problem, Fractions.val, evaluate, zsmul_eq_mul]
  rfl

private theorem reply {j : Fin (Fintype.card G)} (z : Answer I.n)
    (ok : (I.data (I.e j)).problem.Correct z) : I.Reply j (.ipAnswer z) := by
  cases z with
  | infeasible =>
    exact Or.inl ⟨rfl,fun x hx ↦ ok x ((feasible I _ x).mpr hx)⟩
  | optimal x =>
    refine Or.inr ⟨x,rfl,(feasible I _ x).mp ok.1,fun y hy ↦ ?_⟩
    have le := ok.2 y ((feasible I _ y).mpr hy)
    rw [cost, cost] at le
    exact_mod_cast le
  | unbounded x d =>
    have zero : d = 0 := by
      funext i
      exact le_antisymm (ok.2.1.1.2.2 i (I.upper i) rfl)
        (ok.2.1.1.2.1 i (I.lower i) rfl)
    have lt := ok.2.2
    rw [zero, cost] at lt
    simp [evaluate] at lt

private theorem absorb {s C d t : ℕ} (h : t ≤ C * (s + 2)^d) :
    t ≤ 1 * (s + 2)^(C+d) := by
  rw [one_mul, pow_add]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega) _)))

theorem simultaneousTU : SimultaneousTU := by
  intro G add fin
  obtain ⟨p,d,e,_,_,prog⟩ := tuOptimization
  obtain ⟨C,run⟩ := prog G
  let J := fun i : TUInput G ↦ i.data 0
  let N := fun i ↦ (J i).size
  let src := fun i ↦ (J i).input
  have w : Time N (fun i ↦ (src i).words) := centerInputWords.pull J
  let E := make N src w
  have arg : Act E src := Act.arg _ rfl
  let n := fun _ : TUInput G ↦ Fintype.card G
  have body (D : Env (Steps n)) (a : Act D fun i ↦ src i.1)
      (j : Act D fun i ↦ .idx i.2.val) :
      Computes D (fun i ↦ i.1.Reply i.2) := by
    let K := fun i : Steps n ↦ i.1.data (i.1.e i.2)
    have inp : Act D (fun i ↦ (K i).input) := by
      refine actCongr ((a.fst.fst.pair (a.fst.snd.fst.pair j)).pair a.snd) ?_
      intro i
      change _ = Value.pair (Value.pair _ (Value.pair _ (.idx
        (i.1.e.symm (i.1.e i.2)).val))) _
      rw [Equiv.symm_apply_apply]
      rfl
    have size : Time D.N (fun i ↦ (K i).size) :=
      ((indexBound a.snd.fst.len).add (indexBound a.snd.snd.snd.fst.len)).add
        (indexBound a.fst.fst.len)
    refine subroutine (q := p) (d := C+d (Fintype.card G)) (e := C+e (Fintype.card G))
      inp size fun i ↦ ?_
    obtain ⟨t,x,ex,calls,time,bits,z,rfl,ok⟩ := run (K i) (AddEquiv.refl G) i.1.tu
    exact ⟨t,_,ex,calls,absorb time,absorb bits,reply i.1 z ok⟩
  obtain ⟨y,h,ok⟩ := tabulateAct (p := TUInput.Reply) (n := n) arg arg.fst.fst.len body
  exact Act.finish (N := N) (src := src) (h := w) (accept := TUInput.AllReplies)
    h (fun i ↦ ⟨y i,rfl,ok i⟩)

end GroupOptimization.GeneralDeltaIP.Paper.S6
