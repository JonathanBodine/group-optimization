import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowSteps

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP GroupSFM GroupSFM.Machine
open Circuits (columns realMat μ)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w v : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}

structure Task (k D : ℕ) where
  p : ℕ
  n : ℕ
  T : Mat ℤ p n
  b : Vec ℤ p
  w : Fin k → OrderedRow n
  retained : Retained T w D

namespace Task

variable (I : Task k D)

def size := I.p + I.n + k

def src := data I.T I.b I.w

def out := answer I.b I.retained

theorem words : Time (@size k D) (fun I ↦ I.src.words) := by
  have hp : Time (@size k D) (fun I ↦ I.p) := Small.base.mono fun I ↦ by unfold size; omega
  have hn : Time (@size k D) (fun I ↦ I.n) := Small.base.mono fun I ↦ by unfold size; omega
  have hk : Time (@size k D) (fun _ ↦ k) := .const k
  have vec := (hn.add hn).add (.const 1)
  have mat := ((hp.mul vec).add hp).add (.const 1)
  have row := (vec.add (.const 3)).add (.const 1)
  have rows := ((hk.mul row).add hk).add (.const 1)
  have pair := fun {x y : Task k D → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  refine (pair (pair (hn.add (.const 1)) mat) (pair ((hp.add hp).add (.const 1)) rows)).mono fun I ↦ ?_
  have ma : (Value.integerMatrix I.T).words = I.p * (I.n + I.n + 1) + I.p + 1 :=
    Value.mat_words (overQ I.T)
  simp [src,data,ma,OrderedRow.input,Value.integerVector,Value.words,Value.rats_words]

def env : Env (Task k D) :=
  ⟨fun _ ↦ silent,size,src,fun I B ↦ I.src.width ≤ B,words,Small.budget fun _ _ h ↦ h⟩

theorem prepared (hk : 0 < k) :
    Seed.SP (@env k D) (fun I ↦ .pair (Seed.seed true) I.src) := by
  have arg : Seed.SP (@env k D) src := Seed.Run.arg _
  let j := (⟨0,hk⟩ : Fin k)
  have den := (arg.snd.snd.get (i := fun _ ↦ j) (Seed.Run.zero _)).snd.snd
  have nz (I : Task k D) : ((I.w j).den : ℚ) ≠ 0 := by exact_mod_cast (I.w j).pos.ne'
  have unit : Seed.SP (@env k D) (fun _ ↦ .rat 1) :=
    (den.divQ den nz).congr fun I ↦ by rw [div_self (nz I)]
  exact ((Seed.Run.one env).both unit).both arg

theorem assembled :
    ∃ p, Seed.Integral.Runs (@env k D).N env.pre src p out := by
  have fit : Seed.Integral.Fits (@env k D).N env.pre src := ⟨env.words,env.width⟩
  have rows := fit.second.comp fit.second.out.second
  by_cases hk : k = 0
  · subst k
    have he : @out 0 D = fun I ↦ withResult (.vec 0 fun i ↦ (I.w i).input) := by
      funext I
      have h : integral I.b I.retained := fun j ↦ Fin.elim0 j
      rw [out,answer,ite_eq_left h]
      exact congrArg withResult (Value.vec_eq rfl fun i ↦ Fin.elim0 i)
    rw [he]
    have n := fit.first.comp fit.first.out.first
    have yes := (n.pair n).out.prim (b := fun _ ↦ .bit true) .eq .eq
      (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval])
    exact ⟨_,((n.pair n).comp yes).pair rows⟩
  have same := fit.first.pair fit.second
  have padded := same.pair (rows.pair same)
  have start := padded.comp (Seed.Integral.start (fun _ ↦ Nat.pos_of_ne_zero hk) padded.out)
  have unit := (start.comp start.out.first).pair same
  obtain ⟨_,prep⟩ := Seed.Integral.discrete (fun _ ↦ rfl) (@prepared k D (Nat.pos_of_ne_zero hk))
  have run : ISP (@env k D) out := program (A := fun I ↦ I.T) (b := fun I ↦ I.b)
    (W := fun I ↦ I.w) (E := env) (fun _ ↦ rfl) (Run.arg _) (fun I ↦ I.retained)
  obtain ⟨_,solve⟩ := Seed.Integral.simulated run
  exact ⟨_,unit.comp (prep.comp solve)⟩

end Task
end GroupOptimization.GroupConstrainedIP.RowBound
