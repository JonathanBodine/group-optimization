import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.Work

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Center

def memory (t : Bool) (x d : Vec ℤ n) : Value := .pair (.bit t) (.pair (.integerVector x) (.integerVector d))

def query (I : Data) (t : Bool) (x d : Vec ℤ I.n) : Value :=
  .pair (memory t x d) (shifted I t x).input

def request (I : Data) (t : Bool) (x d : Vec ℤ I.n) (a : IP.Answer I.n) : Value :=
  .pair I.input (.pair (memory t x d) (.ipAnswer a))

structure Restore where
  I : Data
  t : Bool
  x : Vec ℤ I.n
  d : Vec ℤ I.n
  a : IP.Answer I.n
  tu : TotallyUnimodular I.sys.T
  ok : ready I t x d
  valid : (shifted I t x).problem.Correct a

namespace Restore
def src (J : Restore) := request J.I J.t J.x J.d J.a
def result (J : Restore) := merge J.t J.x J.d J.a
theorem words : Time (fun J : Restore ↦ J.src.words) (fun J ↦ J.src.words) := Small.base
def env := make (fun J : Restore ↦ J.src.words) src words

theorem shape (J : Restore) : ∃ (b : Bool) (u : Vec ℤ J.I.n),
    J.a = if b then .optimal u else .infeasible := by
  have ha : ((work J.I J.t).center J.x).Correct J.a := J.valid
  cases h : J.a with
  | infeasible => exact ⟨false,0,rfl⟩
  | optimal u => exact ⟨true,u,rfl⟩
  | unbounded x d =>
    rw [h] at ha
    have eq := (work J.I J.t).no_ray d (x := J.x) ha.2.1.1
    have lt := ha.2.2
    simp [eq,evaluate] at lt

theorem program : SP env (fun J ↦ .ipAnswer J.result) := by
  have arg : SP env src := Run.arg _
  have h := arg.snd.fst
  choose b u e using shape
  have flag : SP env (fun J ↦ .bit (b J)) := by
    have k : SP env (fun J ↦ .pair (.bit (b J))
        (if b J then .pair (.bit false) (.integerVector (u J)) else .bit false)) :=
      arg.snd.snd.congr fun J ↦ by rw [e];cases b J <;> rfl
    exact k.fst
  apply flag.holds.branchOn
  · intro D l
    have k : SP D (fun J ↦ .ipAnswer (.optimal (u J.val))) :=
      (arg.snd.snd.pull l).congr fun J ↦ by rw [e,ite_eq_left J.2]
    have y := Run.addHeights (E := D) (x := fun J ↦ J.val.x) (y := fun J ↦ u J.val)
      (h.snd.fst.pull l) k.snd.snd
    have yes := (Run.yes D).both ((Run.no D).both y)
    have no := (Run.yes D).both ((Run.yes D).both (y.both (h.snd.snd.pull l)))
    exact ((h.fst.holds.pull l).ite yes no).congr fun J ↦ by
      rw [result,e,ite_eq_left J.2];cases J.val.t <;> rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun J ↦ by
    rw [result,e,ite_eq_right J.2];rfl

theorem empty (J : Restore) (hn : J.I.n = 0) : J.a = J.result := by
  have ht : J.t = true := by
    by_contra ht
    have le := (J.ok.2.2 (Bool.eq_false_iff.mpr ht)).2.2
    have eq : J.d = 0 := funext fun i ↦ by have := i.isLt;omega
    simp [eq,evaluate] at le
  obtain ⟨b,u,e⟩ := shape J
  have eq : J.x = 0 := funext fun i ↦ by have := i.isLt;omega
  rw [result,e,ht,eq]
  cases b <;> simp [merge]

theorem assembled : Act env (fun J ↦ .ipAnswer J.result) := by
  have h : Act env src := Act.arg _ rfl
  apply h.snd.fst.snd.fst.len.byZero
  · let D := env.on (fun J ↦ J.I.n = 0)
    have a : Act D (fun J ↦ J.val.src) := Act.arg _ rfl
    obtain ⟨q,t,he,ht,hb⟩ := a.snd.snd
    exact ⟨q,t,fun J ↦ by dsimp only; rw [← empty J.val J.2];exact he J,ht,hb⟩
  let D := env.on (fun J ↦ ¬ J.I.n = 0)
  have a : Act D (fun J ↦ J.val.src) := Act.arg _ rfl
  exact Act.begin (E := D) (fun _ ↦ rfl) a a.fst.snd.snd.snd.snd.snd
    (fun J ↦ Nat.pos_of_ne_zero J.2) (program.pull (env.on_lift _))

end Restore
end GroupOptimization.GroupConstrainedIP.Displacement
