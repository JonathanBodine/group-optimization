import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Replies

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open LP

def zeros (n : ℕ) : Fractions n := ⟨0,1,fun _ ↦ zero_lt_one⟩

@[simp] theorem zeros_val : (zeros n).val = 0 := by ext;simp [zeros,Fractions.val]

structure Question where
  p : ℕ
  n : ℕ
  B : ℕ
  A : Mat ℤ p n
  b : Fractions p

namespace Question

def size (I : Question) := I.p + I.n + I.B

def src (I : Question) := Value.pair (.pair (.idx I.B) (.idx I.n))
  (.pair (.integerMatrix I.A) (.fractions I.b))

theorem words : Time size (fun u ↦ u.src.words) := by
  have hp : Time size p := Small.base.mono fun u ↦ by unfold size;omega
  have hn : Time size n := Small.base.mono fun u ↦ by unfold size;omega
  have hb : Time size B := Small.base.mono fun u ↦ by unfold size;omega
  have v := (hp.add hp).add (.const 1)
  have w := (hn.add hn).add (.const 1)
  have mat := ((hp.mul w).add hp).add (.const 1)
  have pair := fun {x y : Question → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  refine (pair (pair (hb.add (.const 1)) (hn.add (.const 1))) (pair mat (pair v v))).mono fun I ↦ ?_
  simp [src,Value.fractions,Value.integerVector,Value.integerMatrix,Value.words,Value.rats]

def env : Env Question := make size src words

def answer (s : LPSolver) (I : Question) :=
  if I.p = 0 then Value.pair (.bit true) (.bit false)
  else feas (result s I.A I.b (zeros I.n))

theorem sound {s : LPSolver} (ok : LPCorrect s) (I : Question) :
    FeasibilityReply I.A I.b.val (answer s I) := by
  unfold answer
  split
  · rename_i hp
    refine .inr ⟨zeros I.n,by rw [ite_eq_left hp],fun _ ↦ zeros_val,?_,?_⟩
    · intro i; have := i.isLt;omega
    intro hh
    have : I.n ≤ I.p := hh ▸ (by simpa using (overQ I.A).rank_le_card_height)
    have hn : I.n = 0 := by omega
    refine ⟨fun i ↦ ?_,fun d _ ↦ ?_⟩
    · have := i.isLt;omega
    ext i;have := i.isLt;omega
  · rename_i hp
    apply feasCorrect (Nat.pos_of_ne_zero hp)
    simpa only [zeros_val] using correct ok I.A I.b (zeros I.n)

theorem solve :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Question,
      Runs q d e I.size I.src (FeasibilityReply I.A I.b.val) := by
  obtain ⟨s,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  suffices h : Act env (answer s) from h.finish (accept := fun I ↦ FeasibilityReply I.A I.b.val)
    (sound ok)
  have h : Act env src := Act.arg env rfl
  apply h.snd.fst.len.byZero
  · let E := env.on fun I ↦ I.p = 0
    have ha : Act E (fun I ↦ I.val.src) := Act.arg E rfl
    have e (I : {I : Question // I.p = 0}) :
        answer s I.val = .pair (.bit true) (.bit false) := ite_eq_left I.property
    simp only [e]
    exact (ha.fst.fst.bool true).pair (ha.fst.fst.bool false)
  let E := env.on fun I ↦ ¬ I.p = 0
  have ha : Act E (fun I ↦ I.val.src) := Act.arg E rfl
  apply Act.begin (E := E) (fun _ ↦ rfl) ha ha.snd.snd (fun I ↦ Nat.pos_of_ne_zero I.property)
  have arg : SP E (fun I ↦ I.val.src) := Run.arg _
  have hc : SP E (fun I ↦ .fractions (zeros I.val.n)) := by
    refine (zeroProgram arg.fst.snd).both (Q := fun _ _ ↦ True) ?_
    exact arg.fst.snd.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp [zeros]
  have hh := resultProgram prog arg.snd.fst arg.snd.snd hc
  refine ((programs hh fun I ↦ shape (correct ok I.val.A I.val.b (zeros I.val.n))).2).congr ?_
  intro I
  exact (ite_eq_right I.property).symm

end Question

end GroupOptimization.GroupConstrainedIP.Certificates
