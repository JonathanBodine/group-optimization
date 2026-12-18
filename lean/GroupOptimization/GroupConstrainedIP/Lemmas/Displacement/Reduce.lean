import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.IssueCode

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Center

def domain := {I : Data // TotallyUnimodular I.sys.T}
def N (i : domain) := i.val.size
def src (i : domain) := i.val.input
def deliver (s : LPSolver) (i : domain) :=
  if i.val.n = 0 then trivialQuery i.val else issue i.val (raw s i.val)

theorem words : Time N (fun i ↦ (src i).words) := by
  have hp : Time N (fun i ↦ i.val.p) := Small.base.mono fun i ↦ by unfold N Data.size;omega
  have hn : Time N (fun i ↦ i.val.n) := Small.base.mono fun i ↦ by unfold N Data.size;omega
  have hm : Time N (fun i ↦ i.val.L.m) := Small.base.mono fun i ↦ by unfold N Data.size;omega
  have pair := fun {x y : domain → ℕ} (b : Time N x) (c : Time N y) ↦
    (b.add c).add (.const 1)
  have ends := ((hn.mul (.const 3)).add hn).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have w := pair hn hn
  have mat := ((hp.mul w).add hp).add (.const 1)
  refine (pair lab (pair mat (pair (pair hp hp) (pair ends (pair ends (pair w w)))))).mono fun i ↦ ?_
  have hl := labelWords i.val.L
  have eq (f : Fin i.val.n → Option ℤ) : (Value.ends f).words = i.val.n * 3 + i.val.n + 1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have ma : (Value.integerMatrix i.val.sys.T).words =
      i.val.p * (i.val.n+i.val.n+1) + i.val.p + 1 := Value.mat_words (overQ i.val.sys.T)
  simp only [src,Data.input,Value.words,eq,ma,Value.fractions,Value.integerVector,Value.rats_words]
  omega

def env := make N src words

end GroupOptimization.GroupConstrainedIP.Displacement
