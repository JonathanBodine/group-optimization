import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Divide

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

structure Data (indexed : Bool) (a : ℕ) where
  β : Bool
  I : Presentation β
  D : ℕ
  sizeBound : if indexed then True else D = a
  ind : Independent I
  point : ∃ x, I.affine x
  height : μ I.space ≤ D

namespace Data
variable {indexed : Bool} {a : ℕ}

def N (i : Data indexed a) := if indexed then i.I.size + i.D else i.I.size
def src (i : Data indexed a) := if indexed then Value.pair i.I.input (.idx i.D) else i.I.input
def out (s : LPSolver) (i : Data indexed a) := if i.I.n = 0 then empty i.I else answer i.I i.D (plan s i.I)

theorem good (ok : LPCorrect s) (i : Data indexed a) : Preprocessed i.I i.D (out s i) := by
  unfold out
  split
  · exact empty_ok i.I (by assumption) i.point _
  exact certified ok i.I i.ind i.height

theorem fracWords (v : Fractions n) : (Value.fractions v).words = (n+n+1)+(n+n+1)+1 := by
  simp [Value.fractions,Value.integerVector,Value.rats_words,Value.words]

theorem words : Time (@N indexed a) (fun i ↦ i.src.words) := by
  have hp : Time (@N indexed a) (fun i ↦ i.I.p) :=
    Small.base.mono fun i ↦ by unfold N Presentation.size; split <;> omega
  have hn : Time (@N indexed a) (fun i ↦ i.I.n) :=
    Small.base.mono fun i ↦ by unfold N Presentation.size; split <;> omega
  have hm : Time (@N indexed a) (fun i ↦ i.I.L.m) :=
    Small.base.mono fun i ↦ by unfold N Presentation.size; split <;> omega
  have hd : Time (@N indexed a) D :=
    (Small.base.add (.const a)).mono fun i ↦ by
      have := i.sizeBound
      unfold N
      split at this <;> simp_all
      omega
  have pair := fun {x y : Data indexed a → ℕ} (b : Time N x) (c : Time N y) ↦
    (b.add c).add (.const 1)
  have ends := ((hn.mul (.const 3)).add hn).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have v := pair hn hn
  have w := pair (hn.add hp) (hn.add hp)
  have rows := ((hp.mul (pair v v)).add hp).add (.const 1)
  have input := pair (.const 1) (pair lab (pair ends (pair ends
    (pair (pair v v) (pair rows (pair w w))))))
  refine (pair input (hd.add (.const 1))).mono fun i ↦ ?_
  have hl := labelWords i.I.L
  have eq (f : Fin i.I.n → Option ℤ) : (Value.ends f).words = i.I.n * 3 + i.I.n + 1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have rv : (Value.vec i.I.p fun j ↦ .fractions (i.I.v j)).words =
      i.I.p * ((i.I.n+i.I.n+1)+(i.I.n+i.I.n+1)+1) + i.I.p + 1 := by
    simp [Value.words,fracWords]
  have hb : (Value.fractions i.I.b).words ≤
      (i.I.n+i.I.p+(i.I.n+i.I.p)+1)+(i.I.n+i.I.p+(i.I.n+i.I.p)+1)+1 := by
    rw [fracWords];split <;> omega
  have h := fracWords i.I.c
  rw [Value.words] at rv
  unfold src
  split <;> simp only [Presentation.input,Value.words,eq,h] <;> omega

def env : Env (Data indexed a) := make N src words

theorem input (E : Env (Data indexed a)) (e : E.src = src) : Act E (fun i ↦ i.I.input) := by
  cases indexed
  · exact Act.arg _ e
  exact (Act.arg _ e).fst

theorem parameters {Ω : Type*} {E : Env Ω} (i : Ω → Data indexed a) (e : E.src = src ∘ i) :
    SP E (fun u ↦ (i u).I.input) ∧ SP E (fun u ↦ .idx (i u).D) := by
  have h := (Run.arg E).congr fun u ↦ congrFun e u
  cases indexed
  · exact ⟨h,(Run.const E a).congr fun u ↦ by
      have eq : (i u).D = a := (i u).sizeBound
      rw [eq]⟩
  exact ⟨h.fst,h.snd⟩

end Data
end GroupOptimization.GroupConstrainedIP.Intervals
