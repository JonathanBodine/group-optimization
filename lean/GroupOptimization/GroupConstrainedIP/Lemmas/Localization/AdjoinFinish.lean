import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinEmit

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Localization
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n D : ℕ} {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ}

structure Task where
  p : ℕ
  n : ℕ
  D : ℕ
  L : Labelling.{0} n
  F : Mat ℤ p n
  a : Vec ℤ p
  b : Vec ℤ p
  c : Fractions n
  ct : Fractions 1
  g : L.G
  l : Option ℤ
  u : Option ℤ
  bound : RankMinors F D

namespace Task
def N (I : Task) := I.p + I.n + I.L.m + I.D
def src (I : Task) := localizationInput I.L I.F I.a I.b I.D I.c I.ct I.g I.l I.u

theorem words : Time N (fun I ↦ I.src.words) := by
  have hp : Time N p := Small.base.mono fun I ↦ by unfold N; omega
  have hn : Time N n := Small.base.mono fun I ↦ by unfold N; omega
  have hm : Time N (fun I ↦ I.L.m) := Small.base.mono fun I ↦ by unfold N; omega
  have hd : Time N D := Small.base.mono fun I ↦ by unfold N; omega
  have v := (hp.add hp).add (.const 1)
  have w := (hn.add hn).add (.const 1)
  have mat := ((hp.mul w).add hp).add (.const 1)
  have ends := ((hp.mul (.const 3)).add hp).add (.const 1)
  have pair := fun {x y : Task → ℕ} (a : Time N x) (b : Time N y) ↦
    (a.add b).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  have row := pair lab (pair mat (pair ends (pair ends (pair w w))))
  have more := pair (hd.add (.const 1)) (pair v (pair (.const 7) (pair hm (.const 7))))
  refine (pair row more).mono fun I ↦ ?_
  have ma : (Value.integerMatrix I.F).words = I.p * (I.n + I.n + 1) + I.p + 1 :=
    Value.mat_words (overQ I.F)
  have eq (m : ℕ) (f : Fin m → Option ℤ) : (Value.ends f).words = m * 3 + m + 1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have cell : (Value.groupIndex I.L.e I.g).words ≤ I.L.m := (I.L.e.symm I.g).isLt
  have labelling := labelWords I.L
  simp only [src,localizationInput,rowInput,Value.fractions,Value.integerVector,Value.words,ma,
    eq,Value.rats_words,Value.endpoint]
  omega

def env := make N src words

end Task

end GroupOptimization.GroupConstrainedIP.Localization
