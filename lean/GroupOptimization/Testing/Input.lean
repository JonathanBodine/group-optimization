import GroupOptimization.LP.Charge

/-!
# Input registers for recognition

The rectangular array is indexed by rows. We supply its column count
even when it has no rows.
-/

namespace GroupOptimization.Testing

open Polyhedra LP GroupSFM.Machine

structure Integral where
  p : ℕ
  n : ℕ
  A : Mat ℤ p n

namespace Integral

def dim (I : Integral) := I.p + I.n

def input (I : Integral) : Value := .pair (.idx I.n) (.mat (rational I.A))

theorem words : Time dim (fun I ↦ I.input.words) := by
  have hp : Time dim p := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time dim n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have ha := ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  simp only [input,Value.words,Value.mat_words]
  exact ((hn.add (.const 1)).add ha).add (.const 1)

def env : Env Integral :=
  ⟨fun _ ↦ silent,dim,input,fun I B ↦ I.input.width ≤ B,words,
    Small.budget fun _ _ ht ↦ ht⟩

end Integral
end GroupOptimization.Testing
