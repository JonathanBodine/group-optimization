import GroupOptimization.Minimization.Seed.Short

namespace GroupOptimization.GroupSFM.Machine.Seed

/-- Move the column labels next to the group table. -/
def reorder : Code :=
  let t := right.comp right
  .pair (right.comp left) (.pair (t.comp left) (.pair left (t.comp right)))

variable {o : Oracle} {x y z w : Value} {N B : ℕ}

theorem reorder_short (hw : (y.pair (z.pair (x.pair w))).words ≤ N)
    (hb : (y.pair (z.pair (x.pair w))).width ≤ B) :
    Short o N B (x.pair (y.pair (z.pair w))) reorder (y.pair (z.pair (x.pair w))) 20 := by
  let u := x.pair (y.pair (z.pair w))
  let v := y.pair (z.pair w)
  simp only [Value.words,Value.width] at hw hb
  have a : Short o N B u left x 1 := by
    apply Short.prim rfl <;> (try simp only [u,Value.words,Value.width]) <;> omega
  have b : Short o N B u right v 1 := by
    apply Short.prim rfl <;> simp only [u,v,Value.words,Value.width] <;> omega
  have c : Short o N B v left y 1 := by
    apply Short.prim rfl <;> (try simp only [v,Value.words,Value.width]) <;> omega
  have d : Short o N B v right (z.pair w) 1 := by
    apply Short.prim rfl <;> simp only [v,Value.words,Value.width] <;> omega
  have g : Short o N B (z.pair w) left z 1 := by
    apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega
  have h : Short o N B (z.pair w) right w 1 := by
    apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega
  have e := b.comp d
  have i := a.pair (e.comp h) (by omega) (by omega) (by omega)
  have j := (e.comp g).pair i (by simp only [Value.words]; omega) (by omega)
    (by simp only [Value.width]; omega)
  have l := (b.comp c).pair j (by simp only [Value.words]; omega) (by omega)
    (by simp only [Value.width]; omega)
  exact l

end GroupOptimization.GroupSFM.Machine.Seed
