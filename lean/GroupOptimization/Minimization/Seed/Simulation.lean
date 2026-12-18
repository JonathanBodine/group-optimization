import GroupOptimization.Minimization.Seed.Short

namespace GroupOptimization.GroupSFM.Machine.Seed

variable {o : Oracle} {f : Bool} {p q : Code} {x y z : Value} {N B : ℕ} {a b : Cost}

/-- A uniform charge per step, reserving enough for the movement
of parameters at the start of each iteration. -/
def factor (N : ℕ) := 64 * unitCost N

def Sim (o : Oracle) (N B : ℕ) (p : Code) (x : Value) (a : Cost) (y : Value) :=
  ∃ t, Exec o p x t y ∧ t.time + 16 * unitCost N ≤ a.time * factor N ∧
    t.bits ≤ B ∧ t.seen = a.seen

private theorem block {n : ℕ} {t : Fin n → Value} {v : Fin n → Value} {c : Fin n → Cost}
    (hb : 3 ≤ B)
    (h : ∀ i, Sim o N B p (.pair (seed f) (.pair x (v i))) (c i) (t i))
    (hw : ∀ i, (Value.pair x (v i)).words ≤ N)
    (hx : ∀ i, (Value.pair x (v i)).width ≤ B) :
    ∃ b : Fin n → Cost, (∀ i, Exec o (.comp move p) (.pair (.pair (seed f) x) (v i)) (b i) (t i)) ∧
      (Cost.many b).time ≤ (Cost.many c).time * factor N ∧
      (Cost.many b).bits ≤ B ∧ (Cost.many b).seen = (Cost.many c).seen := by
  have aux (i) : ∃ b, Exec o (.comp move p) (.pair (.pair (seed f) x) (v i)) b (t i) ∧
      b.time ≤ (c i).time * factor N ∧ b.bits ≤ B ∧ b.seen = (c i).seen := by
    obtain ⟨d, hd, dt, db, ds⟩ := move_short (o := o) (f := f) (hw i) (hx i) hb
    obtain ⟨a, ha, at', ab, as'⟩ := h i
    have := positiveCost N
    exact ⟨_, .comp hd ha, by simp only [Cost.join]; omega, max_le db ab,
      by simp [Cost.join, ds, as']⟩
  choose b he ht hb' hs using aux
  refine ⟨b, he, ?_, Finset.sup_le (s := Finset.univ) (fun i _ ↦ hb' i), ?_⟩
  · simp only [Cost.many, Nat.add_mul, Finset.sum_mul]
    apply Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ht i)
    exact Nat.le_mul_of_pos_right _ (by unfold factor; have := positiveCost N; omega)
  · simp only [Cost.many, hs]

private theorem square (h : x.words ≤ N) (k : y.words ≤ N) :
    (Cost.formPair x y).time ≤ unitCost N :=
  Nat.pow_le_pow_left (by simp only [Value.words]; omega) _

private theorem aux {a b c d : ℕ} (h : a + 16*unitCost N ≤ c * factor N)
    (k : b + 16*unitCost N ≤ d * factor N) :
    a + b + 1 + 2*unitCost N + 16*unitCost N ≤ (c+d+1) * factor N := by
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  have : 1 ≤ factor N := by unfold factor; have := positiveCost N; omega
  omega

theorem Trace.simulate (h : Trace o f p x a y) (hb : 3 ≤ B) (ht : a.time ≤ N) (hk : a.bits ≤ B) :
    Sim o N B p (.pair (seed f) x) a y := by
  have hp := positiveCost N
  have hfac : 1 ≤ factor N := by unfold factor; omega
  induction h with
  | @prim f p x y ok he =>
    have sz := (Trace.prim (o := o) ok he).sized
    obtain ⟨t, e, ht', hk', hs⟩ := inst_short (o := o) (sz.2.1.trans ht) (sz.2.2.1.trans hk)
      hb (sz.2.2.2.1.trans ht) (sz.2.2.2.2.trans hk) ok he
    refine ⟨t, e, ?_, hk', hs⟩
    have pos : 0 < (Cost.step x y).time := by simp [Cost.step]
    exact le_trans (show _ ≤ factor N from by unfold factor; omega)
      (Nat.le_mul_of_pos_left _ pos)
  | @ask f A x l hx =>
    have sz := (Trace.ask (o := o) (f := f) l hx).sized
    have u := sw f
    have v := sb f
    have s : Short o N B (.pair (seed f) x) right x 1 := by
      apply Short.prim rfl <;> (try simp only [Value.width, Value.words]) <;> omega
    obtain ⟨t, e, ht', hk', hs⟩ := s
    refine ⟨_, .comp e (.ask l hx), ?_, max_le hk' hk, by simp [Cost.join, hs]⟩
    let c := Cost.query x (o.reply A)
    have cp : 0 < c.time := by simp [c, Cost.query, Cost.answer, Cost.step]
    have hm := Nat.mul_le_mul_left c.time (show 1 ≤ factor N from hfac)
    have hh : factor N - 1 ≤ c.time * (factor N - 1) := Nat.le_mul_of_pos_left _ cp
    rw [Nat.mul_sub, Nat.mul_one] at hh
    change t.time + c.time + 1 + 16 * unitCost N ≤ c.time * factor N
    rw [Nat.mul_one] at hm
    rw [one_mul] at ht'
    unfold factor at *
    omega
  | @pair f p q x a b y z h k ih jh =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    obtain ⟨e, he, et, eb, es⟩ := jh (by omega) (by omega)
    have u := h.sized
    have v := k.sized
    have hh := square (N := N) (x := y) (y := z) (by omega) (by omega)
    have hh' := aux dt et
    exact ⟨_, .pair hd he, by simp only [Cost.pair, Cost.join]; omega,
      max_le (max_le db eb) (max_le (by exact u.2.2.2.2.trans ((le_max_left _ _).trans hk))
        (v.2.2.2.2.trans ((le_max_right _ _).trans hk))), by simp [Cost.pair, Cost.join, ds, es]⟩
  | @comp f p q x a b y z h k ih jh =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    obtain ⟨e, he, et, eb, es⟩ := jh (by omega) (by omega)
    have u := h.sized
    have v := sw f
    have w := sb f
    have short : Short o N B (.pair (seed f) x) left (seed f) 1 := by
      apply Short.prim rfl <;> (try simp only [Value.width, Value.words]) <;> omega
    obtain ⟨c, hc, ct, cb, cs⟩ := short
    have hh : (Cost.formPair (seed f) y).time ≤ unitCost N :=
      Nat.pow_le_pow_left (by simp only [Value.words]; omega) _
    have hh' := aux dt et
    have bw : (Cost.formPair (seed f) y).bits ≤ B :=
      max_le (w.trans hb) (u.2.2.2.2.trans ((le_max_left _ _).trans hk))
    refine ⟨_, .comp (.pair hc hd) he, ?_, max_le (max_le (max_le cb db) bw) eb,
      by simp [Cost.pair, Cost.join, cs, ds, es]⟩
    simp only [Cost.pair, Cost.join]
    rw [one_mul] at ct
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    omega
  | branchT h k ih jh | branchF h k ih jh =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    obtain ⟨e, he, et, eb, es⟩ := jh (by omega) (by omega)
    have hh := aux dt et
    first
    | exact ⟨_, .branchT hd he, by simp only [Cost.join]; omega, max_le db eb,
        by simp [Cost.join, ds, es]⟩
    | exact ⟨_, .branchF hd he, by simp only [Cost.join]; omega, max_le db eb,
        by simp [Cost.join, ds, es]⟩
  | @tab f p q x a n b y h k ih jh =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    have each (i : Fin n) : (b i).time ≤ N ∧ (b i).bits ≤ B := by
      have := Cost.many_le (a := b) i
      omega
    obtain ⟨e, he, et, eb, es⟩ := block (v := fun i : Fin n ↦ .idx i.val) hb
      (fun i ↦ jh i (each i).1 (each i).2)
      (fun i ↦ (k i).sized.2.1.trans (each i).1)
      (fun i ↦ (k i).sized.2.2.1.trans (each i).2)
    refine ⟨_, .tab hd he, ?_, max_le db eb, by simp only [Cost.join, ds, es]⟩
    simp only [Cost.join, Nat.add_mul, one_mul]
    omega
  | @loop f p q r x a b n c y h k l ih jh kh =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    obtain ⟨e, he, et, eb, es⟩ := jh (by omega) (by omega)
    have each (i : Fin n) : (c i).time ≤ N ∧ (c i).bits ≤ B := by
      have := Cost.many_le (a := c) i
      omega
    obtain ⟨m, hm, mt, mb, ms⟩ := block (v := fun i : Fin n ↦ .pair (.idx i.val) (y i.val)) hb
      (fun i ↦ kh i (each i).1 (each i).2)
      (fun i ↦ (l i).sized.2.1.trans (each i).1)
      (fun i ↦ (l i).sized.2.2.1.trans (each i).2)
    refine ⟨_, .loop (y := y) hd he hm, ?_, max_le db (max_le eb mb),
      by simp only [Cost.join, ds, es, ms]⟩
    simp only [Cost.join, Nat.add_mul, one_mul]
    omega
  | @start p x a y h ih =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    have := h.sized
    obtain ⟨e, he, et, eb, es⟩ := restart_short (x := x) (o := o) (N := N)
      (by omega) (by omega) hb
    refine ⟨_, .comp he hd, ?_, max_le eb db, by simp [Cost.join, Cost.step, ds, es]⟩
    simp only [Cost.join, Nat.add_mul, one_mul]
    unfold factor at *
    omega

end GroupOptimization.GroupSFM.Machine.Seed
