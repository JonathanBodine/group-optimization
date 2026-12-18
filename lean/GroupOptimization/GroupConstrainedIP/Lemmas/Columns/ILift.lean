import GroupOptimization.Minimization.Seed.Simulation
import GroupOptimization.RAM.IntegerControl

namespace GroupOptimization.GroupSFM.Machine.Seed.Integral

variable {p q : ICode} {x y z : Value} {N B : ℕ} {a b : Cost}

def encode : WithLiterals.ICode → ICode
  | .rational p => .rational (compile p)
  | .divide => .comp (.rational right) .divide
  | .pair p q => .pair (encode p) (encode q)
  | .comp p q => .comp (.pair (.rational left) (encode p)) (encode q)
  | .branch p q r => .branch (encode p) (encode q) (encode r)
  | .tab p q => .tab (encode p) (.comp (.rational move) (encode q))
  | .loop p q r => .loop (encode p) (encode q) (.comp (.rational move) (encode r))

def Sim (N B : ℕ) (p : ICode) (x : Value) (a : Cost) (y : Value) :=
  ∃ t, IExec p x t y ∧ t.time + 16 * unitCost N ≤ a.time * factor N ∧
    t.bits ≤ B ∧ t.seen = a.seen

private theorem block {n : ℕ} {t : Fin n → Value} {v : Fin n → Value} {c : Fin n → Cost}
    (hb : 3 ≤ B)
    (h : ∀ i, Sim N B p (.pair (seed true) (.pair x (v i))) (c i) (t i))
    (hw : ∀ i, (Value.pair x (v i)).words ≤ N)
    (hx : ∀ i, (Value.pair x (v i)).width ≤ B) :
    ∃ b : Fin n → Cost, (∀ i, IExec (.comp (.rational move) p) (.pair (.pair (seed true) x) (v i)) (b i) (t i)) ∧
      (Cost.many b).time ≤ (Cost.many c).time * factor N ∧
      (Cost.many b).bits ≤ B ∧ (Cost.many b).seen = (Cost.many c).seen := by
  have aux (i) : ∃ b, IExec (.comp (.rational move) p) (.pair (.pair (seed true) x) (v i)) b (t i) ∧
      b.time ≤ (c i).time * factor N ∧ b.bits ≤ B ∧ b.seen = (c i).seen := by
    obtain ⟨d, hd, dt, db, ds⟩ := move_short (o := silent) (f := true) (hw i) (hx i) hb
    obtain ⟨a, ha, at', ab, as'⟩ := h i
    have := positiveCost N
    exact ⟨_, .comp (.rational hd) ha, by simp only [Cost.join]; omega, max_le db ab,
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

theorem simulate {p : WithLiterals.ICode} (h : WithLiterals.IExec p x a y) (hb : 3 ≤ B)
    (ht : a.time ≤ N) (hk : a.bits ≤ B) :
    Sim N B (encode p) (.pair (seed true) x) a y := by
  have hp := positiveCost N
  have hfac : 1 ≤ factor N := by unfold factor; omega
  induction h with
  | rational h =>
    obtain ⟨t,ht,tt,tb,ts⟩ := (translated h).simulate hb ht hk
    exact ⟨_,.rational ht,tt,tb,ts⟩
  | @divide a b x y h hx hy =>
    have sz := (WithLiterals.IExec.divide h hx hy).sized
    have u := sw true
    have v := sb true
    have s : Short silent N B (.pair (seed true) x) right x 1 := by
      apply Short.prim rfl <;> (try simp only [Value.width, Value.words]) <;> omega
    obtain ⟨t, e, ht', hk', hs⟩ := s
    refine ⟨_, .comp (.rational e) (.divide h hx hy), ?_, max_le hk' hk, by simp [Cost.join, hs]⟩
    let c := Cost.step x y
    have cp : 0 < c.time := by simp [c, Cost.step]
    have hh : factor N - 1 ≤ c.time * (factor N - 1) := Nat.le_mul_of_pos_left _ cp
    rw [Nat.mul_sub, Nat.mul_one] at hh
    change t.time + c.time + 1 + 16 * unitCost N ≤ c.time * factor N
    rw [one_mul] at ht'
    unfold factor at *
    omega
  | @pair p q x a b y z h k ih jh =>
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
  | @comp p q x a b y z h k ih jh =>
    simp only [Cost.join] at ht hk
    obtain ⟨d, hd, dt, db, ds⟩ := ih (by omega) (by omega)
    obtain ⟨e, he, et, eb, es⟩ := jh (by omega) (by omega)
    have u := h.sized
    have v := sw true
    have w := sb true
    have short : Short silent N B (.pair (seed true) x) left (seed true) 1 := by
      apply Short.prim rfl <;> (try simp only [Value.width, Value.words]) <;> omega
    obtain ⟨c, hc, ct, cb, cs⟩ := short
    have hh : (Cost.formPair (seed true) y).time ≤ unitCost N :=
      Nat.pow_le_pow_left (by simp only [Value.words]; omega) _
    have hh' := aux dt et
    have bw : (Cost.formPair (seed true) y).bits ≤ B :=
      max_le (w.trans hb) (u.2.2.2.2.trans ((le_max_left _ _).trans hk))
    refine ⟨_, .comp (.pair (.rational hc) hd) he, ?_, max_le (max_le (max_le cb db) bw) eb,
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
  | @tab p q x a n b y h k ih jh =>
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
  | @loop p q r x a b n c y h k l ih jh kh =>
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

end GroupOptimization.GroupSFM.Machine.Seed.Integral
