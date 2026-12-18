import GroupOptimization.Minimization.Seed.Trace

namespace GroupOptimization.GroupSFM.Machine.Seed

def unitCost (N : ℕ) := (8*N+80)^2

theorem positiveCost (N : ℕ) : 1 ≤ unitCost N :=
  Nat.one_le_pow _ _ (by omega)

variable {o : Oracle} {f : Bool} {p q : Code} {x y z : Value} {N B i j : ℕ}

/-- An execution consisting of a bounded number of local instructions.
There are no oracle requests. -/
def Short (o : Oracle) (N B : ℕ) (x : Value) (p : Code) (y : Value) (i : ℕ) :=
  ∃ t, Exec o p x t y ∧ t.time ≤ i * unitCost N ∧ t.bits ≤ B ∧ t.seen = 0

theorem Short.mono (h : Short o N B x p y i) (e : i ≤ j) : Short o N B x p y j := by
  obtain ⟨t, h, ht, hb, hs⟩ := h
  exact ⟨t, h, ht.trans (Nat.mul_le_mul_right _ e), hb, hs⟩

theorem Short.prim {a : Prim} (h : a.eval x = some y) (ht : x.words + y.words + 1 ≤ 8*N+80)
    (hx : x.width ≤ B) (hy : y.width ≤ B) : Short o N B x (.prim a) y 1 :=
  ⟨_, .prim h, by rw [one_mul]; exact Nat.pow_le_pow_left ht _, max_le hx hy, rfl⟩

theorem Short.comp (h : Short o N B x p y i) (k : Short o N B y q z j) :
    Short o N B x (.comp p q) z (i+j+1) := by
  obtain ⟨a, h, ha, ba, sa⟩ := h
  obtain ⟨b, k, hb, bb, sb⟩ := k
  refine ⟨_, .comp h k, ?_, max_le ba bb, by simp [Cost.join, sa, sb]⟩
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  exact Nat.add_le_add (Nat.add_le_add ha hb) (positiveCost N)

theorem Short.pair (h : Short o N B x p y i) (k : Short o N B x q z j)
    (ht : 2*y.words+2*z.words+2 ≤ 8*N+80) (hy : y.width ≤ B) (hz : z.width ≤ B) :
    Short o N B x (.pair p q) (.pair y z) (i+j+2) := by
  obtain ⟨a, h, ha, ba, sa⟩ := h
  obtain ⟨b, k, hb, bb, sb⟩ := k
  refine ⟨_, .pair h k, ?_, max_le (max_le ba bb) (max_le hy hz), by simp [Cost.pair, Cost.join, sa, sb]⟩
  have hh : (Cost.formPair y z).time ≤ unitCost N :=
    Nat.pow_le_pow_left (by simp only [Value.words]; omega) _
  simp only [Cost.pair, Cost.join, Nat.add_mul]
  have := positiveCost N
  omega

@[simp] theorem sw (f : Bool) : (seed f).words ≤ 5 := by cases f <;> decide
@[simp] theorem sb (f : Bool) : (seed f).width ≤ 3 := by cases f <;> decide

private theorem first (hw : x.words ≤ N) (hx : x.width ≤ B) (hb : 3 ≤ B) :
    Short o N B (.pair (seed f) x) left (seed f) 1 := by
  have := sw f
  have := sb f
  apply Short.prim rfl <;> (try simp only [Value.words, Value.width]) <;> omega

private theorem second (hw : x.words ≤ N) (hx : x.width ≤ B) (hb : 3 ≤ B) :
    Short o N B (.pair (seed f) x) right x 1 := by
  have := sw f
  have := sb f
  apply Short.prim rfl <;> (try simp only [Value.words, Value.width]) <;> omega

private theorem twice {a : Prim} (h : Short o N B x p y 3) (e : a.eval (.pair y y) = some z)
    (hw : y.words ≤ 2) (hz : z.words ≤ 2) (hy : y.width ≤ B) (hb : z.width ≤ B) :
    Short o N B x (binary p a) z 10 := by
  have w := h.pair h (by omega) hy hy
  have t := Short.prim (N := N) (o := o) e (by simp only [Value.words]; omega)
    (max_le hy hy) hb
  have u := w.comp t
  exact u

private theorem ordinary {a : Prim} (hw : x.words ≤ N) (hx : x.width ≤ B) (hb : 3 ≤ B)
    (hy : y.words ≤ N) (by' : y.width ≤ B) (he : a.eval x = some y) :
    Short o N B (.pair (seed f) x) (right.comp (.prim a)) y 10 :=
  ((second hw hx hb).comp (.prim he (by omega) hx by')).mono (by decide)

set_option maxHeartbeats 1200000 in
theorem inst_short {a : WithLiterals.Prim} (hw : x.words ≤ N) (hx : x.width ≤ B)
    (hb : 3 ≤ B) (hy : y.words ≤ N) (by' : y.width ≤ B) (ok : Allowed f a)
    (he : a.eval x = some y) :
    Short o N B (.pair (seed f) x) (instruction a) y 10 := by
  have one : Short o N B (.pair (seed f) x) (left.comp left) (.idx 1) 3 := by
    have := sw f
    have t : Short o N B (seed f) left (.idx 1) 1 := by
      apply Short.prim rfl <;> (try simp [Value.words, Value.width]) <;> have := sb f <;> omega
    have u := (first hw hx hb).comp t
    exact u
  have rat : f = true → Short o N B (.pair (seed f) x) (left.comp right) (.rat 1) 3 := by
    rintro rfl
    have t : Short o N B (seed true) right (.rat 1) 1 := by
      apply Short.prim rfl <;> (simp [Value.words, Value.width, seed]) <;> omega
    have u := (first hw hx hb).comp t
    exact u
  cases a
  case arg =>
    simp only [WithLiterals.Prim.eval, Option.some.injEq] at he; subst y
    exact (second hw hx hb).mono (by decide)
  case one => simp only [WithLiterals.Prim.eval, Option.some.injEq] at he; subst y; exact one.mono (by decide)
  case zero | yes | no =>
    simp only [WithLiterals.Prim.eval, Option.some.injEq] at he; subst y
    exact twice one rfl (by decide) (by decide) (Nat.zero_le _) by'
  case oneQ =>
    simp only [WithLiterals.Prim.eval, Option.some.injEq] at he; subst y
    exact (rat (ok.resolve_left fun h ↦ h.2 rfl)).mono (by decide)
  case zeroQ =>
    simp only [WithLiterals.Prim.eval, Option.some.injEq] at he; subst y
    exact twice (rat (ok.resolve_left fun h ↦ h.1 rfl))
      (by simp [Prim.eval]) (by decide) (by decide) hb by'
  case fst =>
    apply ordinary (a := .fst) hw hx hb hy by'
    have eq : Prim.eval .fst x = WithLiterals.Prim.eval .fst x := by
      cases x <;> rfl
    exact eq.trans he
  case snd =>
    apply ordinary (a := .snd) hw hx hb hy by'
    have eq : Prim.eval .snd x = WithLiterals.Prim.eval .snd x := by
      cases x <;> rfl
    exact eq.trans he
  case len =>
    apply ordinary (a := .len) hw hx hb hy by'
    have eq : Prim.eval .len x = WithLiterals.Prim.eval .len x := by
      cases x <;> rfl
    exact eq.trans he
  case get =>
    apply ordinary (a := .get) hw hx hb hy by'
    have eq : Prim.eval .get x = WithLiterals.Prim.eval .get x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case not =>
    apply ordinary (a := .not) hw hx hb hy by'
    have eq : Prim.eval .not x = WithLiterals.Prim.eval .not x := by
      cases x <;> rfl
    exact eq.trans he
  case and =>
    apply ordinary (a := .and) hw hx hb hy by'
    have eq : Prim.eval .and x = WithLiterals.Prim.eval .and x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case or =>
    apply ordinary (a := .or) hw hx hb hy by'
    have eq : Prim.eval .or x = WithLiterals.Prim.eval .or x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case add =>
    apply ordinary (a := .add) hw hx hb hy by'
    have eq : Prim.eval .add x = WithLiterals.Prim.eval .add x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case sub =>
    apply ordinary (a := .sub) hw hx hb hy by'
    have eq : Prim.eval .sub x = WithLiterals.Prim.eval .sub x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case mul =>
    apply ordinary (a := .mul) hw hx hb hy by'
    have eq : Prim.eval .mul x = WithLiterals.Prim.eval .mul x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case lt =>
    apply ordinary (a := .lt) hw hx hb hy by'
    have eq : Prim.eval .lt x = WithLiterals.Prim.eval .lt x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case eq =>
    apply ordinary (a := .eq) hw hx hb hy by'
    have eq : Prim.eval .eq x = WithLiterals.Prim.eval .eq x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case addQ =>
    apply ordinary (a := .addQ) hw hx hb hy by'
    have eq : Prim.eval .addQ x = WithLiterals.Prim.eval .addQ x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case subQ =>
    apply ordinary (a := .subQ) hw hx hb hy by'
    have eq : Prim.eval .subQ x = WithLiterals.Prim.eval .subQ x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case mulQ =>
    apply ordinary (a := .mulQ) hw hx hb hy by'
    have eq : Prim.eval .mulQ x = WithLiterals.Prim.eval .mulQ x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case divQ =>
    apply ordinary (a := .divQ) hw hx hb hy by'
    have eq : Prim.eval .divQ x = WithLiterals.Prim.eval .divQ x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he
  case leQ =>
    apply ordinary (a := .leQ) hw hx hb hy by'
    have eq : Prim.eval .leQ x = WithLiterals.Prim.eval .leQ x := by
      cases x <;> try rfl
      rename_i a b
      cases a <;> cases b <;> rfl
    exact eq.trans he

theorem move_short (hw : (Value.pair x y).words ≤ N) (hx : (Value.pair x y).width ≤ B)
    (hb : 3 ≤ B) :
    Short o N B (.pair (.pair (seed f) x) y) move (.pair (seed f) (.pair x y)) 11 := by
  have := sw f
  have := sb f
  simp only [Value.words, Value.width] at hw hx
  have h : Short o N B (.pair (.pair (seed f) x) y) left (.pair (seed f) x) 1 := by
    apply Short.prim rfl <;> (simp only [Value.words, Value.width]) <;> omega
  have a : Short o N B (.pair (seed f) x) left (seed f) 1 := first (by omega) (by omega) hb
  have b : Short o N B (.pair (seed f) x) right x 1 := second (by omega) (by omega) hb
  have c : Short o N B (.pair (.pair (seed f) x) y) right y 1 := by
    apply Short.prim rfl <;> (try simp only [Value.words, Value.width]) <;> omega
  have t := (h.comp b).pair c (by omega) (by omega) (by omega)
  have u := (h.comp a).pair t (by simp only [Value.words]; omega) (by omega)
    (by simp only [Value.width]; omega)
  exact u

theorem restart_short (hw : x.words ≤ N) (hx : x.width ≤ B) (hb : 3 ≤ B) :
    Short o N B (.pair (seed false) (.pair (.rat 1) x))
      (.pair (.pair (left.comp left) (right.comp left)) (right.comp right))
      (.pair (seed true) x) 13 := by
  have a : Short o N B (.pair (seed false) (.pair (.rat 1) x)) left (seed false) 1 := by
    apply Short.prim rfl <;> (simp [Value.words, Value.width, seed]) <;> omega
  have b : Short o N B (.pair (seed false) (.pair (.rat 1) x)) right (.pair (.rat 1) x) 1 := by
    apply Short.prim rfl <;> (simp [Value.words, Value.width, seed]) <;> omega
  have c : Short o N B (seed false) left (.idx 1) 1 := by
    apply Short.prim rfl <;> (simp [Value.words, Value.width, seed])
  have d : Short o N B (.pair (.rat 1) x) left (.rat 1) 1 := by
    apply Short.prim rfl <;> (simp [Value.words, Value.width]) <;> omega
  have e : Short o N B (.pair (.rat 1) x) right x 1 := by
    apply Short.prim rfl <;> (try simp [Value.words, Value.width]) <;> omega
  have t := (a.comp c).pair (b.comp d) (by simp [Value.words]) (Nat.zero_le _) hb
  have u := t.pair (b.comp e) (by simp only [Value.words]; omega) ((sb true).trans hb) hx
  exact u

end GroupOptimization.GroupSFM.Machine.Seed
