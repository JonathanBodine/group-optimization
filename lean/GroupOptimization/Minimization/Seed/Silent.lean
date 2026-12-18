import GroupOptimization.Minimization.Resources

namespace GroupOptimization.GroupSFM.Machine.Seed

variable {n : ℕ} {x y : Value} {a : Cost} {p : Code}
    {c : Value → Cost → Value → Prop}

def QuietRun (c : Value → Cost → Value → Prop) (p : Code) (x : Value) (t : Cost) (y : Value) :=
  ∀ post, post t y → WithRequests c p x post

private theorem tab {v : Fin n → Value} {t : Fin n → Cost}
    (body : ∀ i : Fin n, QuietRun c p (.pair x (.idx i.val)) (t i) (v i))
    (post : (Fin n → Cost) → (Fin n → Value) → Prop) (out : post t v) :
    tabRuns (WithRequests c p) x n post := by
  induction n with
  | zero =>
    rw [tabRuns]
    rwa [show t = Fin.elim0 from funext fun i ↦ i.elim0,
      show v = Fin.elim0 from funext fun i ↦ i.elim0] at out
  | succ n ih =>
    rw [tabRuns]
    apply ih (v := Fin.init (α := fun _ ↦ Value) v) (t := Fin.init (α := fun _ ↦ Cost) t)
      (fun i ↦ body i.castSucc)
    apply body (Fin.last n)
    rwa [Fin.snoc_init_self (α := fun _ ↦ Value) v, Fin.snoc_init_self (α := fun _ ↦ Cost) t]

private theorem loop {v : ℕ → Value} {t : Fin n → Cost}
    (body : ∀ i : Fin n, QuietRun c p (.pair x (.pair (.idx i.val) (v i.val)))
      (t i) (v (i.val+1)))
    (post : (Fin n → Cost) → Value → Prop) (out : post t (v n)) :
    loopRuns (WithRequests c p) x (v 0) n post := by
  induction n with
  | zero =>
    rw [loopRuns]
    rwa [show t = Fin.elim0 from funext fun i ↦ i.elim0] at out
  | succ n ih =>
    rw [loopRuns]
    apply ih (t := Fin.init (α := fun _ ↦ Cost) t) (fun i ↦ body i.castSucc)
    apply body (Fin.last n)
    rwa [Fin.snoc_init_self (α := fun _ ↦ Cost) t]

theorem quiet (h : Exec silent p x a y) : QuietRun c p x a y := by
  induction h with
  | prim he => exact fun _ h ↦ ⟨_,_,.prim he,h⟩
  | ask h => exact False.elim h
  | pair _ _ ih jh => exact fun _ h ↦ ih _ (jh _ h)
  | comp _ _ ih jh => exact fun _ h ↦ ih _ (jh _ h)
  | branchT _ _ ih jh | branchF _ _ ih jh =>
    intro post h
    rw [WithRequests,RunSpec.branch]
    apply ih
    exact jh _ h
  | tab _ _ ih jh =>
    intro post h
    rw [WithRequests,RunSpec.tab]
    apply ih
    exact tab jh _ h
  | @loop _ _ _ _ _ _ _ _ v _ _ _ ih jh kh =>
    intro post h
    rw [WithRequests,RunSpec.loop]
    apply ih
    apply jh
    exact loop (v := v) kh _ h

theorem noQueries (h : Exec silent p x a y) : a.silent := by
  induction h with
  | prim => exact ⟨rfl,rfl⟩
  | ask h => exact False.elim h
  | pair _ _ h k => exact h.join k
  | comp _ _ h k | branchT _ _ h k | branchF _ _ h k => exact h.join k
  | tab _ _ h k => exact h.join (Cost.silent.many k)
  | loop _ _ _ h k l => exact h.join (k.join (Cost.silent.many l))

end GroupOptimization.GroupSFM.Machine.Seed
