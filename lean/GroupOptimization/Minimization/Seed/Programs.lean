import GroupOptimization.Minimization.Seed.Trace

namespace GroupOptimization.GroupSFM.Machine.Seed

variable {Ω Ω' Ω'' : Type*}

/-- One fixed program, successful executions on every input and polynomial bounds on time
and register width. P must hold for every admissible allowance after the computation. -/
def Run (E : Env Ω) (x : Ω → Value) (P : Ω → ℕ → Prop) : Prop :=
  ∃ p a, (∀ u, Trace (E.oracle u) false p (E.src u) (a u) (x u)) ∧ Fit E a ∧
    ∀ u B, E.after a u B → P u B

abbrev SP (E : Env Ω) (x : Ω → Value) := Run E x (fun _ _ ↦ True)

/-- Reuse an existing program after introducing variables, restricting the input domain
or extending the precondition. Computing the old source is itself a charged program. -/
structure Lift (D : Env Ω') (E : Env Ω) (π : Ω' → Ω) : Prop where
  oracle : ∀ u, D.oracle u = E.oracle (π u)
  dim : D.N = fun u ↦ E.N (π u)
  pre : ∀ u B, D.pre u B → E.pre (π u) B
  src : SP D (fun u ↦ E.src (π u))

variable {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
variable {a b : Ω → Cost} {x y : Ω → Value} {P Q : Ω → ℕ → Prop}

namespace Run

theorem congr (h : Run E x P) (he : ∀ u, x u = y u) : Run E y P := by
  rw [← funext he]
  exact h

theorem weaken (h : Run E x P) (h' : ∀ u B, P u B → Q u B) : Run E x Q := by
  obtain ⟨p, a, he, ha, hp⟩ := h
  exact ⟨p, a, he, ha, fun u B t ↦ h' u B (hp u B t)⟩

theorem forget (h : Run E x P) : SP E x :=
  h.weaken fun _ _ _ ↦ trivial

theorem words (h : Run E x P) : Time E.N (fun u ↦ (x u).words) := by
  obtain ⟨p, a, he, ha, _⟩ := h
  exact ha.time.mono fun u ↦ (he u).sized.2.2.2.1

theorem width (h : Run E x P) : ∃ d : ℕ, Run E x
    (fun u B ↦ P u B ∧ (x u).width ≤ (E.N u + B + 2)^d) := by
  obtain ⟨p, a, he, ha, hp⟩ := h
  obtain ⟨d, hd⟩ := ha.bits
  exact ⟨d, p, a, he, ha, fun u B t ↦
    ⟨hp u B t, (he u).sized.2.2.2.2.trans (hd u B t)⟩⟩

theorem arg (E : Env Ω) : SP E E.src := by
  refine ⟨instruction .arg, fun u ↦ .step (E.src u) (E.src u), fun _ ↦ .prim (by left; constructor <;> intro h <;> cases h) rfl,
    ⟨((E.words.add E.words).add (.const 1)).pow 2, ?_⟩, fun _ _ _ ↦ trivial⟩
  exact (E.width.max E.width).restrict fun _ _ h ↦ h.1

theorem pair (h : Run E x P) (k : Run E y Q) :
    Run E (fun u ↦ .pair (x u) (y u)) (fun u B ↦ P u B ∧ Q u B) := by
  obtain ⟨p, a, he, ha, hp⟩ := h
  obtain ⟨q, b, hf, hb, hq⟩ := k
  exact ⟨.pair p q, _, fun u ↦ .pair (he u) (hf u), ha.join hb, fun u B t ↦
    ⟨hp u B ⟨t.1, (le_max_left _ _).trans t.2⟩, hq u B ⟨t.1, (le_max_right _ _).trans t.2⟩⟩⟩

theorem both (h : Run E x P) (k : Run E y Q) : SP E (fun u ↦ .pair (x u) (y u)) :=
  (h.pair k).forget

theorem pull (h : Run E x P) (l : Lift D E π) :
    Run D (fun u ↦ x (π u)) (fun u ↦ P (π u)) := by
  obtain ⟨p, a, he, ha, hp⟩ := h
  obtain ⟨q, b, hf, hb, _⟩ := l.src
  refine ⟨seq q p, fun u ↦ (b u).join (a (π u)), fun u ↦ .comp (hf u) ?_, ?_, ?_⟩
  · rw [l.oracle]; exact he (π u)
  · have ht := ha.time.pull π
    have hw := ha.bits.pull π
    rw [← l.dim] at ht hw
    refine ⟨(hb.time.add ht).add (.const 1), Small.max ?_ ?_⟩
    · exact hb.bits.restrict fun u B t ↦ ⟨t.1, (le_max_left _ _).trans t.2⟩
    · exact hw.restrict fun u B t ↦ ⟨l.pre u B t.1, (le_max_right _ _).trans t.2⟩
  · exact fun u B t ↦ hp (π u) B ⟨l.pre u B t.1, (le_max_right _ _).trans t.2⟩

end Run

theorem Lift.refl (E : Env Ω) : Lift E E id :=
  ⟨fun _ ↦ rfl, rfl, fun _ _ h ↦ h, Run.arg E⟩

theorem Lift.trans {F : Env Ω''} {σ : Ω'' → Ω'} (h : Lift F D σ) (l : Lift D E π) :
    Lift F E (fun u ↦ π (σ u)) := by
  refine ⟨fun u ↦ (h.oracle u).trans (l.oracle (σ u)), ?_,
    fun u B t ↦ l.pre _ _ (h.pre u B t), l.src.pull h⟩
  rw [h.dim, l.dim]

open GroupOptimization.RationalTape

namespace Run

variable {Ω : Type*} {E : Env Ω} {P Q : Ω → ℕ → Prop} {x y : Ω → Value}

theorem inst (h : Run E x P) (p : WithLiterals.Prim) (ok : Allowed false p) (he : ∀ u, p.eval (x u) = some (y u)) :
    Run E y P := by
  have wx := h.words
  have wy := ((wx.add (.const 2)).pow 2).mono (x := fun u ↦ (y u).words)
    fun u ↦ (WithLiterals.Prim.bound (he u)).1
  obtain ⟨q, a, hf, ha, hp⟩ := h
  have bx := ha.bits.mono (x := fun u ↦ (x u).width) fun u ↦ (hf u).sized.2.2.2.2
  have by' := ((Small.const 4).mul (bx.add (.const 1))).mono (x := fun u ↦ (y u).width)
    fun u ↦ (WithLiterals.Prim.bound (he u)).2
  refine ⟨seq q (instruction p), fun u ↦ (a u).join (.step (x u) (y u)),
    fun u ↦ .comp (hf u) (.prim ok (he u)),
    ⟨(ha.time.add (((wx.add wy).add (.const 1)).pow 2)).add (.const 1), ?_⟩, ?_⟩
  · exact (ha.bits.max (bx.max by')).restrict fun _ _ t ↦ ⟨t.1, (le_max_left _ _).trans t.2⟩
  · exact fun u B t ↦ hp u B ⟨t.1, (le_max_left _ _).trans t.2⟩

theorem fst (h : Run E (fun u ↦ .pair (x u) (y u)) P) : Run E x P :=
  h.inst .fst (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem snd (h : Run E (fun u ↦ .pair (x u) (y u)) P) : Run E y P :=
  h.inst .snd (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

variable {n m : Ω → ℕ} {f : ∀ u, Fin (n u) → Value}

theorem len (h : Run E (fun u ↦ .vec (n u) (f u)) P) :
    Run E (fun u ↦ .idx (n u)) P :=
  h.inst .len (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem get (h : Run E (fun u ↦ .vec (n u) (f u)) P) {i : ∀ u, Fin (n u)}
    (hi : Run E (fun u ↦ .idx (i u).val) Q) : SP E (fun u ↦ f u (i u)) :=
  (h.both hi).inst .get (by left; constructor <;> intro h <;> cases h) fun u ↦ by simp only [WithLiterals.Prim.eval, dite_eq_left (i u).isLt]

theorem idx_time (h : Run E (fun u ↦ .idx (n u)) P) : Time E.N n :=
  h.words.mono fun u ↦ by simp only [Value.words]; omega

theorem zero (E : Env Ω) : SP E (fun _ ↦ .idx 0) := (arg E).inst .zero (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem one (E : Env Ω) : SP E (fun _ ↦ .idx 1) := (arg E).inst .one (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem add (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .idx (n u + m u)) :=
  (h.both k).inst .add (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem sub (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .idx (n u - m u)) :=
  (h.both k).inst .sub (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem mul (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .idx (n u * m u)) :=
  (h.both k).inst .mul (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem lt (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .bit (decide (n u < m u))) :=
  (h.both k).inst .lt (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem eq (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .bit (decide (n u = m u))) :=
  (h.both k).inst .eq (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem const (E : Env Ω) (k : ℕ) : SP E (fun _ ↦ .idx k) := by
  induction k with
  | zero => exact zero E
  | succ k ih => exact ih.add (one E)

variable {a b : Ω → Bool}

theorem yes (E : Env Ω) : SP E (fun _ ↦ .bit true) := (arg E).inst .yes (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem no (E : Env Ω) : SP E (fun _ ↦ .bit false) := (arg E).inst .no (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem not (h : Run E (fun u ↦ .bit (a u)) P) : Run E (fun u ↦ .bit (!a u)) P :=
  h.inst .not (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem and (h : Run E (fun u ↦ .bit (a u)) P) (k : Run E (fun u ↦ .bit (b u)) Q) :
    SP E (fun u ↦ .bit (a u && b u)) :=
  (h.both k).inst .and (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem or (h : Run E (fun u ↦ .bit (a u)) P) (k : Run E (fun u ↦ .bit (b u)) Q) :
    SP E (fun u ↦ .bit (a u || b u)) :=
  (h.both k).inst .or (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

variable {r s : Ω → ℚ}

theorem addQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .rat (r u + s u)) :=
  (h.both k).inst .addQ (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem subQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .rat (r u - s u)) :=
  (h.both k).inst .subQ (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

theorem divQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q)
    (hn : ∀ u, s u ≠ 0) : SP E (fun u ↦ .rat (r u / s u)) :=
  (h.both k).inst .divQ (by left; constructor <;> intro h <;> cases h) fun u ↦ by simp only [WithLiterals.Prim.eval, ite_eq_right (hn u)]

theorem leQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .bit (decide (r u ≤ s u))) :=
  (h.both k).inst .leQ (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl

/-- The sole way for a program to acquire new numerical input. Legality is proved
for every instance, even when the branch deciding legality is data dependent. -/
theorem ask {A : ∀ u, Finset (Fin (n u))} (h : Run E (fun u ↦ .mask (A u)) P)
    {d : ∀ u, Finset (Fin (n u)) → Prop} {f : ∀ u, Finset (Fin (n u)) → ℚ}
    (ho : ∀ u, E.oracle u = ⟨n u, d u, f u⟩) (hd : ∀ u, d u (A u)) :
    Run E (fun u ↦ .rat (f u (A u))) (fun u B ↦ ratSize (f u (A u)) ≤ B) := by
  have ht := (h.words.add (.const 2)).pow 2
  obtain ⟨p, a, he, ha, _⟩ := h
  have hw := ha.bits.mono (x := fun u ↦ (Value.mask (A u)).width)
    fun u ↦ (he u).sized.2.2.2.2
  refine ⟨seq p (right.comp .ask), fun u ↦ (a u).join (.query (.mask (A u)) (f u (A u))),
    fun u ↦ .comp (he u) ?_, ⟨(ha.time.add ht).add (.const 1), ?_⟩,
    fun _ _ t ↦ (le_max_right _ _).trans t.2⟩
  · rw [ho]
    exact Trace.ask (o := ⟨n u, d u, f u⟩) (A := A u) (hd u) rfl
  · exact Small.max ((ha.bits.max hw).restrict fun _ _ t ↦
        ⟨t.1, (le_max_left _ _).trans t.2⟩)
      (Small.budget fun _ _ t ↦ (le_max_right _ _).trans t.2) |>.mono
        fun _ ↦ by simp only [Cost.join, Cost.query, Cost.answer, Cost.step, Value.width, max_assoc]; exact le_rfl

end Run

variable {Ω Ω' : Type*} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
variable {x y : Ω → Value} {P Q : Ω → ℕ → Prop} {C : Ω → Prop}

theorem Lift.time (l : Lift D E π) {f : Ω → ℕ} (h : Time E.N f) :
    Time D.N (fun u ↦ f (π u)) := by
  rw [l.dim]
  exact h.pull π

/-- A name for an already computed value. The precondition is allowed to depend on all
queries in the defining expression. No trace information is passed to the body. -/
theorem Run.assign (h : Run E x P)
    (body : ∀ D : Env Ω, Lift D E id → SP D x → (∀ u B, D.pre u B → P u B) →
      Run D y Q) : Run E y Q := by
  obtain ⟨p, a, he, ha, hp⟩ := (Run.arg E).pair h
  let D : Env Ω :=
    ⟨E.oracle, E.N, fun u ↦ .pair (E.src u) (x u), E.after a,
      ha.time.mono fun u ↦ (he u).sized.2.2.2.1, ha.bits.mono fun u ↦ (he u).sized.2.2.2.2⟩
  have hi : SP D (fun u ↦ .pair (E.src u) (x u)) := Run.arg D
  have hl : Lift D E id := ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t.1, hi.fst⟩
  obtain ⟨q, b, hf, hb, hq⟩ := body D hl hi.snd fun u B t ↦ (hp u B t).2
  exact ⟨seq p q, _, fun u ↦ .comp (he u) (hf u), ha.seq hb rfl (fun _ _ t ↦ t),
    fun u B t ↦ hq u B ⟨⟨t.1, (le_max_left _ _).trans t.2⟩, (le_max_right _ _).trans t.2⟩⟩

/-- Retain a computed value and the fact that its width is bounded in the new context. -/
theorem Run.share (h : Run E x P)
    (body : ∀ D : Env Ω, Lift D E id → SP D x → Small D.N D.pre (fun u ↦ (x u).width) →
      Run D y Q) : Run E y Q := by
  obtain ⟨d, hd⟩ := h.width
  refine hd.assign fun D l hx hpre ↦ body D l hx ⟨d, ?_⟩
  rw [l.dim]
  exact fun u B hu ↦ (hpre u B hu).2

/-- The same source on a subdomain. Restriction is useful for proving e.g. a divisor
nonzero in one branch while never computing this quotient in the other. -/
theorem liftOn (E : Env Ω) (C : Ω → Prop) : Lift (E.on C) E Subtype.val :=
  ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t, Run.arg _⟩

variable [DecidablePred C]

private theorem by_parts {N z : Ω → ℕ}
    (h : Small (fun u : {u // C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1))
    (k : Small (fun u : {u // ¬ C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1)) :
    Small N P z := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨max d e, fun u B t ↦ ?_⟩
  by_cases hu : C u
  · exact (hd ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (he ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- The two branches need only run on their respective subdomains. -/
theorem Run.branch (h : Run E (fun u ↦ .bit (decide (C u))) P)
    (yes : Run (E.on C) (fun u ↦ x u.1) (fun u ↦ Q u.1))
    (no : Run (E.on fun u ↦ ¬ C u) (fun u ↦ x u.1) (fun u ↦ Q u.1)) : Run E x Q := by
  obtain ⟨p, a, he, ha, _⟩ := h
  obtain ⟨q, b, hf, hb, hq⟩ := yes
  obtain ⟨r, c, hg, hc, hr⟩ := no
  let d := fun u ↦ if t : C u then b ⟨u, t⟩ else c ⟨u, t⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := by
    funext u
    simp [d, u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := by
    funext u
    simp [d, u.2]
  have hd : Fit E d := by
    constructor
    · apply by_parts (C := C)
      · have := hb.time; rw [← db] at this; exact this
      · have := hc.time; rw [← dc] at this; exact this
    · apply by_parts (C := C)
      · have := hb.bits; rw [← db] at this; exact this
      · have := hc.bits; rw [← dc] at this; exact this
  refine ⟨.branch p q r, _, ?_, ha.join hd, ?_⟩
  · intro u
    have hh := he u
    by_cases hu : C u
    · simp only [decide_eq_true hu] at hh
      rw [show d u = _ from congrFun db ⟨u, hu⟩]
      exact .branchT hh (hf ⟨u, hu⟩)
    · simp only [decide_eq_false hu] at hh
      rw [show d u = _ from congrFun dc ⟨u, hu⟩]
      exact .branchF hh (hg ⟨u, hu⟩)
  · intro u B t
    have hw : (d u).seen ≤ B := (le_max_right _ _).trans t.2
    by_cases hu : C u
    · rw [show d u = _ from congrFun db ⟨u, hu⟩] at hw
      exact hq ⟨u, hu⟩ B ⟨t.1, hw⟩
    · rw [show d u = _ from congrFun dc ⟨u, hu⟩] at hw
      exact hr ⟨u, hu⟩ B ⟨t.1, hw⟩

theorem Run.ite (h : Run E (fun u ↦ .bit (decide (C u))) P) (hx : SP E x) (hy : SP E y) :
    SP E (fun u ↦ if C u then x u else y u) := by
  apply h.branch
  · exact (hx.pull (liftOn E C)).congr fun u ↦ (ite_eq_left u.2).symm
  · exact (hy.pull (liftOn E fun u ↦ ¬ C u)).congr fun u ↦ (ite_eq_right u.2).symm

end GroupOptimization.GroupSFM.Machine.Seed
