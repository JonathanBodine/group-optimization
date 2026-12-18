module

public import GroupOptimization.Minimization.Bounds

/-!
# Composing arithmetic programs

The source, its combinatorial parameter and the precondition here belong to the *proof* of
a family of executions. Only the source is passed to the code. A postcondition can record
facts about the queries made by a subroutine, for use in proving bounds on later registers.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Machine

variable {Ω Ω' Ω'' : Type*}

structure Env (Ω : Type*) where
  oracle : Ω → Oracle
  N : Ω → ℕ
  src : Ω → Value
  pre : Ω → ℕ → Prop
  words : Time N (fun u ↦ (src u).words)
  width : Small N pre (fun u ↦ (src u).width)

/-- Allowances admissible after this particular trace. -/
def Env.after (E : Env Ω) (a : Ω → Cost) (u : Ω) (B : ℕ) : Prop :=
  E.pre u B ∧ (a u).seen ≤ B

structure Fit (E : Env Ω) (a : Ω → Cost) : Prop where
  time : Time E.N (fun u ↦ (a u).time)
  bits : Small E.N (E.after a) (fun u ↦ (a u).bits)

/-- One fixed program, successful executions on every input and polynomial bounds on time
and register width. P must hold for every admissible allowance after the computation. -/
def Run (E : Env Ω) (x : Ω → Value) (P : Ω → ℕ → Prop) : Prop :=
  ∃ p a, (∀ u, WithLiterals.Exec (E.oracle u) p (E.src u) (a u) (x u)) ∧ Fit E a ∧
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

theorem Fit.seq {D : Env Ω} (ha : Fit E a) (hb : Fit D b)
    (dim : D.N = E.N) (pre : ∀ u B, E.after a u B → D.pre u B) :
    Fit E (fun u ↦ (a u).join (b u)) := by
  have ht := hb.time
  have hw := hb.bits
  rw [dim] at ht hw
  refine ⟨(ha.time.add ht).add (.const 1), Small.max ?_ ?_⟩
  · exact ha.bits.restrict fun u B h ↦ ⟨h.1, (le_max_left _ _).trans h.2⟩
  · exact hw.restrict fun u B h ↦
      ⟨pre u B ⟨h.1, (le_max_left _ _).trans h.2⟩, (le_max_right _ _).trans h.2⟩

theorem Fit.join (ha : Fit E a) (hb : Fit E b) :
    Fit E (fun u ↦ (a u).join (b u)) :=
  ha.seq hb rfl fun _ _ h ↦ h.1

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
  refine ⟨.prim .arg, fun u ↦ .step (E.src u) (E.src u), fun _ ↦ .prim rfl,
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
  refine ⟨.comp q p, fun u ↦ (b u).join (a (π u)), fun u ↦ .comp (hf u) ?_, ?_, ?_⟩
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

end GroupOptimization.GroupSFM.Machine
