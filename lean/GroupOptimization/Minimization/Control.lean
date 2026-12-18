import GroupOptimization.Minimization.Instructions

/-!
# Local variables and branch-specific arithmetic programs
-/

namespace GroupOptimization.GroupSFM.Machine

variable {Ω Ω' : Type*} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
variable {x y : Ω → Value} {P Q : Ω → ℕ → Prop} {C : Ω → Prop}

theorem Lift.time (l : Lift D E π) {f : Ω → ℕ} (h : Time E.N f) :
    Time D.N (fun u ↦ f (π u)) := by
  rw [l.dim]
  exact h.pull π

theorem Lift.small (l : Lift D E π) {f : Ω → ℕ} (h : Small E.N E.pre f) :
    Small D.N D.pre (fun u ↦ f (π u)) := by
  rw [l.dim]
  exact (h.pull π).restrict l.pre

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
  exact ⟨.comp p q, _, fun u ↦ .comp (he u) (hf u), ha.seq hb rfl (fun _ _ t ↦ t),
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
def Env.on (E : Env Ω) (C : Ω → Prop) : Env {u // C u} :=
  ⟨fun u ↦ E.oracle u.1, fun u ↦ E.N u.1, fun u ↦ E.src u.1, fun u ↦ E.pre u.1,
    E.words.pull Subtype.val, E.width.pull Subtype.val⟩

theorem Env.on_lift (E : Env Ω) (C : Ω → Prop) : Lift (E.on C) E Subtype.val :=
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
  · exact (hx.pull (E.on_lift C)).congr fun u ↦ (ite_eq_left u.2).symm
  · exact (hy.pull (E.on_lift fun u ↦ ¬ C u)).congr fun u ↦ (ite_eq_right u.2).symm

end GroupOptimization.GroupSFM.Machine
