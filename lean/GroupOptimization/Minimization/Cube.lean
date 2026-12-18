import GroupOptimization.Minimization.Pricing

/-!
# Inlining an arithmetic oracle into the full-cube solver

Oracle expressions are programs in every extended environment used by the solver. The
bound R(u,B) on the length of a reply is required only *after the corresponding query*.
It therefore need not hold for values at sets the solver never queried.
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape

universe w

variable {Ω Ω' : Type w} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
variable {n : Ω → ℕ} {R S : Ω → ℕ → ℕ} {f : ∀ u, Finset (Fin (n u)) → ℚ}

/-- All admissible instance/allowance pairs. -/
abbrev Budgets (E : Env Ω) := {p : Ω × ℕ // E.pre p.1 p.2}

def Growth (E : Env Ω) (R : Ω → ℕ → ℕ) : Prop :=
  Time (fun p : Budgets E ↦ E.N p.1.1 + p.1.2) (fun p ↦ R p.1.1 p.1.2)

namespace Growth

theorem const (c : ℕ) : Growth E (fun _ _ ↦ c) := Small.const c

theorem budget : Growth E (fun _ B ↦ B) := Small.base.mono fun _ ↦ Nat.le_add_left _ _

theorem small {x : Ω → ℕ} (h : Small E.N E.pre x) : Growth E (fun u _ ↦ x u) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun p B _ ↦ (hd _ _ p.2).trans (Nat.pow_le_pow_left ?_ _)⟩
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

theorem time {x : Ω → ℕ} (h : Time E.N x) : Growth E (fun u _ ↦ x u) := small h.of_time

theorem add (h : Growth E R) (k : Growth E S) : Growth E (fun u B ↦ R u B + S u B) :=
  Small.add h k

theorem mul (h : Growth E R) (k : Growth E S) : Growth E (fun u B ↦ R u B * S u B) :=
  Small.mul h k

theorem pow (h : Growth E R) (d : ℕ) : Growth E (fun u B ↦ R u B ^ d) :=
  Small.pow h d

theorem bound (h : Growth E R) : ∃ d : ℕ, ∀ u B, E.pre u B → R u B ≤ (E.N u + B + 2)^d := by
  obtain ⟨d, hd⟩ := Time.bound h
  exact ⟨d, fun u B t ↦ hd ⟨(u, B), t⟩⟩

theorem pull (h : Growth E R) (l : Lift D E π) : Growth D (fun u ↦ R (π u)) := by
  obtain ⟨d, hd⟩ := h.bound
  refine ⟨d, fun p B _ ↦ (hd _ _ (l.pre _ _ p.2)).trans (Nat.pow_le_pow_left ?_ _)⟩
  rw [l.dim]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

theorem majorize (h : Growth E R) {x : Ω → ℕ} {P : Ω → ℕ → Prop}
    (h' : ∀ u B, P u B → E.pre u B ∧ x u ≤ R u B) : Small E.N P x := by
  obtain ⟨d, hd⟩ := h.bound
  exact ⟨d, fun u B t ↦ ((h' u B t).2).trans (hd _ _ (h' u B t).1)⟩

end Growth

/-- The evaluator is inlined in every context, including loops and restricted branches.
All its time and registers are charged. Neither B nor R is passed to it. -/
structure Evaluates (E : Env Ω) (f : ∀ u, Finset (Fin (n u)) → ℚ)
    (R : Ω → ℕ → ℕ) : Prop where
  growth : Growth E R
  query : ∀ {Ω' : Type w} {D : Env Ω'} {π : Ω' → Ω}, Lift D E π →
    ∀ {X : ∀ i, Finset (Fin (n (π i)))}, SP D (fun i ↦ .mask (X i)) →
      Run D (fun i ↦ .rat (f (π i) (X i)))
        (fun i B ↦ ratSize (f (π i) (X i)) ≤ R (π i) B)

theorem Evaluates.pull (h : Evaluates E f R) (l : Lift D E π) :
    Evaluates D (fun i ↦ f (π i)) (fun i ↦ R (π i)) :=
  ⟨h.growth.pull l, fun r ↦ h.query (r.trans l)⟩

/-- A full-cube solver with every query exposed to the inlining rule above.
The correctness claim is separate so the reduction itself can use any tie-breaking. -/
def CubeProgram (solve : ∀ n, Cube (Fin n) ℚ) : Prop :=
  ∀ {Ω : Type w} {E : Env Ω} {n : Ω → ℕ}
    {f : ∀ u, Finset (Fin (n u)) → ℚ} {R : Ω → ℕ → ℕ},
    SP E (fun u ↦ .idx (n u)) → Evaluates E f R →
    (∀ u X Y, f u (X ∩ Y) + f u (X ∪ Y) ≤ f u X + f u Y) →
    SP E (fun u ↦ .mask (solve (n u) (f u)))

private theorem ratSize_card {n : ℕ} (X : Finset (Fin n)) :
    ratSize (X.card : ℚ) ≤ n + 2 := by
  simp only [ratSize, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  have := Nat.size_le_self X.card
  have hn := Finset.card_le_univ X
  rw [Fintype.card_fin] at hn
  have : (1 : ℕ).size = 1 := by decide
  omega

/-- Extension values involve only one raw value, the sampled penalty and two counts. -/
theorem extension_size {n : ℕ} (T : Table (Fin n)) (f : Finset (Fin n) → ℚ)
    (b : ℚ) (X : Finset (Fin n)) (B : ℕ) (h : ratSize (f (T.inside X)) ≤ B) :
    ratSize (T.extend f b X) ≤ 10 * (B + ratSize b + n + 8) := by
  have h2 : ratSize 2 = 4 := by decide
  have ht := ratSize_mul 2 b
  have hi := ratSize_card (T.inside X)
  have hu := ratSize_card (X ∪ T.base)
  have h1 := ratSize_mul (2*b) (T.inside X).card
  have h3 := ratSize_mul (2*b) (X ∪ T.base).card
  have h4 := ratSize_sub (f (T.inside X)) (2*b*(T.inside X).card)
  unfold Table.extend shifted
  exact (ratSize_add _ _).trans (by omega)

variable {T : ∀ u, Table (Fin (n u))} {b : Ω → ℚ}
variable {L : ∀ u, Finset (Finset (Fin (n u)))}

theorem Access.extension (h : Access E L f) (ht : SP E (fun u ↦ .table (T u)))
    (legal : ∀ u X, (T u).inside X ∈ L u)
    (hb : SP E (fun u ↦ .rat (b u))) (hw : Small E.N E.pre (fun u ↦ ratSize (b u))) :
    Evaluates E (fun u ↦ (T u).extend (f u) (b u))
      (fun u B ↦ 10 * (B + ratSize (b u) + n u + 8)) := by
  refine ⟨(Growth.const 10).mul (((Growth.budget.add (.small hw)).add
    (.time ht.fst.len.idx_time)).add (.const 8)), ?_⟩
  intro Ω' D π l X hx
  have hi := (ht.pull l).inside hx
  have ha := (h.pull l).query hi fun u ↦ legal _ _
  refine ha.assign fun F r hy hseen ↦ ?_
  have htwo := (Run.oneQ F).addQ (.oneQ F)
  have htb := htwo.mulQ (hb.pull (r.trans l))
  have hl := hy.subQ (htb.mulQ (hi.card.castQ.pull r))
  have hr := htb.mulQ ((hx.union (ht.fst.pull l)).card.castQ.pull r)
  have he := (hl.addQ hr).congr (y := fun u ↦
    .rat ((T (π u)).extend (f (π u)) (b (π u)) (X u))) fun _ ↦ by
      simp only [Table.extend, shifted, one_add_one_eq_two, id_eq]
  obtain ⟨p, a, he, fit, _⟩ := he
  exact ⟨p, a, he, fit, fun u B t ↦ extension_size _ _ _ _ _ (hseen u B t.1)⟩

end GroupOptimization.GroupSFM.Machine
