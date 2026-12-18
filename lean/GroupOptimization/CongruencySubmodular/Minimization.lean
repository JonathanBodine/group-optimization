import GroupOptimization.Minimization.Seed.Uniform

/-!
# Theorem 1.1. Congruence-constrained minimization
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

variable {G : Type*} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- Equation (1.2). The minimum over members of L of label r, with +∞ on the
empty fiber. The fiber sums the labels of all elements of each member. -/
def labelOptimum {V : Type*} [DecidableEq V] [DecidableEq G] (L : Finset (Finset V))
    (f : Finset V → ℚ) (labels : V → G) (r : G) : WithTop ℚ :=
  (fiber L labels r).inf fun X ↦ (f X : WithTop ℚ)

/-- Theorem 1.1. The program sees the description of L and the labels in vertex order.
The table is fixed by the numbering e of G. No target is supplied. -/
def minimizationInput (e : Fin (Fintype.card G) ≃ G) (D : Description n) (labels : Fin n → G) :
    Value :=
  .pair D.input (.pair (.fixedTable e) (.labels e labels))

/-- Theorem 1.1. One entry for each r in the fixed order of G gives opt(r) and,
when finite, a minimizing set. The empty reply represents +∞. -/
def allOptima (e : Fin (Fintype.card G) ≃ G) (a : G → Reply (Fin n) ℚ) : Value :=
  .vec (Fintype.card G) fun i ↦ .minimumReply (a (e i))

/-- Theorem 1.1 (Congruence-constrained minimization). For fixed G a deterministic
strongly polynomial program finds the minimum and a minimizer simultaneously for
every attainable label and reports +∞ otherwise. It queries only members of L
and costs at most (2 + |V| + |E|)^(c m) for an absolute constant c. -/
theorem minimization :
    ∃ c : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (e : Fin (Fintype.card G) ≃ G), ∃ (p : Code) (b : ℕ),
      ∀ (n : ℕ) (D : Description n) (f : Finset (Fin n) → ℚ), SubmodularOn D.family f →
      ∀ labels : Fin n → G, ∃ (t : Cost) (a : G → Reply (Fin n) ℚ),
        Exec (D.oracle f) p (minimizationInput e D labels) t (allOptima e a) ∧
        (∀ r, Answer (fiber D.family labels r) f (a r)) ∧
        let s := 2 + n + D.arcs.length
        t.time ≤ s ^ (c * Fintype.card G) ∧
        -- The explicit input has no rational registers, so the external width bound is t.seen.
        t.bits ≤ (s + t.seen) ^ b := by
  obtain ⟨p,c,b,run⟩ := Seed.Labels.uniform
  refine ⟨c, fun G _ _ _ e ↦ ⟨p,b * Fintype.card G,fun n D f hf labels ↦ ?_⟩⟩
  let d : Presentation (Fin n) := ⟨false,D.required,D.excluded,D.arcs⟩
  have fam : d.family = D.family := by
    ext X
    simp [d, Presentation.Closed, Description.family]
  let I : Problem.{0} := ⟨n,Fintype.card G,G,inferInstance,e,labels,d,f,by rw [fam]; exact hf⟩
  obtain ⟨t,he,ht,hb⟩ := run I rfl
  have ho : I.oracle = D.oracle f := by
    change Oracle.mk n (fun X ↦ X ∈ d.family) f = _
    rw [fam]
    rfl
  rw [ho] at he
  refine ⟨t,Seed.Labels.result I,he,?_,ht,hb⟩
  intro r
  have same : @fiber (Fin I.n) I.G I.add I.instDecidableEq I.d.family I.g r = fiber D.family labels r := by
    rw [show I.instDecidableEq = (inferInstance : DecidableEq G) from Subsingleton.elim ..]
    change fiber d.family labels r = _
    rw [fam]
  rw [← same]
  exact Seed.Labels.correct I r

end GroupOptimization.CongruencySubmodular
