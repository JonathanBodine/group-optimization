module

public import GroupOptimization.Minimization.Extension
public import GroupOptimization.Minimization.AllLabels

/-!
# Explicit-family reduction to unrestricted submodular minimization

The reduction accepts a routine on the full Boolean cube. It makes no assumption on that
routine's tie-breaking, and only calls it with a submodular extension. See the separate
execution certificates for the costs of evaluating the extension and running the solver.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V G C : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G]
variable {vs : List V} {d : Presentation V} {h : ℕ}

/-- A full-cube routine, before any representation or complexity assertions. -/
abbrev Cube (V C : Type*) := (Finset V → C) → Finset V

variable [CommRing C] [LinearOrder C] [IsStrictOrderedRing C]
variable {f : Finset V → C} {solve : Cube V C}

/-- Ordinary optimality on the whole cube. -/
def SolvesCube (solve : Cube V C) : Prop :=
  ∀ f : Finset V → C, (∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y) →
    ∀ Y, f (solve f) ≤ f Y

/-- The staged computation first checks emptiness. Then it samples the oracle on
actual members, minimizes the extension and queries the projected answer. -/
def explicit (vs : List V) (d : Presentation V) (f : Finset V → C) (solve : Cube V C) :
    Ordinary V C := fun a ↦
  match d.build a.1 a.2 with
  | none => none
  | some T =>
    let b := T.price vs f
    let X := T.inside (solve (T.extend f b))
    some (X, f X)

/-- Every place where an oracle argument occurs in the nonempty branch is a legal mask.
This covers all possible subroutine calls, including adaptive and repeated calls. -/
theorem explicit_queries {T : Table V} {P Q : Finset V} (vs : List V)
    (ht : d.build P Q = some T) :
    (∀ X ∈ T.samples vs, X ∈ pin d.family P Q) ∧
      ∀ X : Finset V, T.inside X ∈ pin d.family P Q := by
  have h := d.build_correct P Q
  rw [ht] at h
  have hr := pin_ring d.ring P Q
  have rep : Represents (pin d.family P Q) T := h
  exact ⟨fun _ hx ↦ rep.samples_mem hr hx, rep.inside_mem hr⟩

theorem explicit_correct (all : ∀ v, v ∈ vs) (hf : SubmodularOn d.family f)
    (hs : SolvesCube solve) (P Q : Finset V) :
    OptimalReply (pin d.family P Q) f (explicit vs d f solve (P, Q)) := by
  have ht := d.build_correct P Q
  simp only [explicit]
  cases he : d.build P Q with
  | none => rw [he] at ht; exact ht
  | some T =>
    rw [he] at ht
    have rep : Represents (pin d.family P Q) T := ht
    have hr := pin_ring d.ring P Q
    have hb := T.priced all f
    have hopt := hs _ (hb.submodular rep hr (hf.restrict P Q))
    exact ⟨hb.minimizes rep hr hopt, rfl⟩

theorem explicit_calls (all : ∀ v, v ∈ vs) (hf : SubmodularOn d.family f)
    (hs : SolvesCube solve) (h : ℕ) :
    CorrectCalls vs h d.family f (explicit vs d f solve) :=
  fun ⟨P, Q⟩ _ ↦ explicit_correct all hf hs P Q

/-- The entire reduction uses the same list to construct every answer. -/
def optimize [DecidableEq G] (vs : List V) (d : Presentation V) (f : Finset V → C)
    (solve : Cube V C) (h : ℕ) (g : V → G) : G → Reply V C :=
  let xs := candidates vs h (explicit vs d f solve)
  fun r ↦ best (matching g r) xs

end GroupOptimization.GroupSFM
