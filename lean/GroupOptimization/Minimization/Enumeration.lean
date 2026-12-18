module

public import GroupOptimization.Minimization.Least
public import Mathlib.Data.List.ProdSigma

/-!
# Enumeration with independent membership tests

Paper I, Lemma 2.2. The input order of the vertices is any complete list. Padding the
choices with a null symbol avoids sorting and yields a simple exact call count. Repetitions
and inconsistent pins are harmless. The request list is independent of the labels,
the oracle and the answers.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V C : Type*} [DecidableEq V] {vs : List V} {h : ℕ}
variable {L : Finset (Finset V)} {S P Q : Finset V} {f : Finset V → C}

/-- Generate at most h requirements by h successive choices of a vertex or a blank. -/
def choices (vs : List V) : ℕ → List (Finset V)
  | 0 => [∅]
  | h + 1 =>
    let prev := choices vs h
    prev ++ (vs ×ˢ prev).map fun a ↦ insert a.1 a.2

theorem choices_length (vs : List V) (h : ℕ) :
    (choices vs h).length = (vs.length + 1) ^ h := by
  induction h with
  | zero => simp [choices]
  | succ h ih =>
    simp only [choices, List.length_append, List.length_map, List.length_product, ih]
    rw [pow_succ', add_mul, one_mul, add_comm]

theorem choices_card (hs : S ∈ choices vs h) : S.card ≤ h := by
  induction h generalizing S with
  | zero =>
    simp [choices] at hs
    simp [hs]
  | succ h ih =>
    simp only [choices, List.mem_append, List.mem_map, Prod.exists, List.mem_product] at hs
    rcases hs with hs | ⟨v, X, ⟨_, hx⟩, rfl⟩
    · exact (ih hs).trans h.le_succ
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih hx))

theorem mem_choices (all : ∀ v, v ∈ vs) (hs : S.card ≤ h) : S ∈ choices vs h := by
  induction h generalizing S with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [choices, he]
  | succ h ih =>
    rw [choices, List.mem_append]
    rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · exact Or.inl (ih (by simp [he]))
    · have hc : (S.erase v).card ≤ h := by rw [Finset.card_erase_of_mem hv]; omega
      exact Or.inr (List.mem_map.mpr
        ⟨(v, S.erase v), List.mem_product.mpr ⟨all v, ih hc⟩, Finset.insert_erase hv⟩)

abbrev Pins (V : Type*) := Finset V × Finset V

/-- Pairs of required and excluded sets before the single-vertex tests. -/
def pairs (vs : List V) (h : ℕ) : List (Pins V) :=
  let opts := choices vs h
  opts ×ˢ opts

theorem pairs_length (vs : List V) (h : ℕ) :
    (pairs vs h).length = (vs.length + 1) ^ (2 * h) := by
  simp only [pairs, List.length_product, choices_length, two_mul, pow_add]

theorem mem_pairs (all : ∀ v, v ∈ vs) (hp : P.card ≤ h) (hq : Q.card ≤ h) :
    (P, Q) ∈ pairs vs h :=
  List.mem_product.mpr ⟨mem_choices all hp, mem_choices all hq⟩

/-- A blank in the last position denotes the unmodified pair. -/
def testPins (a : Pins V) : Option V → Pins V
  | none => a
  | some v => (a.1, insert v a.2)

/-- All calls, including those returning the empty answer. -/
def requests (vs : List V) (h : ℕ) : List (Pins V) :=
  (pairs vs h ×ˢ (none :: vs.map some)).map fun a ↦ testPins a.1 a.2

theorem requests_length (vs : List V) (h : ℕ) :
    (requests vs h).length = (vs.length + 1) ^ (2 * h + 1) := by
  simp only [requests, List.length_map, List.length_product, pairs_length, List.length_cons, pow_succ]

theorem requests_card (hreq : (P, Q) ∈ requests vs h) : P.card ≤ h ∧ Q.card ≤ h + 1 := by
  obtain ⟨⟨⟨A, B⟩, b⟩, hab, eq⟩ := List.mem_map.mp hreq
  obtain ⟨hpair, _⟩ := List.mem_product.mp hab
  obtain ⟨ha, hb⟩ := List.mem_product.mp hpair
  have hc := choices_card hb
  cases b with
  | none =>
    cases eq
    exact ⟨choices_card ha, hc.trans h.le_succ⟩
  | some v =>
    cases eq
    exact ⟨choices_card ha, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc)⟩

theorem mem_requests {p : Pins V} (hpair : p ∈ pairs vs h) (all : ∀ v, v ∈ vs) (b : Option V) :
    testPins p b ∈ requests vs h := by
  refine List.mem_map.mpr ⟨(p, b), List.mem_product.mpr ⟨hpair, ?_⟩, rfl⟩
  cases b <;> simp [all]

/-- The only subroutine in the enumeration receives an ordinary pair of pins. -/
abbrev Ordinary (V C : Type*) := Pins V → Reply V C

variable [LinearOrder C] {call : Ordinary V C}

/-- This contract places no restriction on unrequested instances. -/
def CorrectCalls (vs : List V) (h : ℕ) (L : Finset (Finset V)) (f : Finset V → C)
    (call : Ordinary V C) : Prop :=
  ∀ a ∈ requests vs h, OptimalReply (pin L a.1 a.2) f (call a)

variable [Fintype V]

/-- One output slot of the enumeration. -/
def slot (call : Ordinary V C) (p : Pins V) : Reply V C :=
  recover (call p) fun v ↦ call (testPins p (some v))

/-- The candidates retain their values, to avoid any subsequent oracle access. -/
def candidates (vs : List V) (h : ℕ) (call : Ordinary V C) : List (Finset V × C) :=
  (pairs vs h).filterMap (slot call)

theorem candidates_length (vs : List V) (h : ℕ) (call : Ordinary V C) :
    (candidates vs h call).length ≤ (vs.length + 1) ^ (2 * h) := by
  rw [← pairs_length]
  exact List.length_filterMap_le _ _

variable [AddCommGroup C] [IsOrderedAddMonoid C]

theorem slot_correct (all : ∀ v, v ∈ vs) (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    (hc : CorrectCalls vs h L f call) {p : Pins V} (hp : p ∈ pairs vs h) :
    LeastAnswer (pin L p.1 p.2) f (slot call p) :=
  recover_correct hL hf (hc _ (mem_requests hp all none))
    (fun v ↦ hc _ (mem_requests hp all (some v)))

/-- Every returned pair is a legal member with the original oracle value. -/
theorem candidates_sound (all : ∀ v, v ∈ vs) (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    (hc : CorrectCalls vs h L f call) {z : C} (hs : (S, z) ∈ candidates vs h call) :
    S ∈ L ∧ z = f S := by
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hs
  have h := slot_correct all hL hf hc hp
  rw [eq, LeastAnswer] at h
  exact ⟨(mem_pin.mp h.1.1.1).1, h.2⟩

/-- All least minimizers for the permitted sizes occur in the list. -/
theorem candidates_complete (all : ∀ v, v ∈ vs) (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    (hc : CorrectCalls vs h L f call) (hp : P.card ≤ h) (hq : Q.card ≤ h)
    (hs : LeastOptimizer (pin L P Q) f S) : (S, f S) ∈ candidates vs h call := by
  have ha := mem_pairs all hp hq
  exact List.mem_filterMap.mpr ⟨_, ha, (slot_correct all hL hf hc ha).unique hs⟩

end GroupOptimization.GroupSFM
