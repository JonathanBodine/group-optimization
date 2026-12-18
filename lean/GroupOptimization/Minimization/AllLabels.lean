module

public import GroupOptimization.Minimization.Enumeration

/-!
# The simultaneous all-label reduction

Paper I, Section 2. The table uses the same list of candidates for every residue.
A missing entry means infeasibility. Each finite entry includes both the winning set
and its exact objective value. The proof also shows completeness for *every*
inclusion-minimal optimum, even in the presence of ties.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V G C : Type*} [AddCommGroup G]
variable {vs : List V} {L : Finset (Finset V)} {S : Finset V} {g : V → G} {r : G} {h : ℕ}

@[simp]
theorem mem_fiber [DecidableEq G] :
    S ∈ fiber L g r ↔ S ∈ L ∧ (∑ v ∈ S, g v) = r := Finset.mem_filter

section Best

variable [LinearOrder C]

/-- Keep a first candidate in case of a tie. -/
def cheaper (a : Finset V × C) : Reply V C → Reply V C
  | none => some a
  | some b => if a.2 ≤ b.2 then some a else some b

/-- Select the least-cost eligible entry in an explicit list. -/
def best (ok : Finset V → Bool) : List (Finset V × C) → Reply V C
  | [] => none
  | a :: rest =>
    let b := best ok rest
    if ok a.1 then cheaper a b else b

/-- A successful search returns an actual entry, and a failed search certifies that
there was no eligible entry. -/
def Best (ok : Finset V → Bool) (xs : List (Finset V × C)) : Reply V C → Prop
  | none => ∀ a ∈ xs, ok a.1 = false
  | some b => b ∈ xs ∧ ok b.1 ∧ ∀ a ∈ xs, ok a.1 → b.2 ≤ a.2

theorem best_correct (ok : Finset V → Bool) (xs : List (Finset V × C)) :
    Best ok xs (best ok xs) := by
  induction xs with
  | nil => simp [best, Best]
  | cons a xs ih =>
    rw [best]
    cases e : best ok xs with
    | none =>
      rw [e, Best] at ih
      by_cases hm : ok a.1
      · simp only [ite_eq_left hm, cheaper, Best]
        refine ⟨List.mem_cons_self .., hm, fun b hb hok ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_rfl
        · simp [ih b hb] at hok
      · simp only [hm, Best]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simpa using hm
        · exact ih b hb
    | some b =>
      rw [e, Best] at ih
      obtain ⟨hb, hok, hmin⟩ := ih
      by_cases hm : ok a.1
      · simp only [hm, ↓reduceIte, cheaper]
        split
        next hle =>
          refine ⟨List.mem_cons_self .., hm, fun c hc h ↦ ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact le_rfl
          · exact hle.trans (hmin c hc h)
        next hlt =>
          refine ⟨List.mem_cons_of_mem _ hb, hok, fun c hc h ↦ ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact (lt_of_not_ge hlt).le
          · exact hmin c hc h
      · simp only [hm]
        refine ⟨List.mem_cons_of_mem _ hb, hok, fun c hc h ↦ ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (hm h).elim
        · exact hmin c hc h

/-- A feasible fiber has an inclusion-minimal optimum. -/
theorem exists_minimal [DecidableEq G] {f : Finset V → C} (hn : (fiber L g r).Nonempty) :
    ∃ S : Finset V, MinimalOpt L f g r S := by
  obtain ⟨A, ha, hmin⟩ := (fiber L g r).exists_min_image f hn
  let M := (fiber L g r).filter fun Y ↦ f Y ≤ f A
  obtain ⟨S, hs, hc⟩ := M.exists_min_image Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hs
  obtain ⟨hs, hres⟩ := mem_fiber.mp hs
  refine ⟨S, hs, hres, fun X hx hxres ↦ ?_⟩
  have hX := mem_fiber.mpr ⟨hx, hxres⟩
  refine ⟨hle.trans (hmin _ hX), fun hxs hsub ↦ ?_⟩
  have he := Finset.eq_of_subset_of_card_le hsub
    (hc _ (Finset.mem_filter.mpr ⟨hX, hxs.trans hle⟩))
  exact he.symm.subset

end Best

/-- Residue selection uses one equality test in the fixed group. -/
def matching [DecidableEq G] (g : V → G) (r : G) (X : Finset V) : Bool :=
  decide ((∑ v ∈ X, g v) = r)

/-- A reusable interface for candidate lists, also allowing the one-call integer variant. -/
structure Covers [LE C] (L : Finset (Finset V)) (f : Finset V → C) (g : V → G)
    (xs : List (Finset V × C)) : Prop where
  sound : ∀ ⦃S z⦄, (S, z) ∈ xs → S ∈ L ∧ z = f S
  complete : ∀ ⦃r S⦄, MinimalOpt L f g r S → (S, f S) ∈ xs

theorem Covers.allLabels [DecidableEq G] [LinearOrder C] {f : Finset V → C}
    {xs : List (Finset V × C)} (hc : Covers L f g xs) (r : G) :
    OptimalReply (fiber L g r) f (best (matching g r) xs) := by
  have h := best_correct (matching g r) xs
  cases e : best (matching g r) xs with
  | none =>
    rw [e, Best] at h
    rw [OptimalReply]
    by_contra hn
    obtain ⟨S, hs⟩ := exists_minimal (f := f) (Finset.nonempty_iff_ne_empty.mpr hn)
    have hbad := h _ (hc.complete hs)
    simp [matching, hs.2.1] at hbad
  | some a =>
    rcases a with ⟨S, z⟩
    rw [e, Best] at h
    obtain ⟨hmem, hmatch, hmin⟩ := h
    obtain ⟨hs, rfl⟩ := hc.sound hmem
    have hS : S ∈ fiber L g r := mem_fiber.mpr
      ⟨hs, by simpa [matching] using hmatch⟩
    refine ⟨⟨hS, fun X hx ↦ ?_⟩, rfl⟩
    obtain ⟨T, ht⟩ := exists_minimal (f := f) ⟨X, hx⟩
    obtain ⟨hx, hxres⟩ := mem_fiber.mp hx
    exact le_trans (hmin _ (hc.complete ht) (by simp [matching, ht.2.1])) (ht.2.2 X hx hxres).1

variable [DecidableEq V] [Fintype V] {f : Finset V → ℚ} {call : Ordinary V ℚ}

/-- All inclusion-minimal optima occur, simultaneously over all target labels. -/
theorem covers_all (bound : RewardBound V G h) (all : ∀ v, v ∈ vs)
    (hL : UnionInterClosed L) (hf : SubmodularOn L f) (hc : CorrectCalls vs h L f call) :
    Covers L f g (candidates vs h call) where
  sound := fun _ _ hs ↦ candidates_sound all hL hf hc hs
  complete := by
    intro r S hs
    obtain ⟨P, Q, _, _, hp, hq, hleast⟩ := isolation_rat bound hL hf hs
    exact candidates_complete all hL hf hc hp hq hleast

end GroupOptimization.GroupSFM
