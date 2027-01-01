import GeneralDeltaIP.Paper3.CliqueSelection

/-!
# Separating finitely many tests using one matching

Instead of the manuscript's 36 cyclic matchings, we use a single
matching chosen after the proposed separated family is fixed.
Allocate five disjoint crossing pairs to each relevant difference.
This allows a larger radius which still fits the stated recurrence.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

abbrev Slots (p : ℕ) := (Fin (p+1) × Fin (p+1)) × Fin 5

def radius (p : ℕ) := 2 * Fintype.card (Slots p) + 5

variable {M : Type} [Fintype M] {p : ℕ}

theorem match_tests (z : Bits M) (hz : radius p < wt z)
    (x : Fin (p+1) → Bits M)
    (sep : ∀ i j, i ≠ j → radius p < wt (x i + x j) ∧
      radius p < wt (x i + x j + z)) :
    ∃ m : Matching (Slots p) M, 3 ≤ wt (m.merge z) ∧
      ∀ i j, i ≠ j → 5 ≤ wt (m.read z (x i + x j)) := by
  let test (s : Slots p) := x s.1.1 + x s.1.2
  let need (s : Slots p) :=
    s.1.1 ≠ s.1.2 ∧ (support (test s) \ support z).ncard < 5
  let pick (u : Bool × Slots p) :=
    if need u.2 then
      if u.1 then support (test u.2) ∩ support z
      else support z \ support (test u.2)
    else support z
  have bound (u : Bool × Slots p) :
      Fintype.card (Bool × Slots p) ≤ (pick u).ncard := by
    rw [Fintype.card_prod,Fintype.card_bool]
    by_cases h : need u.2
    · obtain ⟨h1,h2⟩ := sep _ _ h.1
      change radius p < wt (test u.2) at h1
      change radius p < wt (test u.2 + z) at h2
      rw [weight_add] at h2
      have diff := h.2
      have eq := Set.ncard_union_add_ncard_inter (support (test u.2)) (support z)
      rw [← Set.ncard_sdiff_add_ncard] at eq
      unfold radius wt at h1
      unfold radius at h2
      unfold pick
      rw [ite_eq_left h]
      split <;> omega
    simp only [pick,ite_eq_right h]
    unfold radius wt at hz
    omega

  obtain ⟨f,inj,hf⟩ := inject_members pick bound
  let m : Matching (Slots p) M :=
    ⟨fun i ↦ f (true,i),fun i ↦ f (false,i),
     fun _ _ h ↦ congrArg Prod.snd (inj h),
     fun _ _ h ↦ congrArg Prod.snd (inj h),
     fun _ _ h ↦ (by decide : true ≠ false) (congrArg Prod.fst (inj h))⟩
  have inZ (u : Bool × Slots p) : f u ∈ support z := by
    have h := hf u
    unfold pick at h
    split_ifs at h
    · exact h.2
    · exact h.1
    exact h
  have subset : m.used ⊆ support z := by
    rintro _ (⟨s,rfl⟩|⟨s,rfl⟩)
    · exact inZ (true,s)
    · exact inZ (false,s)
  refine ⟨m,?_,?_⟩
  · have h := m.remaining z
    unfold radius at hz
    omega
  intro i j ne
  by_cases h : 5 ≤ (support (x i + x j) \ support z).ncard
  · exact h.trans (m.outside subset _)
  let q : Fin 5 → Slots p := fun ℓ ↦ ((i,j),ℓ)
  have nq (ℓ : Fin 5) : need (q ℓ) := ⟨ne,Nat.lt_of_not_ge h⟩
  refine m.crossings subset _ q (fun _ _ h ↦ congrArg Prod.snd h) ?_ ?_
  · intro ℓ
    have hit := hf (true,q ℓ)
    simp only [pick,nq,ite_true] at hit
    exact hit.1
  intro ℓ
  have hit := hf (false,q ℓ)
  simp only [pick,nq,ite_true,Bool.false_eq_true,ite_false] at hit
  exact hit.2

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
