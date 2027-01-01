import GroupOptimization.Minimization.SolverProgram
import Mathlib.Combinatorics.Hall.Finite

/-! # Constructing a perfect matching by submodular minimization

Minimize the Hall slack and, if feasible, restrict each row in turn to one
neighbor preserving feasibility. Each iteration tests every possible neighbor.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

abbrev Table (n : ℕ) := Fin n → Fin n → Prop

variable {n : ℕ} (R : Table n)

def neighbors (L : Finset (Fin n)) := L.biUnion fun x ↦ univ.filter (R x)

@[simp] theorem mem_neighbors {y : Fin n} {L : Finset (Fin n)} :
    y ∈ neighbors R L ↔ ∃ x ∈ L, R x y := by simp [neighbors]

def slack (L : Finset (Fin n)) : ℚ := ((neighbors R L).card : ℚ) - L.card

theorem submodular (L M : Finset (Fin n)) :
    slack R (L ∩ M) + slack R (L ∪ M) ≤ slack R L + slack R M := by
  have sub : neighbors R (L ∩ M) ⊆ neighbors R L ∩ neighbors R M := by
    intro y hy
    obtain ⟨x,hx,e⟩ := (mem_neighbors R).mp hy
    obtain ⟨l,m⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_neighbors R).mpr ⟨x,l,e⟩,(mem_neighbors R).mpr ⟨x,m,e⟩⟩
  have eq : neighbors R (L ∪ M) = neighbors R L ∪ neighbors R M := by
    ext
    simp only [mem_neighbors,mem_union]
    grind
  have h : (neighbors R (L ∩ M)).card + (neighbors R (L ∪ M)).card ≤
      (neighbors R L).card + (neighbors R M).card := by
    rw [eq, ← card_union_add_card_inter (neighbors R L) (neighbors R M)]
    exact (add_comm _ _).le.trans (Nat.add_le_add_left (card_le_card sub) _)
  unfold slack
  have e := card_union_add_card_inter L M
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  have e' := congrArg (fun a : ℕ ↦ (a : ℚ)) e
  push_cast at h' e'
  linarith

def test := Schrijver.solve n (slack R)

def feasible := (test R).card ≤ (neighbors R (test R)).card

theorem feasible_iff :
    feasible R ↔ ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ x, R x (f x) := by
  let N (x : Fin n) := univ.filter (R x)
  have hall : (∀ L : Finset (Fin n), L.card ≤ (neighbors R L).card) ↔
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ x, R x (f x) := by
    simpa [N,neighbors] using all_card_le_biUnion_card_iff_existsInjective' N
  rw [← hall]
  refine ⟨fun h L ↦ ?_,fun h ↦ h _⟩
  have low : 0 ≤ slack R (test R) := sub_nonneg.mpr (by exact_mod_cast (show
    (test R).card ≤ (neighbors R (test R)).card from h))
  have hit := low.trans (Schrijver.correct n (slack R) (submodular R) L)
  exact_mod_cast sub_nonneg.mp hit

def pin (p : ℕ) (z : Fin n) : Table n := fun x y ↦ R x y ∧ (x.val = p → y = z)

def advance (p : ℕ) : Table n :=
  if h : ∃ z, feasible (pin R p z) then pin R p (pick h) else R

def sweep : ℕ → Table n
  | 0 => R
  | t+1 => advance (sweep t) t

theorem sweep_spec (h : feasible R) (t : ℕ) (ht : t ≤ n) :
    feasible (sweep R t) ∧ (∀ x y, sweep R t x y → R x y) ∧
      ∀ x y z, x.val < t → sweep R t x y → sweep R t x z → y = z := by
  induction t with
  | zero => exact ⟨h,fun _ _ e ↦ e,fun x _ _ e ↦ (Nat.not_lt_zero _ e).elim⟩
  | succ t ih =>
    obtain ⟨ok,sub,uniq⟩ := ih (by omega)
    obtain ⟨f,inj,has⟩ := (feasible_iff _).mp ok
    have yes : ∃ z, feasible (pin (sweep R t) t z) := by
      refine ⟨f ⟨t,ht⟩,(feasible_iff _).mpr ⟨f,inj,fun x ↦ ⟨has x,fun eq ↦ ?_⟩⟩⟩
      exact congrArg f (Fin.ext eq)
    rw [sweep,advance,dite_eq_left yes]
    refine ⟨pick_spec yes,fun x y e ↦ sub x y e.1,fun x y z hx hy hz ↦ ?_⟩
    by_cases eq : x.val = t
    · exact (hy.2 eq).trans (hz.2 eq).symm
    exact uniq x y z (by omega) hy.1 hz.1

theorem matching (h : feasible R) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ (∀ x, R x (f x)) ∧
      ∀ x y, sweep R n x y ↔ f x = y := by
  obtain ⟨ok,sub,uniq⟩ := sweep_spec R h n le_rfl
  obtain ⟨f,inj,has⟩ := (feasible_iff _).mp ok
  exact ⟨f,inj,fun x ↦ sub _ _ (has x),fun x y ↦
    ⟨uniq x (f x) y x.isLt (has x),fun e ↦ e ▸ has x⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
