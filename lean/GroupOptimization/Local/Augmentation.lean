module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic

/-!
# Nilpotence of the augmentation ideal

Paper I, Proposition 4.1. For any generating list of an abelian group with
orders dividing p^(a i), the differences e_g − 1 lie in an ideal annihilated
by power 1 + ∑ i, (p^(a i) − 1). The proof also applies when the listed
cyclic groups only surject onto the actual label group.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Prime

open Finset

variable {R G ι : Type*} [CommRing R] [AddCommGroup G] {p k D : ℕ}

/-- Joining two nilpotent ideals adds their last possible nonzero degrees. -/
theorem nil_join {I J : Ideal R} {a b : ℕ} (hi : I^(a+1) = ⊥) (hj : J^(b+1) = ⊥) :
    (I ⊔ J)^(a+b+1) = ⊥ := by
  apply bot_unique
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i _
  by_cases h : a < i
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right h).trans hi.le))
  exact Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
    ((Ideal.pow_le_pow_right (by omega : b+1 ≤ a+b+1-i)).trans hj.le))

theorem nil_sup (s : Finset ι) (I : ι → Ideal R) (d : ι → ℕ)
    (h : ∀ i, I i ^ (d i + 1) = ⊥) :
    (s.sup I)^((∑ i ∈ s, d i) + 1) = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    exact nil_join (h i) ih

/-- Group algebra in prime characteristic. -/
abbrev Algebra (p : ℕ) (G : Type*) := AddMonoidAlgebra (ZMod p) G

def basis (p : ℕ) (g : G) : Algebra p G := AddMonoidAlgebra.single g 1

@[simp] theorem basis_zero (p : ℕ) : basis p (0 : G) = 1 := rfl

theorem basis_add (p : ℕ) (a b : G) : basis p (a + b) = basis p a * basis p b := by
  simp [basis, AddMonoidAlgebra.single_mul_single]

theorem basis_nsmul (p : ℕ) (k : ℕ) (a : G) : basis p (k • a) = basis p a ^ k := by
  simp [basis, AddMonoidAlgebra.single_pow]

def atZero : Algebra p G →+ ZMod p where
  toFun z := z.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem atZero_basis [DecidableEq G] (g : G) :
    atZero (basis p g) = if g = 0 then (1 : ZMod p) else 0 :=
  Finsupp.single_apply

/-- The filtration data actually used by the degree proof. -/
structure Filtration (p : ℕ) (G : Type*) [AddCommGroup G] (D : ℕ) where
  I : Ideal (Algebra p G)
  diff : ∀ g, basis p g - 1 ∈ I
  nil : I^(D+1) = ⊥

theorem Filtration.vanish (H : Filtration p G D) (hk : D < k)
    {x : Algebra p G} (hx : x ∈ H.I^k) : x = 0 :=
  Ideal.mem_bot.mp ((Ideal.pow_le_pow_right hk).trans H.nil.le hx)

private theorem basis_sums (p : ℕ) (I : Ideal (Algebra p G)) (u : ι → G)
    (hu : ∀ i, basis p (u i) - 1 ∈ I) (s : Finset ι) (x : ι → ℕ) :
    basis p (∑ i ∈ s, x i • u i) - 1 ∈ I := by
  classical
  have add {a b : G} (ha : basis p a - 1 ∈ I) (hb : basis p b - 1 ∈ I) :
      basis p (a+b) - 1 ∈ I := by
    rw [basis_add, show basis p a * basis p b - 1 =
      basis p a * (basis p b - 1) + (basis p a - 1) by ring]
    exact I.add_mem (I.mul_mem_left _ hb) ha
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine add ?_ ih
    induction x i with
    | zero => simp
    | succ k hk => rw [succ_nsmul]; exact add hk (hu i)

variable [Fact p.Prime]

theorem basis_nil (a : ℕ) (g : G) (h : (p^a) • g = 0) :
    (basis p g - 1)^(p^a) = 0 := by
  let _ : CharP (Algebra p G) p :=
    charP_of_injective_ringHom
      (f := AddMonoidAlgebra.singleZeroRingHom) AddMonoidAlgebra.single_right_injective p
  rw [sub_pow_char_pow (p := p), one_pow, ← basis_nsmul, h, basis_zero, sub_self]

variable [Fintype ι]

/-- The number D in Proposition 4.1. -/
def weight (p : ℕ) (a : ι → ℕ) := ∑ i, (p ^ a i - 1)

/-- A nilpotent ideal for any explicitly generated group of this form. -/
def generated (a : ι → ℕ) (u : ι → G) (ho : ∀ i, (p ^ a i) • u i = 0)
    (hs : ∀ g, ∃ x : ι → ℕ, (∑ i, x i • u i) = g) : Filtration p G (weight p a) where
  I := univ.sup fun i ↦ Ideal.span {basis p (u i) - 1}
  diff g := by
    obtain ⟨x, rfl⟩ := hs g
    apply basis_sums
    intro i
    exact (Finset.le_sup (f := fun j ↦ Ideal.span {basis p (u j) - 1}) (mem_univ i))
      (Ideal.subset_span (Set.mem_singleton _))
  nil := by
    refine nil_sup univ _ (fun i ↦ p^a i - 1) ?_
    intro i
    have hp : 1 ≤ p^a i := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    rw [Nat.sub_add_cancel hp, Ideal.span_singleton_pow, basis_nil _ _ (ho i),
      Ideal.span_singleton_zero]

end GroupOptimization.Positive.Local.Prime
