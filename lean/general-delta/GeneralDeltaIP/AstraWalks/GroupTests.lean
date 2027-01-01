import GeneralDeltaIP.AstraWalks.Transversal
import GeneralDeltaIP.Paper5.Indicators
import Mathlib.GroupTheory.OrderOfElement

/-! # A primary group test with polynomial value indicators

Apply Paper I's augmentation filtration to the image of the group
under multiplication by the part of its order coprime to p. Switching
between basis elements uses the given indicators directly.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

open GroupOptimization.Positive.Local GroupOptimization.Positive.Local.Prime

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ} {L : Finset (Finset V)}
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    {p N : ℕ} [Fact p.Prime] {F : Filtration p H N}

theorem localStep {b : Finset V → H} (hb : Budget F L d b) (a : Finset V → G)
    (φ : G →+ H) (deg : ∀ g, On L d (fun X ↦ if a X = g then (1 : ZMod p) else 0)) :
    Budget F L d (fun X ↦ b X + φ (a X)) := by
  intro k Q hq
  let q (z : G) := Q * (basis p (φ z) - 1)
  have pos (z : G) : q z ∈ F.I^(k+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (F.diff _)
  let r (z : G) (X : Finset V) := atZero (q z * basis p (b X))
  have low : Low L (d * (N-k)) (fun X ↦ r (a X) X) := by
    by_cases hk : N ≤ k
    · refine (Low.const 0).congr fun X _ ↦ ?_
      simp [r,F.vanish (show N < k+1 by omega) (pos (a X))]
    have eq : d * (N-k) = d + d * (N-(k+1)) := by
      rw [show N-k = 1 + (N-(k+1)) by omega,mul_add,mul_one]
    rw [eq]
    let f (z : G) (X : Finset V) := (if a X = z then (1 : ZMod p) else 0) * r z X
    refine (Low.sum (s := univ) (a := f) (fun z _ ↦
      (lowOn (deg z)).mul (hb (pos z)))).congr ?_
    intro X _
    simp [f,ite_mul]
  refine ((hb hq).add low).congr ?_
  intro X _
  unfold r q
  rw [← map_add,basis_add]
  congr 1
  ring

theorem localTest {J : Type} [Fintype J] (a : J → Finset V → G) (ρ : G)
    (φ : G →+ H) (F : Filtration p H N)
    (deg : ∀ j g, On L d (fun X ↦ if a j X = g then (1 : ZMod p) else 0)) :
    Low L (d*N) (fun X ↦ if φ (∑ j, a j X) = φ ρ then (1 : ZMod p) else 0) := by
  have aux (S : Finset J) : Budget F L d (fun X ↦ -φ ρ + ∑ j ∈ S, φ (a j X)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [sum_empty,add_zero] using
        (Budget.const (V := V) (D := L) (d := d) (H := F) (-φ ρ))
    | @insert i S hi ih =>
      refine (localStep ih (a i) φ (deg i)).congr ?_
      intro X _
      rw [sum_insert hi,add_assoc,add_comm _ (φ (a i X))]
  have h := aux univ (k := 0) (Q := 1) (by simp)
  rw [Nat.sub_zero] at h
  refine h.congr ?_
  intro X _
  simp only [one_mul,atZero_basis,neg_add_eq_zero,map_sum]
  split_ifs <;> first | rfl | (exfalso; solve_by_elim [Eq.symm])


theorem localIndicators {G V J : Type} [AddCommGroup G] [Fintype G] [Fintype V]
    [DecidableEq V] [Fintype J] {L : Finset (Finset V)} (t : ℕ)
    (a : J → Finset V → G) (ρ : G) :
    let m := Fintype.card G
    (∀ p ∈ m.primeFactors, ∀ j g, On L t
      (fun X ↦ if a j X = g then (1 : ZMod p) else 0)) →
    ∃ I : (p : ℕ) → Finset V → ZMod p,
      (∀ p ∈ m.primeFactors, Degree (t*m*(p^m.factorization p-1)) (I p) ∧
        ∀ X ∈ L, I p X = 0 ∨ I p X = 1) ∧
      ∀ X ∈ L, (∑ j, a j X) = ρ ↔ ∀ p ∈ m.primeFactors, I p X = 1 := by
  intro m deg
  let I (p : ℕ) (X : Finset V) : ZMod p :=
    if primaryMap G p (∑ j, a j X) = primaryMap G p ρ then 1 else 0
  have extend (p : ℕ) (hp : p ∈ m.primeFactors) : On L (t*m*(p^m.factorization p-1)) (I p) := by
    have : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    let φ := (primaryMap G p).rangeRestrict
    have kill (g : G) : p ^ m.factorization p • φ g = 0 := by
      apply Subtype.ext
      change p ^ m.factorization p • (m / p ^ m.factorization p) • g = 0
      rw [← mul_smul,Nat.ordProj_mul_ordCompl_eq_self]
      exact card_nsmul_eq_zero
    have span (z : (primaryMap G p).range) : ∃ x : G → ℕ, ∑ i, x i • φ i = z := by
      obtain ⟨g,rfl⟩ := (primaryMap G p).rangeRestrict_surjective z
      exact ⟨fun i ↦ if i = g then 1 else 0,by simp [ite_smul,φ]⟩
    let H := generated (p := p) (fun _ : G ↦ m.factorization p) φ kill span
    have res := localTest a ρ φ H (deg p hp)
    rw [show weight p (fun _ : G ↦ m.factorization p) = m * (p ^ m.factorization p - 1)
      by simp [weight,m],← mul_assoc] at res
    obtain ⟨P,bd,eq⟩ := res
    refine ⟨fun X ↦ MvPolynomial.eval (absent X) P,degree_of_low ⟨P,bd,fun _ _ ↦ rfl⟩,?_⟩
    intro X hx
    dsimp only
    rw [eq X hx]
    dsimp only
    unfold I
    split_ifs with e h h
    · rfl
    · exact (h (congrArg Subtype.val e)).elim
    · exact (e (Subtype.ext h)).elim
    rfl
  unfold On at extend
  choose! f low agree using extend
  refine ⟨f,?_,?_⟩
  · intro p hp
    refine ⟨low p hp,fun X hx ↦ ?_⟩
    rw [agree p hp X hx]
    unfold I
    split <;> simp
  intro X hx
  constructor
  · intro e p hp
    rw [agree p hp X hx]
    unfold I
    rw [e,ite_eq_left rfl]
  intro hit
  apply primaryJoint
  intro p hp
  have : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  by_contra hne
  have h := hit p hp
  rw [agree p hp X hx] at h
  unfold I at h
  rw [ite_eq_right hne] at h
  exact zero_ne_one h

theorem groupTests : GroupTests := by
  intro G V J _ _ _ _ _ L F h t a ρ m γ deg
  have test := localIndicators (L := L) t a ρ deg
  refine ⟨test,?_⟩
  obtain ⟨I,low,eq⟩ := test
  change ∀ X ∈ L, γ X = ρ ↔ ∀ p ∈ m.primeFactors, I p X = 1 at eq
  intro start bad
  have trivial (one : m = 1) (d : ℕ) : Transversal L F d := by
    refine ⟨∅,by simp,?_⟩
    intro X hx pos
    exact (not_le.mpr pos (bad X hx ((eq X hx).mpr (by simp [one])))).elim
  refine ⟨fun h ↦ trivial h 0,?_⟩
  intro p e prime power
  by_cases z : e = 0
  · exact trivial (by simp [power,z]) _
  have only : m.primeFactors = {p} := by
    rw [power,Nat.primeFactors_pow p z,prime.primeFactors]
  have mem : p ∈ m.primeFactors := by simp [only]
  have : Fact p.Prime := ⟨prime⟩
  have bound : m.factorization p = e := by rw [power,prime.factorization_pow,Finsupp.single_eq_same]
  have degree := (low p mem).1
  rw [bound] at degree
  apply (onePolynomial h _).1 (I p) degree
  · rw [(eq ∅ h.empty).mp start p mem]
    exact one_ne_zero
  intro X hx pos
  refine ((low p mem).2 X hx).resolve_right ?_
  intro pass
  exact not_le.mpr pos (bad X hx ((eq X hx).mpr (by simpa [only] using pass)))

end GroupOptimization.GeneralDeltaIP.AstraWalks
