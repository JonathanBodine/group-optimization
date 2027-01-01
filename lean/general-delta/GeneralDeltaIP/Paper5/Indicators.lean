import GeneralDeltaIP.Paper5.Budget

/-! # Lemma 5.6(3). One prime-field indicator per prime divisor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open GroupOptimization.Positive.Local.Prime

variable {G : Type} [AddCommGroup G] [Fintype G]

def primaryMap (G : Type) [AddCommGroup G] [Fintype G] (p : ℕ) : G →+ G :=
  nsmulAddMonoidHom (Fintype.card G / p^(Fintype.card G).factorization p)

theorem primaryJoint {x y : G}
    (h : ∀ p ∈ (Fintype.card G).primeFactors, primaryMap G p x = primaryMap G p y) :
    x = y := by
  have unit : addOrderOf (x-y) = 1 := by
    by_contra bad
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd bad
    have ne := Fintype.card_ne_zero (α := G)
    have pm : p ∣ Fintype.card G := dv.trans
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr card_nsmul_eq_zero)
    have a := h p (Nat.mem_primeFactors.mpr ⟨hp,pm,ne⟩)
    rw [← sub_eq_zero,← map_sub] at a
    have u := dv.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show (Fintype.card G / p ^ (Fintype.card G).factorization p) • (x-y) = 0 from a))
    have c := Nat.dvd_gcd (dvd_refl p) u
    rw [(Nat.coprime_ordCompl hp ne).gcd_eq_one] at c
    exact hp.ne_one (Nat.eq_one_of_dvd_one c)
  have killed : addOrderOf (x-y) ∣ 1 := unit.dvd
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at killed
  exact sub_eq_zero.mp killed

theorem groupIndicator : GroupIndicator := by
  intro G V J _ _ _ _ _ t a ρ m deg
  let I (p : ℕ) (X : Finset V) : ZMod p :=
    if primaryMap G p (∑ j, a j X) = primaryMap G p ρ then 1 else 0
  refine ⟨I,?_,?_⟩
  · intro p hp
    have : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    refine ⟨?_,fun X ↦ by unfold I; split <;> simp⟩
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
    have res := groupTest a ρ φ H (deg p hp)
    rw [show weight p (fun _ : G ↦ m.factorization p) = m * (p ^ m.factorization p - 1)
      by simp [weight,m],← mul_assoc] at res
    refine res.congr ?_
    intro X
    unfold I
    split_ifs with e h h
    · rfl
    · exact (h (congrArg Subtype.val e)).elim
    · exact (e (Subtype.ext h)).elim
    rfl
  intro X
  constructor
  · intro e p hp
    have : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    unfold I
    rw [e,ite_eq_left rfl]
    exact one_ne_zero
  intro hit
  apply primaryJoint
  intro p hp
  by_contra hne
  exact hit p hp (ite_eq_right hne)

end GroupOptimization.GeneralDeltaIP.Paper.S5
