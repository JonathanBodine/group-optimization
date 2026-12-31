import GeneralDeltaChallenges.GroupLift
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

/-! # Positive returns for finite abelian groups by induction on an annihilator -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V G K H : Type} [AddCommGroup G] [AddCommGroup K] [AddCommGroup H]
  {e p q n : ℕ}

theorem Degree.map {g : Finset V → G} (deg : Degree e g) (f : G →+ K) :
    Degree e (fun S ↦ f (g S)) := by
  obtain ⟨w, bound, law⟩ := deg
  refine ⟨fun T ↦ f (w T), fun T h ↦ by simp [bound T h], ?_⟩
  intro S
  simp [law, evaluate, map_sum]

/-- Failure of a joint return forces the prime-field detector to equal
one on every positive member on which the secondary component returns. -/
private theorem combine_return [Fintype K] [Fintype H] [Fact p.Prime]
    (bit : PrimeBit) (escape : CoprimeEscape)
    (a : G →+ K) (b : G →+ H)
    (both : ∀ x y, a x = a y → b x = b y → x = y)
    (co : p.Coprime q) (left : ∀ x : K, (p ^ n) • x = 0)
    (right : ∀ x : H, q • x = 0) (ret : PositiveReturn H e) :
    PositiveReturn G e := by
  obtain ⟨d, detect⟩ := bit K left e
  have field : ∀ x : ZMod p, p • x = 0 := by
    intro x
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨N, rule⟩ := escape (d := d) co field right ret
  refine ⟨N, ?_⟩
  intro V _ _ L F g reward deg large
  obtain ⟨h, dh, start, change⟩ := detect (deg.map a)
  by_contra absent
  refine rule reward dh (deg.map b) (a := 1) ⟨?_, ?_⟩ large
  · rw [start]
    exact zero_ne_one
  · intro X member pos same
    exact change X (fun eq ↦ absent ⟨X, member, pos, both _ _ eq same⟩)

private theorem range_killed (kill : ∀ x : G, (p * q) • x = 0) :
    ∀ x : (nsmulAddMonoidHom (α := G) q).range, p • x = 0 := by
  intro x
  apply Subtype.ext
  change p • (x : G) = 0
  obtain ⟨y, eq⟩ := AddMonoidHom.mem_range.mp x.property
  rw [← eq]
  change p • q • y = 0
  rw [← mul_smul, kill]

private theorem common_return (co : p.Coprime q) (x y : G)
    (left : (nsmulAddMonoidHom (α := G) q).rangeRestrict x =
      (nsmulAddMonoidHom (α := G) q).rangeRestrict y)
    (right : (nsmulAddMonoidHom (α := G) p).rangeRestrict x =
      (nsmulAddMonoidHom (α := G) p).rangeRestrict y) : x = y := by
  have hq : q • x = q • y := congrArg Subtype.val left
  have hp : p • x = p • y := congrArg Subtype.val right
  have order : addOrderOf (x - y) ∣ Nat.gcd p q :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_sub, hp, sub_self]))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_sub, hq, sub_self]))
  rw [co.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at order
  exact sub_eq_zero.mp order

/-- Split off an entire prime power at a time. The images under the two
scalar multiplications supply finite groups with the required annihilators. -/
private theorem lift_annihilator (bit : PrimeBit) (escape : CoprimeEscape) (e N : ℕ)
    (pos : 0 < N) : ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, N • x = 0) → PositiveReturn G e := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ kill
    by_cases unit : N = 1
    · subst N
      refine ⟨1, ?_⟩
      intro V _ _ L F g _ _ large
      obtain ⟨X, mem, _, good⟩ := large ∅ (by simp)
      exact ⟨X, mem, good, by simpa using (kill (g X)).trans (kill (g ∅)).symm⟩
    obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd unit
    obtain ⟨n, q, indiv, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p prime.ne_one
    have pq : p.Coprime q := prime.coprime_iff_not_dvd.mpr indiv
    have smaller : q < N := by
      have le := Nat.le_of_dvd pos (show q ∣ N by rw [eq]; exact dvd_mul_left _ _)
      exact lt_of_le_of_ne le fun same ↦ indiv (same.symm ▸ div)
    have qpos : 0 < q := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < p^n * q)
    have annihilates : ∀ x : G, (p^n * q) • x = 0 := by rw [← eq]; exact kill
    have left := range_killed annihilates
    have right := range_killed (p := q) (q := p^n) (G := G) (by
      rw [mul_comm]
      exact annihilates)
    have ret := ih q smaller qpos _ right
    let _ : Fact p.Prime := ⟨prime⟩
    exact combine_return bit escape _ _ (common_return (pq.pow_left n)) pq left right ret

theorem groupLift : GroupLift := by
  intro bit escape G _ _ e
  exact lift_annihilator bit escape e (Fintype.card G) Fintype.card_pos G
    (fun _ ↦ card_nsmul_eq_zero)

end GroupOptimization.GeneralDeltaIP.PolyHit
