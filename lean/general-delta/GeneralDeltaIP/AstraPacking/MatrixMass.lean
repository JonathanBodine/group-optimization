import GeneralDeltaIP.AstraPacking.Books
import GeneralDeltaIP.MarkedTypes.Results

/-! # Hitting all atoms carrying a fixed label outside the subgroup -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
open Finset Matrix Packing Assembly Gain
open scoped Classical

variable {I G : Type} [AddCommGroup G] {a r m q : ℕ}
    {P : Book I a G} {A : Matrix (Fin r) (Fin a) ℤ}


variable [Fintype G] {S : Set G} {H : AddSubgroup G}

theorem multiples (hq : Fintype.card G ≤ q) (groups : ContainsGroups S H)
    {g : G} (all : ∀ k : ℕ, k ≤ q → k • g ∈ S) : g ∈ H := by
  apply groups (AddSubgroup.zmultiples g) _ (AddSubgroup.mem_zmultiples _)
  rintro _ ⟨z,rfl⟩
  have p : 0 < (Fintype.card G : ℤ) := by exact_mod_cast Fintype.card_pos
  have nn := Int.emod_nonneg z (ne_of_gt p)
  have lt := Int.emod_lt_of_pos z p
  have ok := all (z % (Fintype.card G : ℤ)).toNat (by omega)
  rw [← Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg nn,Int.emod_def,sub_smul,
    mul_comm (Fintype.card G : ℤ),mul_smul,Nat.cast_smul_eq_nsmul,
    card_nsmul_eq_zero,smul_zero,sub_zero] at ok
  exact ok

/-- A disjoint family at one label would realize every multiple
of that label. Use a separate hitting set for each possible label. -/
theorem mass {R : Type} [Fintype R] {L : ℕ} (hq : Fintype.card G ≤ q)
    (groups : ContainsGroups S H) (tag : R → G) (C : R → Finset I) (w : R → ℝ)
    (out : ∀ i, tag i ∉ H) (small : ∀ i, (C i).card ≤ 6) (nn : ∀ i, 0 ≤ w i)
    (load : ∀ j, (∑ i, if j ∈ C i then w i else 0) ≤ (L : ℝ))
    (test : ∀ k : ℕ, k ≤ q → ∀ f : Fin k → R,
      Pairwise (fun i j ↦ Disjoint (C (f i)) (C (f j))) → ∑ i, tag (f i) ∈ S) :
    (∑ i, w i) ≤ ((q * (q * 6) * L : ℕ) : ℝ) := by
  let family (g : G) (A : Finset I) := ∃ i, tag i = g ∧ C i = A
  have size (g A) (a : family g A) : A.card ≤ 6 := by
    obtain ⟨i,_,rfl⟩ := a
    exact small i
  have lim (g) : Limit (family g) q := by
    intro m B hb pair
    choose f label eq using hb
    by_contra! h
    let i : Fin m := ⟨0,by omega⟩
    apply out (f i)
    rw [label]
    apply multiples hq groups
    intro k hk
    let u := Fin.castLE (hk.trans h.le)
    have d : Pairwise (fun a b ↦ Disjoint (C (f (u a))) (C (f (u b)))) := by
      intro a b ne
      rw [eq,eq]
      exact pair (fun e ↦ ne (Fin.ext (congrArg (fun x : Fin m ↦ x.val) e)))
    have r := test k hk (fun i ↦ f (u i)) d
    simpa only [label,sum_const,card_univ,Fintype.card_fin] using r
  choose B sizeB hits using fun g ↦ MarkedTypes.cover (size g) (lim g)
  have bound : (univ.biUnion B).card ≤ q * (q * 6) := by
    apply card_biUnion_le.trans
    refine (sum_le_sum (fun g _ ↦ sizeB g)).trans ?_
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hq
  have hit (i) : ∃ j ∈ univ.biUnion B, j ∈ C i := by
    obtain ⟨j,h,m⟩ := hits (tag i) (C i) ⟨i,rfl,rfl⟩
    exact ⟨j,mem_biUnion.mpr ⟨_,mem_univ _,h⟩,m⟩
  refine (mass_of_cover nn (univ.biUnion B) (fun j i ↦ j ∈ C i) hit (B := L) ?_).trans ?_
  · intro j _
    rw [sum_filter]
    refine (sum_le_sum fun i _ ↦ ?_).trans (load j)
    by_cases h : j ∈ C i <;> simp [h]
  exact_mod_cast Nat.mul_le_mul_right L bound

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
