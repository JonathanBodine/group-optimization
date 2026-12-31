import GeneralDeltaChallenges.ShoreShift
import GeneralDeltaIP.DisplayJoin.Results
import GeneralDeltaIP.Cap.Duality
import Mathlib.Data.Nat.Prime.Basic

/-! # Minor spectra of products of signed spaces

Use primitive presentations for both summands. A nonzero block minor
factors into two powers of two, so its normalized value, a divisor, is
again a power of two. The cap itself multiplies at each join.
-/

namespace GroupOptimization.GeneralDeltaIP

open Matrix Module Binary Cap Replication DisplayTree
open ThreeRead (dyadic)
open scoped Classical

namespace Cap.DisjointCap

open private block_rows from GeneralDeltaIP.DisjointCap.Upper
open private factor_det from GeneralDeltaIP.DisjointCap.Minors

private theorem power_minor {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)}
    {r : ℕ} {A : Matrix (Fin r) ι ℤ} (pres : Presents A U) (prim : content A = 1)
    (h : dyadic U) (I : Fin r → ι) (nz : magnitude A I ≠ 0) :
    ∃ m : ℕ, magnitude A I = 2^m := by
  apply h
  rw [pres.spectrum_eq]
  exact ⟨nz,I,by simp [normalized,prim]⟩

private theorem dyadic_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    {U : Submodule ℚ (ι → ℚ)} {V : Submodule ℚ (κ → ℚ)}
    (hu : dyadic U) (hv : dyadic V) : dyadic (directSum U V) := by
  obtain ⟨A,hA,primA⟩ := exists_primitive_presentation U
  obtain ⟨B,hB,primB⟩ := exists_primitive_presentation V
  have rows : rowSpace (block A B) = directSum U V := by
    rw [block_rows,hA.2,hB.2]
  have pres : Presents (block A B) (directSum U V) := by
    refine ⟨?_,rows⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change _ = finrank ℚ (rowSpace (block A B))
    rw [rows,Binary.finrank_directSum]
  intro d hd
  rw [pres.spectrum_eq] at hd
  obtain ⟨nz,f,rfl⟩ := hd
  have raw := (normalized_ne_zero_iff (block A B) f).mp nz
  have dvd : normalized (block A B) f ∣ magnitude (block A B) f :=
    Dvd.intro_left _ (content_mul_normalized _ _)
  let g := f ∘ finSumFinEquiv
  have eq : ((block A B).submatrix id f).submatrix finSumFinEquiv finSumFinEquiv =
      (fromBlocks A 0 0 B).submatrix id g := by
    ext i j
    simp [block,g]
  rw [magnitude, ← det_submatrix_equiv_self finSumFinEquiv, eq] at raw dvd
  obtain ⟨I,J,he⟩ := factor_det A B g (Int.natAbs_ne_zero.mp raw)
  rw [he] at raw dvd
  obtain ⟨a,ha⟩ := power_minor hA primA hu I (left_ne_zero_of_mul raw)
  obtain ⟨b,hb⟩ := power_minor hB primB hv J (right_ne_zero_of_mul raw)
  rw [ha,hb,← pow_add] at dvd
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨m,hm⟩

end Cap.DisjointCap

namespace Shore

private theorem dyadic_join {n : ℕ} (X : Finset (Fin n))
    {V : Rational X.card} {Y : Rational Xᶜ.card} (hv : dyadic V) (hy : dyadic Y) :
    dyadic (assemble X V Y) := by
  rw [assemble,dyadic,← spectrum_copies (Equiv.Set.sumCompl (↑X : Set (Fin n))).surjective,
    copies_cutSum]
  apply Cap.DisjointCap.dyadic_sum
  · rwa [dyadic,spectrum_copies (X.orderIsoOfFin rfl).symm.surjective]
  rwa [dyadic,spectrum_copies (outside X).symm.surjective]

private theorem leaf_spectrum {q n : ℕ} {R : Rational n} {y}
    (h : leaf (signed q) n R y) : rho R ≤ 2^q ∧ dyadic R := by
  rcases h with ⟨rfl,_⟩|⟨_,⟨p,_,ok,_⟩,_⟩
  · have bot : R = ⊥ := eq_bot_iff.mpr fun x _ ↦ funext fun i ↦ Fin.elim0 i
    rw [bot,rho_bot,dyadic,spectrum_bot]
    refine ⟨Nat.one_le_pow q 2 (by decide),?_⟩
    rintro d (rfl : d = 1)
    exact ⟨0,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bound,powers,_⟩ := ok
  cases p <;> simpa [polar,dyadic] using And.intro bound powers

theorem spectrum : Spectrum := by
  intro q h
  induction h with
  | zero =>
    intro n R y data
    simpa using leaf_spectrum (q := q) data
  | succ h ih =>
    intro n R y data
    rcases data with l|⟨X,V,Y,a,b,rfl,hv,hy,_⟩
    · obtain ⟨cap,powers⟩ := leaf_spectrum l
      refine ⟨cap.trans ?_,powers⟩
      exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨cv,dv⟩ := ih _ _ _ hv
    obtain ⟨cy,dy⟩ := ih _ _ _ hy
    refine ⟨?_,dyadic_join X dv dy⟩
    rw [joinCap,pow_succ,mul_two,add_mul,pow_add]
    exact Nat.mul_le_mul cv cy

end Shore

end GroupOptimization.GeneralDeltaIP
