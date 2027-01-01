import GeneralDeltaChallenges.Paper7Flatness
import GeneralDeltaIP.Flatness.Results

/-! # Exact minimum width for a finite rational hull -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Gain.Flat Matrix Finset
open private wide_turn hull_turn from GeneralDeltaIP.FlatTurn.Results

variable {r n : ℕ} {S : Set (Fin r → ℝ)}

private theorem denominator (fin : S.Finite) (rat : RationalPoints S) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ S, ∀ j, ∃ z : ℤ, (z : ℝ) = d * x j := by
  classical
  let _ := fin.fintype
  choose q hq using (fun i : ↥S × Fin r => rat i.1.val i.1.property i.2)
  let d := ∏ i, (q i).den
  refine ⟨d, prod_pos (fun i _ => (q i).den_pos), ?_⟩
  intro x hx j
  let i : ↥S × Fin r := (⟨x, hx⟩, j)
  obtain ⟨k, hk⟩ := show (q i).den ∣ d from dvd_prod_of_mem _ (mem_univ i)
  refine ⟨(q i).num * (k : ℤ), ?_⟩
  have eq : ((q i).num : ℝ) = (q i : ℝ) * (q i).den := by
    exact_mod_cast (div_eq_iff (by exact_mod_cast (q i).den_pos.ne' : ((q i).den : ℚ) ≠ 0)).mp
      (Rat.num_div_den (q i))
  have he : (q i : ℝ) = x j := hq i
  rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, eq, he]
  ring

private theorem reading {d : ℕ} {x : Fin r → ℝ}
    (h : ∀ j, ∃ z : ℤ, (z : ℝ) = d * x j) (a : Fin r → ℤ) :
    ∃ z : ℤ, (z : ℝ) = d * (realGain a ⬝ᵥ x) := by
  choose y hy using h
  refine ⟨a ⬝ᵥ y, ?_⟩
  simp only [dotProduct, realGain, Int.cast_sum, Int.cast_mul, hy, mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem rational_turn (U : Matrix (Fin r) (Fin r) ℤ)
    (rat : RationalPoints S) : RationalPoints ((fun x => realMatrix U *ᵥ x) '' S) := by
  rintro _ ⟨x,hx,rfl⟩ i
  choose q hq using rat x hx
  refine ⟨∑ j, (U i j : ℚ) * q j, ?_⟩
  simp [realMatrix, mulVec, dotProduct, hq]

/-- A shortest primitive row exists because all widths lie in a single
discrete subgroup of the reals. -/
private theorem shortest {S : Set (Fin (n+1) → ℝ)} {K : ℝ}
    (fin : S.Finite) (rat : RationalPoints S) (hK : 0 < K) (wide : Wide S K) :
    ∃ D : ℝ, K ≤ D ∧ Wide S D ∧ ∃ a b : Fin (n+1) → ℤ, b ⬝ᵥ a = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, realGain a ⬝ᵥ (x - y) ≤ D := by
  classical
  obtain ⟨d, hd, den⟩ := denominator fin rat
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  let upper (k : ℕ) (a : Fin (n+1) → ℤ) := ∀ x ∈ S, ∀ y ∈ S,
    (d : ℝ) * (realGain a ⬝ᵥ (x - y)) ≤ k
  have best (a : Fin (n+1) → ℤ) (ha : a ≠ 0) :
      ∃ k : ℕ, upper k a ∧ ∃ x ∈ S, ∃ y ∈ S, (k : ℝ) = d * (realGain a ⬝ᵥ (x - y)) := by
    obtain ⟨v,hv,w,hw,hwid⟩ := wide a ha
    let pairs := fin.prod fin
    obtain ⟨⟨x,y⟩,hxy,top⟩ := pairs.toFinset.exists_max_image
      (fun p => realGain a ⬝ᵥ (p.1 - p.2)) ⟨(v,w),pairs.mem_toFinset.mpr ⟨hv,hw⟩⟩
    obtain ⟨hx, hy⟩ := pairs.mem_toFinset.mp hxy
    have le (u) (hu : u ∈ S) (v) (hv : v ∈ S) : realGain a ⬝ᵥ (u - v) ≤ realGain a ⬝ᵥ (x - y) :=
      top (u,v) (pairs.mem_toFinset.mpr ⟨hu,hv⟩)
    obtain ⟨ix,hix⟩ := reading (den x hx) a
    obtain ⟨iy,hiy⟩ := reading (den y hy) a
    have eq : ((ix - iy : ℤ) : ℝ) = d * (realGain a ⬝ᵥ (x - y)) := by
      rw [Int.cast_sub,hix,hiy,dotProduct_sub,mul_sub]
    have nn : 0 ≤ (ix - iy : ℤ) := by
      suffices 0 ≤ ((ix - iy : ℤ) : ℝ) by exact_mod_cast this
      rw [eq]
      exact mul_nonneg pos.le (hK.le.trans (hwid.trans (le v hv w hw)))
    have he : ((ix - iy).toNat : ℝ) = d * (realGain a ⬝ᵥ (x - y)) := by
      rw [← eq, ← Int.cast_natCast, Int.toNat_of_nonneg nn]
    refine ⟨_, ?_, x, hx, y, hy, he⟩
    exact fun u hu v hv => (mul_le_mul_of_nonneg_left (le u hu v hv) pos.le).trans_eq he.symm
  have ex : ∃ k, ∃ a, a ≠ 0 ∧ upper k a := by
    have ne : (1 : Fin (n+1) → ℤ) ≠ 0 := by simp
    obtain ⟨k,hk,_⟩ := best _ ne
    exact ⟨k,_,ne,hk⟩
  obtain ⟨a,ha,hu⟩ := Nat.find_spec ex
  let D := (Nat.find ex : ℝ) / d
  have up (x) (hx : x ∈ S) (y) (hy : y ∈ S) : realGain a ⬝ᵥ (x - y) ≤ D :=
    (le_div_iff₀' pos).mpr (hu x hx y hy)
  obtain ⟨v,hv,w,hw,hvw⟩ := wide a ha
  have le := hvw.trans (up v hv w hw)
  refine ⟨D,le,?_,?_⟩
  · intro c hc
    obtain ⟨k,hk,x,hx,y,hy,he⟩ := best c hc
    refine ⟨x,hx,y,hy,(div_le_iff₀' pos).mpr ?_⟩
    rw [← he]
    exact_mod_cast Nat.find_min' ex ⟨c,hc,hk⟩
  · obtain ⟨p,q,m,hm,prim,rfl⟩ := primitive_gain a ha
    refine ⟨p,q,prim,fun x hx y hy => ?_⟩
    have bound := up x hx y hy
    have cast : realGain ((m : ℤ) • p) = (m : ℝ) • realGain p := by
      ext
      simp [realGain]
    rw [cast,smul_dotProduct,smul_eq_mul] at bound
    have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
    by_contra! gt
    exact gt.not_ge ((le_mul_of_one_le_left (by linarith) one).trans bound)

theorem rotate {S : Set (Fin (n+1) → ℝ)} {K : ℝ}
    (fin : S.Finite) (rat : RationalPoints S) (hK : 0 < K) (wide : Wide S K) :
    ∃ (D : ℝ) (R : Set (Fin (n+1) → ℝ)), K ≤ D ∧ R.Finite ∧ RationalPoints R ∧ Wide R D ∧
      (∀ x ∈ R, ∀ y ∈ R, x 0 - y 0 ≤ D) ∧
      ((∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ R) →
        ∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ S) := by
  obtain ⟨D,le,hw,a,b,prim,short⟩ := shortest fin rat hK wide
  obtain ⟨U, V, uv, vu, rfl⟩ := primitive_matrix a b prim
  refine ⟨D,_,le,fin.image _,rational_turn U rat,wide_turn uv hw,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h := short x hx y hy
    rw [dotProduct_sub] at h
    exact h
  · rintro ⟨z,hz⟩
    exact ⟨V *ᵥ z, hull_turn vu hz⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
