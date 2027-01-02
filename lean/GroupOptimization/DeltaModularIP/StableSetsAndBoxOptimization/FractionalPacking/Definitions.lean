import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

/-!
# Section 17. Splitting and rounding for TU matrices with a few extra rows
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.integerPointsInWidePolytopes_aux_Proof

open Gain Gain.Flat Matrix Finset
open private wide_turn hull_turn from GroupOptimization.DeltaModularIP.Shared.Gain.PairPricing

variable {r n : ℕ} {S : Set (Fin r → ℝ)}

theorem integerPointsInWidePolytopes_aux_denominator (fin : S.Finite) (rat : RationalPoints S) :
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

theorem integerPointsInWidePolytopes_aux_reading {d : ℕ} {x : Fin r → ℝ}
    (h : ∀ j, ∃ z : ℤ, (z : ℝ) = d * x j) (a : Fin r → ℤ) :
    ∃ z : ℤ, (z : ℝ) = d * (realGain a ⬝ᵥ x) := by
  choose y hy using h
  refine ⟨a ⬝ᵥ y, ?_⟩
  simp only [dotProduct, realGain, Int.cast_sum, Int.cast_mul, hy, mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem integerPointsInWidePolytopes_aux_rational_turn (U : Matrix (Fin r) (Fin r) ℤ)
    (rat : RationalPoints S) : RationalPoints ((fun x => realMatrix U *ᵥ x) '' S) := by
  rintro _ ⟨x,hx,rfl⟩ i
  choose q hq using rat x hx
  refine ⟨∑ j, (U i j : ℚ) * q j, ?_⟩
  simp [realMatrix, mulVec, dotProduct, hq]

theorem integerPointsInWidePolytopes_aux_shortest {S : Set (Fin (n+1) → ℝ)} {K : ℝ}
    (fin : S.Finite) (rat : RationalPoints S) (hK : 0 < K) (wide : Wide S K) :
    ∃ D : ℝ, K ≤ D ∧ Wide S D ∧ ∃ a b : Fin (n+1) → ℤ, b ⬝ᵥ a = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, realGain a ⬝ᵥ (x - y) ≤ D := by
  classical
  obtain ⟨d, hd, den⟩ := integerPointsInWidePolytopes_aux_denominator fin rat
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
    obtain ⟨ix,hix⟩ := integerPointsInWidePolytopes_aux_reading (den x hx) a
    obtain ⟨iy,hiy⟩ := integerPointsInWidePolytopes_aux_reading (den y hy) a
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

theorem integerPointsInWidePolytopes_aux_rotate {S : Set (Fin (n+1) → ℝ)} {K : ℝ}
    (fin : S.Finite) (rat : RationalPoints S) (hK : 0 < K) (wide : Wide S K) :
    ∃ (D : ℝ) (R : Set (Fin (n+1) → ℝ)), K ≤ D ∧ R.Finite ∧ RationalPoints R ∧ Wide R D ∧
      (∀ x ∈ R, ∀ y ∈ R, x 0 - y 0 ≤ D) ∧
      ((∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ R) →
        ∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ S) := by
  obtain ⟨D,le,hw,a,b,prim,short⟩ := integerPointsInWidePolytopes_aux_shortest fin rat hK wide
  obtain ⟨U, V, uv, vu, rfl⟩ := primitive_matrix a b prim
  refine ⟨D,_,le,fin.image _,integerPointsInWidePolytopes_aux_rational_turn U rat,wide_turn uv hw,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h := short x hx y hy
    rw [dotProduct_sub] at h
    exact h
  · rintro ⟨z,hz⟩
    exact ⟨V *ᵥ z, hull_turn vu hz⟩

end GroupOptimization.DeltaModularIP.Shared.integerPointsInWidePolytopes_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.integerPointsInWidePolytopes_aux_Proof

open Gain Gain.Flat Matrix
open private along from GroupOptimization.DeltaModularIP.Shared.Gain.PairPricing

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {D : ℝ}

private theorem integerPointsInWidePolytopes_aux_ends (wide : Wide S D)
    (short : ∀ x ∈ S, ∀ y ∈ S, x 0 - y 0 ≤ D) :
    ∃ l ∈ S, ∃ u ∈ S, u 0 - l 0 = D ∧ ∀ x ∈ S, l 0 ≤ x 0 ∧ x 0 ≤ u 0 := by
  let a : Fin (n+1) → ℤ := Pi.single 0 1
  have ha : a ≠ 0 := fun e => by simpa [a] using congrFun e 0
  obtain ⟨u,hu,l,hl,hd⟩ := wide a ha
  have eq : realGain a = Pi.single 0 (1 : ℝ) := by
    funext i
    by_cases h : i = 0 <;> simp [realGain, a, h]
  rw [eq, single_dotProduct, one_mul, Pi.sub_apply] at hd
  refine ⟨l,hl,u,hu,(short u hu l hl).antisymm hd,fun x hx => ?_⟩
  constructor <;> linarith [short x hx l hl, short u hu x hx]

private theorem integerPointsInWidePolytopes_aux_slice_rational (rat : RationalPoints S) {l u : Fin (n+1) → ℝ}
    (hl : l ∈ S) (hu : u ∈ S) (heq : u 0 - l 0 = D) {a b : ℝ}
    (ha : a = (D-1)/(2*D)) (hb : b = 1-a) (t : ℤ) :
    RationalPoints ((fun x : Fin (n+1) → ℝ =>
      (a • x + b • (l + (((t : ℝ) - a * x 0) / b - l 0) • (D⁻¹ • (u - l)))) ∘ Fin.succ) '' S) := by
  rintro _ ⟨x,hx,rfl⟩ j
  choose L hL using rat l hl
  choose U hU using rat u hu
  choose X hX using rat x hx
  let d := U 0 - L 0
  let A := (d - 1) / (2*d)
  let B := 1 - A
  have hd : (d : ℝ) = D := by simp [d, hL, hU, heq]
  have ha' : (A : ℝ) = a := by simp [A, hd, ha]
  have hb' : (B : ℝ) = b := by simp [B, ha', hb]
  refine ⟨A * X j.succ + B * (L j.succ + (((t : ℚ) - A * X 0) / B - L 0) *
    (d⁻¹ * (U j.succ - L j.succ))), ?_⟩
  simp [ha', hb', hd, hL, hU, hX, mul_add]

private theorem integerPointsInWidePolytopes_aux_central (rat : RationalPoints S)
    {l u : Fin (n+1) → ℝ} (hl : l ∈ S) (hu : u ∈ S)
    (heq : u 0 - l 0 = D) (bounds : ∀ x ∈ S, l 0 ≤ x 0 ∧ x 0 ≤ u 0)
    (hD : 1 ≤ D) :
    ∃ (t : ℤ) (e : Fin (n+1) → ℝ) (p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ),
      RationalPoints ((fun x => p x ∘ Fin.succ) '' S) ∧
      (∀ x ∈ S, p x ∈ convexHull ℝ S ∧ p x 0 = (t : ℝ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x - p y = ((D-1)/(2*D)) • (x - y - (x 0 - y 0) • e) := by
  have pos : 0 < D := by linarith
  let e := D⁻¹ • (u - l)
  have he : e 0 = 1 := by
    change D⁻¹ * (u 0 - l 0) = 1
    rw [heq, inv_mul_cancel₀ pos.ne']
  let a := (D-1)/(2*D)
  let b := 1-a
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by positivity : 0 < 2*D)).mpr (by linarith))
  have eq : a * D = (D-1)/2 := by unfold a; field_simp
  let t := round ((l 0 + u 0) / 2)
  have close : |(l 0 + u 0) / 2 - (t : ℝ)| ≤ 1/2 := abs_sub_round _
  let s (x : Fin (n+1) → ℝ) := ((t : ℝ) - a * x 0) / b - l 0
  let p (x : Fin (n+1) → ℝ) := a • x + b • (l + s x • e)
  refine ⟨t,e,p,integerPointsInWidePolytopes_aux_slice_rational rat hl hu heq rfl rfl t,?_,?_⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := bounds x hx
    have range : a * (u 0 - l 0) = (D-1)/2 := by rw [heq, eq]
    have low : 0 ≤ s x := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hb).mpr
      unfold b
      linarith [(abs_le.mp close).2, mul_le_mul_of_nonneg_left hi ha]
    have high : s x ≤ D := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hb).mpr
      unfold b
      linarith [(abs_le.mp close).1, mul_le_mul_of_nonneg_left lo ha]
    refine ⟨convex_convexHull ℝ S (subset_convexHull ℝ S hx) (along hl hu pos low high)
      ha hb.le (by unfold b; ring), ?_⟩
    simp only [p, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    field_simp
    ring
  · intro x _ y _
    change p x - p y = a • _
    funext i
    simp only [p, s, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

private theorem integerPointsInWidePolytopes_aux_tail (wide : Wide S D) (hD : 1 ≤ D)
    (short : ∀ x ∈ S, ∀ y ∈ S, x 0 - y 0 ≤ D)
    {e : Fin (n+1) → ℝ} {p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (diff : ∀ x ∈ S, ∀ y ∈ S, p x - p y =
      ((D-1)/(2*D)) • (x - y - (x 0 - y 0) • e)) :
    Wide ((fun x => p x ∘ Fin.succ) '' S) ((D-1)/4) := by
  intro b hb
  let α := realGain b ⬝ᵥ (e ∘ Fin.succ)
  let k := round α
  have ne : (Fin.cons (-k) b : Fin (n+1) → ℤ) ≠ 0 := by
    intro h
    exact hb (funext fun i => by simpa using congrFun h i.succ)
  obtain ⟨x,hx,y,hy,h⟩ := wide _ ne
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  have bound : |x 0 - y 0| ≤ D :=
    abs_le.mpr ⟨by linarith only [short y hy x hx],short x hx y hy⟩
  have loss : (x 0 - y 0) * (α - (k : ℝ)) ≤ D * (1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul bound (abs_sub_round _) (abs_nonneg _) ((abs_nonneg _).trans bound)
  rw [tail_reading,Int.cast_neg,Pi.sub_apply] at h
  change (D-1)/4 ≤ realGain b ⬝ᵥ ((p x - p y) ∘ Fin.succ)
  rw [diff x hx y hy]
  change (D-1)/4 ≤ realGain b ⬝ᵥ (((D-1)/(2*D)) •
    ((x - y) ∘ Fin.succ - (x 0 - y 0) • (e ∘ Fin.succ)))
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have pos : 0 < D := by linarith
  calc
    _ = (D-1)/(2*D) * (D/2) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by positivity))
      change D/2 ≤ realGain b ⬝ᵥ ((x - y) ∘ Fin.succ) - (x 0 - y 0) * α
      linarith only [loss,h]

theorem integerPointsInWidePolytopes_aux_elementaryFlat : ElementaryFlat := by
  intro r
  induction r with
  | zero =>
    rintro S _ ⟨x,hx⟩ _ _
    refine ⟨0, subset_convexHull ℝ _ ?_⟩
    rw [Subsingleton.elim (realGain (0 : Fin 0 → ℤ)) x]
    exact hx
  | succ n ih =>
    intro S fin _ rat wide
    have step : flatConstant (n+1) = 4 * flatConstant n + 1 := by
      unfold flatConstant
      rw [pow_succ]
      ring
    have lower : 1 ≤ flatConstant (n+1) := by
      rw [step,flatConstant]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := n)]
    obtain ⟨D,R,le,hf,hr,hw,short,back⟩ := integerPointsInWidePolytopes_aux_rotate fin rat (zero_lt_one.trans_le lower) wide
    obtain ⟨l,hl,u,hu,eq,bds⟩ := integerPointsInWidePolytopes_aux_ends hw short
    obtain ⟨t,e,p,rp,hp,diff⟩ := integerPointsInWidePolytopes_aux_central hr hl hu eq bds (lower.trans le)
    have wit := integerPointsInWidePolytopes_aux_tail hw (lower.trans le) short diff
    obtain ⟨z,hz⟩ := ih _ (hf.image _) (Set.Nonempty.image _ ⟨_,hl⟩) rp (wit.lower (by linarith))
    exact back (slice_pull hp hz)

end GroupOptimization.DeltaModularIP.Shared.integerPointsInWidePolytopes_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Matrix Finset Gain

variable {N m r B : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem Parts.splittingFromLongestPartitions_aux_subsum_ne (hf : Parts Y x f) {A : Finset (Fin m)} (hne : A.Nonempty) :
    ∑ i ∈ A, f i ≠ 0 := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hf.nz i)
  intro he
  have eq : ∑ t ∈ A, f t j = 0 := by simpa [Finset.sum_apply] using congrFun he j
  rcases le_total 0 (x j) with h | h
  · exact hj (sum_eq_zero_iff_of_nonneg (fun t _ => (hf.signs t j).1 h) |>.mp eq i hi)
  · exact hj (sum_eq_zero_iff_of_nonpos (fun t _ => (hf.signs t j).2 h) |>.mp eq i hi)

private theorem splittingFromLongestPartitions_aux_count_le (hf : Parts Y x f) : m ≤ (∑ j, |x j|).toNat := by
  have one (i : Fin m) : 1 ≤ ∑ j, |f i j| := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hf.nz i)
    exact (Int.add_one_le_of_lt (abs_pos.mpr hj)).trans
      (single_le_sum (f := fun j => |f i j|) (fun _ _ => abs_nonneg _) (mem_univ j))
  have bound : (m : ℤ) ≤ ∑ j, |x j| := by
    calc
      _ ≤ ∑ i, ∑ j, |f i j| := by simpa using sum_le_sum (s := univ) (fun i _ => one i)
      _ = ∑ j, ∑ i, |f i j| := Finset.sum_comm
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        have he : ∑ i, f i j = x j := by simpa [Finset.sum_apply] using congrFun hf.total j
        rcases le_total 0 (x j) with h|h
        · rw [abs_of_nonneg h,← he]
          exact sum_congr rfl fun i _ => abs_of_nonneg ((hf.signs i j).1 h)
        · rw [abs_of_nonpos h,← he,← sum_neg_distrib]
          exact sum_congr rfl fun i _ => abs_of_nonpos ((hf.signs i j).2 h)
  omega

theorem splittingFromLongestPartitions_aux_cheapest_longest (W : Matrix (Fin r) (Fin N) ℤ) (hx : x ∈ Y) (hne : x ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Longest Y x f ∧
      ∀ g : Fin m → Fin N → ℤ, Parts Y x g →
        ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i) := by
  classical
  let P (m : ℕ) := ∃ f : Fin m → Fin N → ℤ, Parts Y x f
  let m := Nat.findGreatest P (∑ j, |x j|).toNat
  have start : P 1 := ⟨_,splittingFromLongestPartitions_aux_single_part hx hne⟩
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (splittingFromLongestPartitions_aux_count_le (splittingFromLongestPartitions_aux_single_part hx hne)) start
  let cost (e : ℤ) := ∃ g : Fin m → Fin N → ℤ, Parts Y x g ∧
    e = ∑ i, energy (readings W g i)
  have lower : ∀ e, cost e → 0 ≤ e := by
    rintro _ ⟨g, _, rfl⟩
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_, ⟨g, hg, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := cost)
    ⟨0, lower⟩ ⟨_, f, hf, rfl⟩
  refine ⟨m, g, ⟨hg, ?_⟩, fun u hu => hmin _ ⟨u, hu, rfl⟩⟩
  intro t f hf
  exact Nat.le_findGreatest (splittingFromLongestPartitions_aux_count_le hf) (show P t from ⟨f,hf⟩)

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Matrix Finset Gain

variable {ι : Type} {m r : ℕ}

private theorem splittingFromLongestPartitions_aux_shrink [Fintype ι] {v : ι → Fin r → ℝ} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (dep : ¬ LinearIndependent ℝ v) :
    ∃ (u : ι → ℝ) (j : ι), u j = 0 ∧ (∀ i, 0 ≤ u i) ∧
      ∑ i, u i ≤ ∑ i, b i ∧ ∑ i, u i • v i = ∑ i, b i • v i := by
  classical
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨a, ha, i, hi⟩ := dep
  have aux : ∃ q : ι → ℝ, ∑ j, q j • v j = 0 ∧ 0 ≤ ∑ j, q j ∧ q i ≠ 0 := by
    rcases le_total 0 (∑ j, a j) with h|h
    · exact ⟨a,ha,h,hi⟩
    · exact ⟨-a,by simp [sum_neg_distrib,ha],by simpa [sum_neg_distrib] using h,
        by simpa using hi⟩
  obtain ⟨q,hq,hq',hne⟩ := aux
  have ne : (univ.filter (fun i => 0 < q i)).Nonempty := by
    by_contra hn
    have nonpos (j) : q j ≤ 0 := le_of_not_gt fun h =>
      hn ⟨j,mem_filter.mpr ⟨mem_univ j,h⟩⟩
    have zero := le_antisymm (sum_nonpos (fun j _ => nonpos j)) hq'
    exact hne ((sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp zero i (mem_univ i))
  obtain ⟨j,hj,low⟩ := exists_min_image _ (fun j => b j / q j) ne
  have qj := (mem_filter.mp hj).2
  let t := b j / q j
  have ht : 0 < t := div_pos (hb j) qj
  refine ⟨fun i => b i - t * q i, j, sub_eq_zero.mpr (div_mul_cancel₀ _ qj.ne').symm,
    fun i => sub_nonneg.mpr ?_,?_,?_⟩
  · rcases lt_or_ge 0 (q i) with h|h
    · exact (le_div_iff₀ h).mp (low i (mem_filter.mpr ⟨mem_univ i,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hb i).le
  · rw [sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht.le hq')
  · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hq, smul_zero, sub_zero]

private theorem splittingFromLongestPartitions_aux_minimal {A : Finset (Fin m)} (v : Fin m → Fin r → ℝ)
    {b : Fin m → ℝ} (hb : ∀ i ∈ A, 0 ≤ b i) :
    ∃ (D : Finset (Fin m)) (u : Fin m → ℝ), D ⊆ A ∧ (∀ i ∈ D, 0 ≤ u i) ∧
      (∑ i ∈ D, u i) ≤ ∑ i ∈ A, b i ∧
      (∑ i ∈ D, u i • v i) = ∑ i ∈ A, b i • v i ∧
      LinearIndependent ℝ (fun i : D => v i.val) := by
  classical
  let P (k : ℕ) := ∃ (D : Finset (Fin m)) (u : Fin m → ℝ),
    D.card = k ∧ D ⊆ A ∧ (∀ i ∈ D, 0 ≤ u i) ∧
      (∑ i ∈ D, u i) ≤ ∑ i ∈ A, b i ∧ (∑ i ∈ D, u i • v i) = ∑ i ∈ A, b i • v i
  have ex : ∃ k, P k := ⟨_,A,b,rfl,Subset.refl _,hb,le_rfl,rfl⟩
  obtain ⟨D,u,card,sub,hu,le,eq⟩ := Nat.find_spec ex
  have nz (w : Fin m → ℝ) (hw : ∀ i ∈ D, 0 ≤ w i)
      (cost : (∑ i ∈ D, w i) ≤ ∑ i ∈ D, u i)
      (vec : (∑ i ∈ D, w i • v i) = ∑ i ∈ D, u i • v i)
      (j : Fin m) (hj : j ∈ D) : w j ≠ 0 := by
    intro he
    refine (card_lt_card (erase_ssubset hj)).not_ge (card.trans_le (Nat.find_min' ex
      ⟨D.erase j,w,rfl,(erase_subset _ _).trans sub,fun i hi => hw i (mem_of_mem_erase hi),?_,?_⟩))
    · have h := sum_erase_add _ w hj
      rw [he,add_zero] at h
      exact h.trans_le (cost.trans le)
    · have h := sum_erase_add _ (fun i => w i • v i) hj
      rw [he,zero_smul,add_zero] at h
      exact h.trans (vec.trans eq)
  refine ⟨D,u,sub,hu,le,eq,?_⟩
  by_contra dep
  obtain ⟨w,j,hj,hw,cost,vec⟩ := splittingFromLongestPartitions_aux_shrink (b := fun i : D => u i.val)
    (fun i => lt_of_le_of_ne (hu i i.property) (nz u hu le_rfl rfl i i.property).symm) dep
  let w' := fun i => if h : i ∈ D then w ⟨i,h⟩ else 0
  have val (i : D) : w' i.val = w i := by simp [w',i.property]
  apply nz w' (fun i hi => by simpa [w',hi] using hw ⟨i,hi⟩) _ _ j j.property
    ((val j).trans hj)
  · rw [← sum_attach D w', ← sum_attach D u]
    simp only [val, attach_eq_univ]
    exact cost
  · rw [← sum_attach D (fun i => w' i • v i), ← sum_attach D (fun i => u i • v i)]
    simp only [val, attach_eq_univ]
    exact vec

private theorem splittingFromLongestPartitions_aux_rational [Fintype ι] (g : ι → Fin r → ℤ) (p : Fin r → ℤ)
    (ind : LinearIndependent ℝ (fun i => realGain (g i))) (b : ι → ℝ)
    (eq : ∑ i, b i • realGain (g i) = realGain p) :
    ∃ u : ι → ℚ, (∀ i, (u i : ℝ) = b i) ∧
      ∑ i, u i • ratGain (g i) = ratGain p := by
  let f := Algebra.linearMap ℚ ℝ
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective hf
  have h1 : L 1 = 1 := by simpa [f] using LinearMap.congr_fun hL 1
  let u := fun i => L (b i)
  have he : ∑ i, u i • ratGain (g i) = ratGain p := by
    funext j
    have h : ∑ i, (g i j) • b i = p j • (1 : ℝ) := by
      simpa only [realGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,
        mul_one,mul_comm] using congrFun eq j
    apply_fun L at h
    simp only [map_sum,map_zsmul,h1] at h
    simpa only [u,ratGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,
      mul_one,mul_comm] using h
  refine ⟨u,?_,he⟩
  have he' : ∑ i, (u i : ℝ) • realGain (g i) = realGain p := by
    funext j
    have h := congrFun he j
    simp only [ratGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    simp only [realGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact_mod_cast h
  have zero : ∑ i, ((u i : ℝ) - b i) • realGain (g i) = 0 := by
    simp only [sub_smul,sum_sub_distrib,he',eq,sub_self]
  exact fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ zero i)

private theorem splittingFromLongestPartitions_aux_unsigned {s : Fin m → ℤ} (v : Fin m → Fin r → ℤ)
    {A : Finset (Fin m)} (hs : ∀ i ∈ A, |s i| = 1)
    (ind : LinearIndependent ℝ (fun i : A => realGain (s i.val • v i.val))) :
    LinearIndependent ℚ (fun i : A => ratGain (v i.val)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro q hq
  have h : ∑ i : A, (q i : ℝ) • realGain (v i.val) = 0 := by
    funext j
    have he := congrFun hq j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,ratGain] at he
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,realGain]
    exact_mod_cast he
  have signs (i : A) : s i.val = 1 ∨ s i.val = -1 := by
    have hh := hs i.val i.property
    exact (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hh
  have hz : ∑ i : A, ((q i : ℝ) * s i.val) • realGain (s i.val • v i.val) = 0 := by
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rcases signs i with e|e <;> ext <;> simp [e,realGain]
  intro i
  have eq := Fintype.linearIndependent_iff.mp ind _ hz i
  rcases signs i with e|e <;> simpa [e] using eq

theorem splittingFromLongestPartitions_aux_compress {s : Fin m → ℤ} (v : Fin m → Fin r → ℤ) {A : Finset (Fin m)}
    (hs : ∀ i ∈ A, |s i| = 1) (b : Fin m → ℝ) (hb : ∀ i ∈ A, 0 ≤ b i)
    {p : Fin r → ℤ} {L : ℕ}
    (he : ∑ i ∈ A, (b i * (s i : ℝ)) • realGain (v i) = (L : ℝ) • realGain p) :
    ∃ (D : Finset (Fin m)) (u : Fin m → ℚ), D ⊆ A ∧
      LinearIndependent ℚ (fun i : D => ratGain (v i.val)) ∧
      (∀ i ∈ D, 0 ≤ u i) ∧ ((∑ i ∈ D, u i : ℚ) : ℝ) ≤ ∑ i ∈ A, b i ∧
      ∑ i ∈ D, (u i * (s i : ℚ)) • ratGain (v i) = (L : ℚ) • ratGain p := by
  classical
  let g := fun i => s i • v i
  have eq : ∑ i ∈ A, b i • realGain (g i) = realGain ((L : ℤ) • p) := by
    have cast : realGain ((L : ℤ) • p) = (L : ℝ) • realGain p := by ext; simp [realGain]
    rw [cast, ← he]
    refine sum_congr rfl fun i _ => ?_
    ext
    simp [g,realGain,mul_assoc]
  obtain ⟨D,w,sub,nonneg,le,vec,ind⟩ := splittingFromLongestPartitions_aux_minimal (fun i => realGain (g i)) hb
  have target := vec.trans eq
  rw [← sum_attach D (fun i => w i • realGain (g i))] at target
  obtain ⟨a,ha,read⟩ := splittingFromLongestPartitions_aux_rational (fun i : D => g i.val) ((L : ℤ) • p) ind (fun i => w i.val) target
  let u := fun i => if h : i ∈ D then a ⟨i,h⟩ else 0
  have hu (i : D) : u i.val = a i := by simp [u,i.property]
  have cost (i) (hi : i ∈ D) : (u i : ℝ) = w i := by rw [show u i = a ⟨i,hi⟩ from hu ⟨i,hi⟩]; exact ha _
  refine ⟨D,u,sub,splittingFromLongestPartitions_aux_unsigned v (fun i hi => hs i (sub hi)) ind,?_,?_,?_⟩
  · intro i hi
    exact_mod_cast ((show 0 ≤ w i from nonneg i hi).trans_eq (cost i hi).symm)
  · rw [Rat.cast_sum]
    exact (sum_congr rfl cost).trans_le le
  · have cast : ratGain ((L : ℤ) • p) = (L : ℚ) • ratGain p := by ext; simp [ratGain]
    rw [← cast,← read,← sum_attach D (fun i => (u i * (s i : ℚ)) • ratGain (v i))]
    change ∑ i : D, (u i.val * (s i.val : ℚ)) • ratGain (v i.val) = _
    refine sum_congr rfl fun i _ => ?_
    ext
    simp [hu,g,ratGain,mul_assoc]

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Gain Matrix Finset

variable {N m r L c : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {ε δ : ℝ}

def Rounded (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ)
    (f : Fin m → Fin N → ℤ) (c L : ℕ) (δ : ℝ) : Prop :=
  ∀ (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ),
    (∀ i, -1 ≤ s i ∧ s i ≤ 1) → (univ.filter (fun i => s i ≠ 0)).card ≤ c →
    (∀ i, 0 ≤ b i ∧ b i ≤ δ) →
    (∑ i, (b i * (s i : ℝ)) • realGain (readings W f i)) = (L : ℝ) • realGain p →
    ∃ u ∈ Y, W *ᵥ u = (L : ℤ) • p ∧ SignedBox f univ s u

theorem LongestTest.splittingFromLongestPartitions_aux_rounded (test : LongestTest Y W ε L) (hx : x ∈ Y) (hf : Longest Y x f)
    (hd : 0 ≤ δ) (small : (c : ℝ) * δ ≤ ε) : Rounded Y W f c L δ := by
  intro s b p signs size box read
  let A := univ.filter fun i => s i ≠ 0
  have hs (i) (hi : i ∈ A) : |s i| = 1 := by
    have hn := (mem_filter.mp hi).2
    have h := signs i
    rcases (by omega : s i = 1 ∨ s i = -1) with e | e <;> simp [e]
  have bound : ∑ i ∈ A, b i ≤ ε := by
    calc
      _ ≤ ∑ _i ∈ A, δ := sum_le_sum fun i _ => (box i).2
      _ = (A.card : ℝ) * δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ c * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) hd
      _ ≤ ε := small
  have eq : ∑ i ∈ A, (b i * (s i : ℝ)) • realGain (readings W f i) =
      (L : ℝ) • realGain p := by
    rw [← read]
    apply sum_subset (subset_univ A)
    intro i hi hn
    have e : s i = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [e]
  obtain ⟨D,u,sub,ind,pos,cost,gain⟩ := splittingFromLongestPartitions_aux_compress _ hs b (fun i _ => (box i).1) eq
  obtain ⟨z,hz,hg,hb⟩ := test x hx f hf D s u p ind (fun i hi => hs i (sub hi)) pos
    (cost.trans bound) gain
  refine ⟨z,hz,hg,fun j => ⟨?_,?_⟩⟩
  · exact (sum_le_sum_of_subset_of_nonpos (subset_univ D)
      (fun i _ _ => min_le_left ..)).trans (hb j).1
  · exact (hb j).2.trans (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun i _ _ => le_max_left ..))

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Matrix Finset Gain

variable {N m r L Q : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x u : Fin N → ℤ} {f : Fin m → Fin N → ℤ}
  {i j : Fin m} {ε : ℝ}

private theorem splittingFromLongestPartitions_aux_pair_box (ij : i ≠ j) (hf : Parts Y x f)
    (box : SignedBox f univ (Exchange.signs i j) u) :
    Agrees x (f i - u) ∧ Agrees x (f j + u) := by
  have interval (k) :
      min 0 (f i k) + min 0 (-f j k) ≤ u k ∧ u k ≤ max 0 (f i k) + max 0 (-f j k) := by
    have h := box k
    have e (g : ℤ → ℤ) (hg : g 0 = 0) :
        ∑ t, g (Exchange.signs i j t * f t k) = g (f i k) + g (-f j k) := by
      rw [← sum_subset (subset_univ ({i,j} : Finset (Fin m))) (by
        intro t _ hn
        simp only [mem_insert,mem_singleton,not_or] at hn
        simp [Exchange.signs,hn.1,hn.2,hg])]
      simp [Exchange.signs,ij,ij.symm]
    rw [e (min 0) (by simp), e (max 0) (by simp)] at h
    exact h
  constructor <;> intro k <;> have h := interval k <;> have hi := hf.signs i k <;>
    have hj := hf.signs j k <;> simp only [Pi.sub_apply, Pi.add_apply] <;> omega

private theorem splittingFromLongestPartitions_aux_exchange (ij : i ≠ j) (hf : Parts Y x f) (hu : u ∈ Y)
    (h₁ : W *ᵥ f i - W *ᵥ u ≠ 0) (h₂ : W *ᵥ f j + W *ᵥ u ≠ 0)
    (box : SignedBox f univ (Exchange.signs i j) u) :
    Parts Y x (Exchange.move i j u f) := by
  obtain ⟨hi,hj⟩ := splittingFromLongestPartitions_aux_pair_box ij hf box
  refine ⟨?_,?_,?_,(Exchange.total i j u f).trans hf.total⟩
  · intro t
    unfold Exchange.move
    split_ifs <;> exact Y.add_mem (Y.sub_mem (hf.mem _) (by first | exact hu | exact Y.zero_mem))
      (by first | exact hu | exact Y.zero_mem)
  · intro t
    by_cases e : t = i
    · subst t
      intro he
      exact h₁ (by rw [← mulVec_sub,show f i - u = 0 by simpa [Exchange.move,ij] using he,mulVec_zero])
    by_cases e' : t = j
    · subst t
      intro he
      exact h₂ (by rw [← mulVec_add,show f j + u = 0 by simpa [Exchange.move,ij.symm] using he,mulVec_zero])
    simpa [Exchange.move,e,e'] using hf.nz t
  · intro t
    by_cases e : t = i
    · subst t
      simpa [Exchange.move,ij] using hi
    by_cases e' : t = j
    · subst t
      simpa [Exchange.move,ij.symm] using hj
    simpa [Exchange.move,e,e'] using hf.signs t

private theorem splittingFromLongestPartitions_aux_distinct (hf : Parts Y x f)
    (low : ∀ g : Fin m → Fin N → ℤ, Parts Y x g →
      ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i))
    (round : Rounded Y W f 2 L ε) (hL : 0 < L) (hQ : 2 < Q)
    (small : 1 / (Q : ℝ) ≤ ε) (i j : Fin m)
    (cong : ∀ t, ((L * Q * (Q+1) : ℕ) : ℤ) ∣ readings W f i t - readings W f j t) :
    readings W f i = readings W f j := by
  by_contra ne
  have ij : i ≠ j := fun e => ne (congrArg (readings W f) e)
  obtain ⟨J,p,hJ,diff,hi,hj,drop⟩ := exchange_fraction hL hQ ne cong
  have tiny := (one_div_le_one_div_of_le (show (0 : ℝ) < Q by exact_mod_cast (by omega : 0 < Q))
    (show (Q : ℝ) ≤ J by exact_mod_cast hJ)).trans small
  have hs (t) : -1 ≤ Exchange.signs i j t ∧ Exchange.signs i j t ≤ 1 := by
    unfold Exchange.signs
    split_ifs <;> decide
  have pos : 0 < J := by omega
  have he : (∑ t, (1 / (J : ℝ) * (Exchange.signs i j t : ℝ)) • realGain (readings W f t)) =
      (L : ℝ) • realGain p := by
    rw [Exchange.read_pair,diff]
    ext
    simp only [realGain,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
  obtain ⟨u,ht,hw,box⟩ := round _ (fun _ => 1 / (J : ℝ)) p hs (Exchange.signs_card i j)
    (fun _ => ⟨by positivity,tiny⟩) he
  have bound := low _ (splittingFromLongestPartitions_aux_exchange (W := W) ij hf ht (by rw [hw]; exact hi)
    (by rw [hw]; exact hj) box)
  have value := Exchange.account ij u f (fun x => energy (W *ᵥ x))
  simp only [mulVec_add,mulVec_sub,hw] at value
  unfold readings at bound drop
  omega

theorem splittingFromLongestPartitions_aux_types (r : ℕ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {N : ℕ} (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ),
      LongestTest Y W ε L → ∀ x ∈ Y, x ≠ 0 →
      ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Longest Y x f ∧ (univ.image (readings W f)).card ≤ K := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / (ε/2))
  let Q := q + 3
  have hQ : 2 < Q := by unfold Q; omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hs : 1 / (Q : ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ hQ',mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp
      (hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega)))
  let M := L * Q * (Q + 1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M ^ r,?_⟩
  intro N Y W test x hx nz
  obtain ⟨m,f,hf,low⟩ := splittingFromLongestPartitions_aux_cheapest_longest W hx nz
  have pair : Rounded Y W f 2 L (ε/2) :=
    test.splittingFromLongestPartitions_aux_rounded hx hf (by positivity) (by push_cast; linarith)
  exact ⟨m,f,hf,mod_count hM _ (splittingFromLongestPartitions_aux_distinct hf.toParts low pair hL hQ hs)⟩

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Gain Matrix Finset

variable {N m r K L : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {ε : ℝ}

private theorem splittingFromLongestPartitions_aux_toggle (hf : Parts Y x f) (A : Finset (Fin m)) (s : Fin m → ℤ)
    (hs : ∀ i, (i ∈ A → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ A → 0 ≤ s i ∧ s i ≤ 1))
    {z : Fin N → ℤ} (box : SignedBox f univ s z) : Conformal x ((∑ i ∈ A, f i) + z) := by
  intro j
  let b := fun i => if i ∈ A then f i j else 0
  have bounds (i) :
      min 0 (f i j) ≤ b i + min 0 (s i * f i j) ∧
      b i + max 0 (s i * f i j) ≤ max 0 (f i j) := by
    by_cases hi : i ∈ A
    · have h := (hs i).1 hi
      rcases (by omega : s i = -1 ∨ s i = 0) with e | e <;> simp [b,hi,e]
      omega
    · have h := (hs i).2 hi
      rcases (by omega : s i = 0 ∨ s i = 1) with e | e <;> simp [b,hi,e]
  have lo := sum_le_sum (s := univ) fun i _ => (bounds i).1
  have hi := sum_le_sum (s := univ) fun i _ => (bounds i).2
  rw [sum_add_distrib] at lo hi
  have e : ∑ i, f i j = x j := by simpa only [Finset.sum_apply] using congrFun hf.total j
  have low : ∑ i, min 0 (f i j) = min 0 (x j) := by
    rcases le_total 0 (x j) with h | h
    · simp [min_eq_left h, fun i => min_eq_left ((hf.signs i j).1 h)]
    · simp only [min_eq_right h, fun i => min_eq_right ((hf.signs i j).2 h), e]
  have high : ∑ i, max 0 (f i j) = max 0 (x j) := by
    rcases le_total 0 (x j) with h | h
    · simp only [max_eq_right h, fun i => max_eq_right ((hf.signs i j).1 h), e]
    · simp [max_eq_left h, fun i => max_eq_left ((hf.signs i j).2 h)]
  have first : (∑ i ∈ A, f i) j = ∑ i, b i := by simp [b,Finset.sum_apply]
  rw [Pi.add_apply,first]
  exact ⟨low.symm.trans_le (lo.trans (add_le_add le_rfl (box j).1)),
    ((add_le_add le_rfl (box j).2).trans hi).trans_eq high⟩

theorem splittingFromLongestPartitions_aux_split_bound (r : ℕ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {N : ℕ} (Y : Submodule ℤ (Fin N → ℤ))
      (W : Matrix (Fin r) (Fin N) ℤ), LongestTest Y W ε L → LatticeSplits Y W B := by
  obtain ⟨K,splittingFromLongestPartitions_aux_types⟩ := splittingFromLongestPartitions_aux_types r hL hε
  let δ := ε / ((K : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have small : (K : ℝ) * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B,hB,approx⟩ := approximate_counts K L hL δ hd
  refine ⟨B,hB,?_⟩
  intro N Y W test
  apply LatticeCuts.splittingFromLongestPartitions_aux_splits
  intro x hx p q n hp gain large
  have pos : 0 < n := hB.trans large
  obtain ⟨m,f,hf,count⟩ := splittingFromLongestPartitions_aux_types Y W test x hx (splittingFromLongestPartitions_aux_gain_ne pos hp gain)
  have round := test.splittingFromLongestPartitions_aux_rounded hx hf hd.le small
  let S := univ.image (readings W f)
  let g : Fin m → S := fun i => ⟨_, mem_image_of_mem (readings W f) (mem_univ i)⟩
  have size : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact count
  let mult := fun y => (univ.filter (fun i => g i = y)).card
  obtain ⟨j, b, hj, lt, dvd, close⟩ := approx size mult n large
  have proper : (j : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast lt
  obtain ⟨A, s, u, signs, bound, box, selected, errors⟩ :=
    quota g b ((j : ℝ) / n) δ (by positivity) proper hd
      (fun y => (close y).1) (fun y => (close y).2.2)
  have total : ∑ i, readings W f i = (n : ℤ) • p := by
    rw [← gain, ← hf.total, mulVec_sum]
    rfl
  obtain ⟨w, eq, read⟩ := quota_reading g Subtype.val b A s u p pos dvd
    (fun y => (close y).2.1) total selected errors
  have hs (i) : -1 ≤ s i ∧ s i ≤ 1 := by
    by_cases h : i ∈ A
    · have := (signs i).1 h
      omega
    · have := (signs i).2 h
      omega
  obtain ⟨v,hv,hw,sub⟩ := round s u w hs (bound.trans size) box read
  refine ⟨_,j,hj,lt,Y.add_mem (Y.sum_mem (fun i _ => hf.mem i)) hv,?_,
    splittingFromLongestPartitions_aux_toggle hf.toParts A s signs sub⟩
  rw [mulVec_add,mulVec_sum,hw]
  exact eq

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Gain Matrix Finset
open private primitive_dvd half_gain from GroupOptimization.DeltaModularIP.Shared.Gain.FiberCode

variable {N r m B : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

private theorem splittingFromLongestPartitions_aux_half (sp : LatticeSplits Y W B) (hB : 0 < B)
    {u : Fin N → ℤ} (hu : u ∈ Y) (hW : W *ᵥ u ≠ 0) {z : Fin r → ℤ}
    (eq : W *ᵥ u = (2 * ((B * B.factorial : ℕ) : ℤ)) • z) :
    ∃ v ∈ Y, Conformal u v ∧ W *ᵥ v = ((B * B.factorial : ℕ) : ℤ) • z := by
  obtain ⟨p,q,n,hn,hq,hg⟩ := primitive_gain (W *ᵥ u) hW
  obtain ⟨k,g,hg',parts⟩ := sp u hu p q n hn hq hg
  choose w hw hb he using parts
  have gain (A : Finset (Fin k)) :
      W *ᵥ (∑ i ∈ A,g i) = ((∑ i ∈ A,w i : ℕ) : ℤ) • p := by
    rw [mulVec_sum,Nat.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ => he i
  have ht := (gain univ).symm
  rw [hg'.total,eq] at ht
  obtain ⟨A,_,ha⟩ := half_lots univ w hB (fun i _ => ⟨hw i,hb i⟩) dvd_rfl
    (Nat.mul_pos hB (Nat.factorial_pos _)) (primitive_dvd hq ht)
  refine ⟨_, Y.sum_mem (fun i _ => hg'.mem i), hg'.splittingFromLongestPartitions_aux_subsum A, ?_⟩
  rw [gain]
  apply half_gain
  rw [← mul_smul, ← ht, ← ha, Nat.cast_mul, Nat.cast_ofNat]

private theorem splittingFromLongestPartitions_aux_short_block {Q : ℕ} (hq : 0 < Q) (hf : Parts Y x f)
    (zero : W *ᵥ x = 0) (large : Q ^ r < m) :
    ∃ A : Finset (Fin m), A.Nonempty ∧ (Aᶜ).Nonempty ∧
      ∃ z : Fin r → ℤ, W *ᵥ (∑ i ∈ A,f i) = (Q : ℤ) • z := by
  let _ : NeZero Q := ⟨hq.ne'⟩
  let a := fun (i : Fin m) (j : Fin r) => ((W *ᵥ f i) j : ZMod Q)
  have cast (A : Finset (Fin m)) (j : Fin r) :
      ((W *ᵥ (∑ i ∈ A,f i)) j : ZMod Q) = (∑ i ∈ A,a i) j := by
    simp [mulVec_sum, Finset.sum_apply, a]
  have sum : ∑ i, a i = 0 := by
    funext j
    rw [← cast, hf.total, zero]
    simp
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) large
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨A,_,hna,hc,ha⟩ := GroupConstrainedIP.Stages.Balance.small_group ne sum
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
  have hne : (Aᶜ).Nonempty := by
    apply card_pos.mp
    rw [card_compl,Fintype.card_fin]
    omega
  have div (j) : (Q : ℤ) ∣ (W *ᵥ (∑ i ∈ A,f i)) j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [cast,ha]
    rfl
  choose z hz using div
  exact ⟨A,hna,hne,z,funext hz⟩

theorem splittingFromLongestPartitions_aux_graverLength (sp : LatticeSplits Y W B) (hB : 0 < B) : GraverLength Y W B := by
  intro x hx m f hf
  by_contra! large
  let M := B * B.factorial
  have hM : 0 < M := Nat.mul_pos hB (Nat.factorial_pos _)
  rw [mul_assoc] at large
  obtain ⟨A,ne,ne',z,eq⟩ := splittingFromLongestPartitions_aux_short_block (Q := 2*M) (by positivity) hf hx.2.1 large
  rw [Nat.cast_mul,Nat.cast_ofNat] at eq
  let u := ∑ i ∈ A, f i
  have hu : u ∈ Y := Y.sum_mem fun i _ => hf.mem i
  have hv : x-u ∈ Y := Y.sub_mem hx.1 hu
  have conf := hf.splittingFromLongestPartitions_aux_subsum A
  have nz : W *ᵥ u ≠ 0 := by
    intro h
    rcases hx.2.2.2 u hu h conf with h0|h0
    · exact hf.splittingFromLongestPartitions_aux_subsum_ne ne h0
    · apply hf.splittingFromLongestPartitions_aux_subsum_ne ne'
      have h : u + ∑ i ∈ Aᶜ, f i = x := (sum_add_sum_compl A f).trans hf.total
      rw [h0,add_eq_left] at h
      exact h
  have neg : W *ᵥ (x-u) = (2 * (M : ℤ)) • (-z) := by
    rw [mulVec_sub,hx.2.1,zero_sub,smul_neg,←eq]
  have nz' : W *ᵥ (x-u) ≠ 0 := by rw [mulVec_sub,hx.2.1,zero_sub]; exact neg_ne_zero.mpr nz
  obtain ⟨v,hv',cv,gv⟩ := splittingFromLongestPartitions_aux_half sp hB hu nz eq
  obtain ⟨w,hw,cw,gw⟩ := splittingFromLongestPartitions_aux_half sp hB hv nz' neg
  have val : W *ᵥ (v+w) = 0 := by rw [mulVec_add,gv,gw,smul_neg,add_neg_cancel]
  have box : Conformal x (v+w) := by
    intro i
    have h : min 0 (x i) ≤ u i ∧ u i ≤ max 0 (x i) := conf i
    have hv := cv i
    have hw := cw i
    simp only [Pi.sub_apply,Pi.add_apply] at hw ⊢
    omega
  have dub : W *ᵥ u = W *ᵥ v + W *ᵥ v := by
    rw [gv, show W *ᵥ u = _ from eq, mul_smul (2:ℤ), two_smul]
  rcases hx.2.2.2 _ (Y.add_mem hv' hw) val box with h|h
  · have e : v = 0 := by
      funext i
      have he : v i + w i = 0 := congrFun h i
      have hu : min 0 (x i) ≤ u i ∧ u i ≤ max 0 (x i) := conf i
      have h1 := cv i
      have h2 := cw i
      simp only [Pi.sub_apply,Pi.zero_apply] at h2 ⊢
      omega
    exact nz (by rw [dub,e,mulVec_zero,add_zero])
  · have e : v = u := by
      funext i
      have he : v i + w i = x i := congrFun h i
      have hu : min 0 (x i) ≤ u i ∧ u i ≤ max 0 (x i) := conf i
      have h1 := cv i
      have h2 := cw i
      simp only [Pi.sub_apply] at h2
      omega
    rw [e] at dub
    exact nz (add_left_cancel (show W *ᵥ u + W *ᵥ u = W *ᵥ u + 0 from by rw [add_zero]; exact dub.symm))

theorem splittingFromLongestPartitions_aux_longestSplitting : LongestSplitting := by
  intro r L ε _ hL hε _
  obtain ⟨B,hB,sol⟩ := splittingFromLongestPartitions_aux_split_bound r hL hε
  exact ⟨B,hB,fun Y W h => ⟨sol Y W h,splittingFromLongestPartitions_aux_graverLength (sol Y W h) hB⟩⟩

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

open Matrix Finset Gain
open private primitive_dvd half_gain conformal_sum from GroupOptimization.DeltaModularIP.Shared.Gain.FiberCode

variable {N h r a B : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {γ : Fin N → G}

theorem interpolationFromSplitting_aux_blocks (ha : Fintype.card G ≤ a) (split : Splits T W B)
    {u : Fin N → ℤ} (hT : T *ᵥ u = 0) (hγ : Gain.label γ u = 0) (hw : W *ᵥ u ≠ 0) :
    ∃ (p q : Fin r → ℤ) (k : ℕ) (s : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ),
      q ⬝ᵥ p = 1 ∧ W *ᵥ u = ((∑ i ∈ s, w i : ℕ) : ℤ) • p ∧
      (∀ i ∈ s, 1 ≤ w i ∧ w i ≤ a * B) ∧
      ∀ d ⊆ s, ∃ v, T *ᵥ v = 0 ∧ Gain.label γ v = 0 ∧ W *ᵥ v = ((∑ i ∈ d, w i : ℕ) : ℤ) • p ∧
        ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i) := by
  obtain ⟨p, q, k, v, b, hqp, hsum, hv⟩ := split u hT hw
  have hlabels : ∑ i, Gain.label γ (v i) = 0 := by rw [← label_sum, hsum, hγ]
  obtain ⟨s, hd, hu, hb⟩ := zero_blocks univ (fun i => Gain.label γ (v i)) hlabels
  let w (e : Finset (Fin k)) := ∑ i ∈ e, b i
  have gain (d : Finset (Finset (Fin k))) (hds : d ⊆ s) :
      W *ᵥ (∑ i ∈ d.biUnion id, v i) = ((∑ i ∈ d, w i : ℕ) : ℤ) • p := by
    have he : ∑ i ∈ d, w i = ∑ i ∈ d.biUnion id, b i := by
      rw [sum_biUnion (hd.subset (coe_subset.mpr hds))]
      rfl
    rw [he, mulVec_sum, Nat.cast_sum, sum_smul]
    exact sum_congr rfl fun i _ => (hv i).2.1
  refine ⟨p, q, k, s, w, hqp, ?_, ?_, ?_⟩
  · simpa only [hu, hsum] using gain s (Subset.refl _)
  · intro e he
    obtain ⟨hne, hc, _⟩ := hb e he
    refine ⟨sum_pos (f := b) (fun i _ => (hv i).2.2.1.1) hne, ?_⟩
    calc
      w e ≤ ∑ _i ∈ e, B := sum_le_sum (fun i _ => (hv i).2.2.1.2)
      _ = e.card * B := by rw [sum_const]; rfl
      _ ≤ a * B := Nat.mul_le_mul_right B (hc.trans ha)
  · intro d hds
    refine ⟨_, ?_, ?_, gain d hds, conformal_sum hsum (fun i => (hv i).2.2.2) _⟩
    · rw [mulVec_sum]
      exact sum_eq_zero fun i _ => (hv i).1
    · rw [label_sum, sum_biUnion (hd.subset (coe_subset.mpr hds))]
      exact sum_eq_zero fun e he => (hb e (hds he)).2.2

theorem interpolationFromSplitting_aux_halves (ha : Fintype.card G ≤ a) (hB : 0 < B) (split : Splits T W B) :
    Halves T W γ (a * B * (a * B).factorial) := by
  intro u z hT hγ hW
  by_cases hz : W *ᵥ u = 0
  · refine ⟨0, mulVec_zero T, label_zero γ, ?_, fun j => ⟨min_le_left _ _, le_max_left _ _⟩⟩
    rw [mulVec_zero]
    apply half_gain
    rw [smul_zero, ← hW, hz]
  obtain ⟨p, q, k, s, w, hp, ht, hw, hs⟩ := interpolationFromSplitting_aux_blocks ha split hT hγ hz
  have hK := Nat.mul_pos (Fintype.card_pos.trans_le ha) hB
  obtain ⟨d, hd, he⟩ := half_lots s w hK hw dvd_rfl (Nat.mul_pos hK (Nat.factorial_pos _))
    (primitive_dvd hp (ht.symm.trans hW))
  obtain ⟨v, ht', hg, hw', hbox⟩ := hs d hd
  refine ⟨v, ht', hg, ?_, hbox⟩
  rw [hw']
  apply half_gain
  rw [← mul_smul, ← hW, ht, ← he, Nat.cast_mul, Nat.cast_ofNat]

theorem interpolationFromSplitting_aux_transfer (ha : Fintype.card G ≤ a) (split : Splits T W B)
    {u : Fin N → ℤ} {z : Fin r → ℤ} {n : ℤ}
    (hn : n ≠ 0) (hT : T *ᵥ u = 0) (hγ : Gain.label γ u = 0) (hW : W *ᵥ u = n • z) :
    ∃ v, T *ᵥ v = 0 ∧ Gain.label γ v = 0 ∧ W *ᵥ v = ((a * B * (a * B).factorial : ℕ) : ℤ) • z := by
  by_cases hz : W *ᵥ u = 0
  · have he : z = 0 := (smul_eq_zero.mp (hW.symm.trans hz)).resolve_left hn
    exact ⟨0, mulVec_zero T, label_zero γ, by rw [he, mulVec_zero, smul_zero]⟩
  obtain ⟨p, q, k, s, w, hp, ht, hw, hs⟩ := interpolationFromSplitting_aux_blocks ha split hT hγ hz
  have hnz : s.Nonempty := by
    by_contra h
    apply hz
    simpa [not_nonempty_iff_eq_empty.mp h] using ht
  obtain ⟨i, hi⟩ := hnz
  obtain ⟨v, ht', hg, hw', _⟩ := hs {i} (singleton_subset_iff.mpr hi)
  rw [sum_singleton] at hw'
  obtain ⟨j, hj⟩ := (Nat.dvd_factorial (hw i hi).1 (hw i hi).2).trans
    (Nat.dvd_mul_left (a * B).factorial (a * B))
  have hz' : z = (q ⬝ᵥ z) • p := by
    have e := congrArg (fun x => q ⬝ᵥ x) (hW.symm.trans ht)
    simp only [dotProduct_smul, hp, smul_eq_mul, mul_one] at e
    apply smul_right_injective _ hn
    change n • z = n • (q ⬝ᵥ z) • p
    rw [← mul_smul, e, ← hW, ht]
  refine ⟨(q ⬝ᵥ z) • (j : ℤ) • v, ?_, ?_, ?_⟩
  · rw [mulVec_smul, mulVec_smul, ht', smul_zero, smul_zero]
  · rw [label_smul, label_smul, hg, smul_zero, smul_zero]
  · rw [mulVec_smul, mulVec_smul, hw', ← mul_smul (j : ℤ), mul_comm (j : ℤ),
      ← Nat.cast_mul, ← hj, smul_comm, ← hz']

end GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof.Lattice

open Gain.Site
open private compact from GroupOptimization.DeltaModularIP.Shared.Gain.SiteConvexity
open private energy_eq from GroupOptimization.DeltaModularIP.Shared.Gain.SiteConvexity

variable {r m : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin r → ℤ}
  {z y : Fin r → ℤ} {w u : ι → ℝ}

def gap (m : ℕ) (F : (Fin r → ℤ) → ℝ) (v : ι → Fin r → ℤ) (z : Fin r → ℤ) (w : ι → ℝ) :=
  (m : ℝ) * F z - ∑ i, w i * (F ((m : ℤ) • v i) : ℝ)

def Optimal (m : ℕ) (F : (Fin r → ℤ) → ℝ) (v : ι → Fin r → ℤ)
    (z : Fin r → ℤ) (w : ι → ℝ) : Prop :=
  Feasible m v z w ∧ ∀ y u, Feasible m v y u →
    gap m F v y u ≤ gap m F v z w ∧
    (gap m F v y u = gap m F v z w → energy u ≤ energy w)

theorem interpolationFromSplitting_aux_exists_optimal (F : (Fin r → ℤ) → ℝ) (h : Feasible m v z w) :
    ∃ y u, Optimal m F v y u := by
  let g := fun p : (Fin r → ℤ) × (ι → ℝ) => gap m F v p.1 p.2
  let e := fun p : (Fin r → ℤ) × (ι → ℝ) => energy p.2
  have hf : Continuous (fun p : (Fin r → ℤ) × (ι → ℝ) => (F p.1 : ℝ)) :=
    (continuous_of_discreteTopology (f := fun u => (F u : ℝ))).comp continuous_fst
  have hg : Continuous g := (continuous_const.mul hf).sub
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      continuous_const)
  have he : Continuous e := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).pow 2
  obtain ⟨p, hp, hmax⟩ := (compact m v).exists_isMaxOn ⟨(z,w), h⟩ hg.continuousOn
  have hc := (compact m v).inter_right (isClosed_eq hg (continuous_const (y := g p)))
  obtain ⟨q, ⟨hq, heq⟩, hbest⟩ := hc.exists_isMaxOn ⟨p, hp, rfl⟩ he.continuousOn
  change g q = g p at heq
  refine ⟨q.1, q.2, hq, fun y u hy => ?_⟩
  change g (y,u) ≤ g q ∧ (g (y,u) = g q → e (y,u) ≤ e q)
  rw [heq]
  exact ⟨hmax hy, fun h' => hbest ⟨hy, h'⟩⟩

variable {F : (Fin r → ℤ) → ℝ}

theorem Optimal.interpolationFromSplitting_aux_rigid (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hu : Feasible m v y u) (hle : ∀ i, u i ≤ 2 * w i) : u = w := by
  let b := fun i => 2 * w i - u i
  let x := (2 : ℤ) • z - y
  obtain ⟨h₁, e₁⟩ := h.2 y u hu
  obtain ⟨h₂, e₂⟩ := h.2 x b (h.1.reflect hu hle)
  have hg : 2 * gap m F v z w ≤ gap m F v y u + gap m F v x b := by
    have hc : 2 * (F z : ℝ) ≤ (F x : ℝ) + F y := by
      exact hm x y z ⟨b, h.1.reflect hu hle⟩ ⟨u, hu⟩ ⟨w, h.1⟩ (sub_add_cancel _ _)
    have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)
    unfold gap b
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact energy_eq (e₁ (by linarith)) (e₂ (by linarith))

private theorem Optimal.interpolationFromSplitting_aux_small_others (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    {i : ι} (hi : 1 ≤ w i) (j : ι) (hne : j ≠ i) : w j < 1 := by
  classical
  by_contra! hj
  let u := fun k => w k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hu : Feasible m v (z + v i - v j) u := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have := h.1.1 k
      unfold u
      split_ifs with hki hkj <;> subst_vars <;> linarith
    · simp [u, Finset.sum_sub_distrib, Finset.sum_add_distrib, h.1.2.1]
    · intro l
      simp [u, sub_mul, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.1.2.2]
  have hle (k) : u k ≤ 2 * w k := by
    have := h.1.1 k
    unfold u
    split_ifs with hki hkj <;> subst_vars <;> linarith
  have he := congrFun (h.interpolationFromSplitting_aux_rigid hm hu hle) i
  simp [u, Ne.symm hne] at he

private theorem Optimal.interpolationFromSplitting_aux_heavy (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 4 ≤ m) (hc : 2 * Fintype.card ι ≤ m + 2) :
    ∃ i, (m : ℝ) ≤ 2 * w i := by
  classical
  have hc' : 2 * (Fintype.card ι : ℝ) ≤ m + 2 := by exact_mod_cast hc
  have hp' : 4 ≤ (m : ℝ) := by exact_mod_cast hp
  have hx : ∃ i, 1 ≤ w i := by
    by_contra! hn
    have hs : ∑ i, w i ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hn i).le
    rw [h.1.2.1] at hs
    simp at hs
    linarith
  obtain ⟨i, hi⟩ := hx
  have hs : ∑ k, w k ≤ ∑ k, ((1 : ℝ) + if k = i then w i - 1 else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = i
    · subst k
      simp only [ite_true]
      linarith
    · simpa [hk] using (h.interpolationFromSplitting_aux_small_others hm hi k hk).le
  rw [h.1.2.1, Finset.sum_add_distrib] at hs
  simp at hs
  exact ⟨i, by linarith⟩

theorem Optimal.interpolationFromSplitting_aux_gap_nonpos (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 4 ≤ m) (hc : 2 * Fintype.card ι ≤ m + 2) : gap m F v z w ≤ 0 := by
  classical
  obtain ⟨i, hi⟩ := h.interpolationFromSplitting_aux_heavy hm hp hc
  let u : ι → ℝ := fun j => if j = i then m else 0
  have hu : Feasible m v ((m : ℤ) • v i) u := by
    refine ⟨fun j => by unfold u; split <;> positivity, by simp [u], ?_⟩
    intro l
    simp [u, ite_mul]
  have he : u = w := h.interpolationFromSplitting_aux_rigid hm hu (by
    intro j
    by_cases hj : j = i
    · simpa [u, hj] using hi
    · simpa [u, hj] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (h.1.1 j))
  have hz : z = (m : ℤ) • v i := by
    funext l
    apply Int.cast_injective (α := ℝ)
    rw [← h.1.2.2, ← hu.2.2, he]
  rw [hz, ← he]
  simp [gap, u, ite_mul]

theorem interpolationFromSplitting_aux_bound (hw : Feasible m v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 4 ≤ m) (hc : 2 * Fintype.card ι ≤ m + 2) :
    (m : ℝ) * F z ≤ ∑ i, w i * F ((m : ℤ) • v i) := by
  obtain ⟨y, a, h⟩ := interpolationFromSplitting_aux_exists_optimal F hw
  exact sub_nonpos.mp ((h.2 _ _ hw).1.trans (h.interpolationFromSplitting_aux_gap_nonpos hm hp hc))

end GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof.Lattice

namespace GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

open Matrix Finset Gain Gain.Site

variable {ι : Type} [Fintype ι]

private theorem interpolationFromSplitting_aux_clear (w : ι → ℝ) :
    ∃ (n : ℤ) (d : ι → ℤ), 0 < n ∧
      ∀ (v : ι → ℤ) (z : ℤ), ∑ i, w i * (v i : ℝ) = (z : ℝ) →
      ∑ i, d i * v i = n * z := by
  let f := Algebra.linearMap ℚ ℝ
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective hf
  have h1 : L 1 = 1 := by simpa [f] using LinearMap.congr_fun hL 1
  let q := fun i => L (w i)
  let n := ∏ i, (q i).den
  have hn : 0 < n := prod_pos fun i _ => (q i).den_pos
  have den (i) : ∃ d : ℤ, (d : ℚ) = n * q i := by
    obtain ⟨k, hk⟩ := show (q i).den ∣ n from dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(k : ℤ) * (q i).num, ?_⟩
    have eq := (div_eq_iff (by exact_mod_cast (q i).den_pos.ne' : ((q i).den : ℚ) ≠ 0)).mp
      (Rat.num_div_den (q i))
    rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, eq]
    ring
  choose d hd using den
  refine ⟨n, d, by exact_mod_cast hn, ?_⟩
  intro v z he
  have h : ∑ i, q i * (v i : ℚ) = (z : ℚ) := by
    have h' : ∑ i, v i • w i = z • (1 : ℝ) := by
      simpa only [zsmul_eq_mul, mul_one, mul_comm] using he
    apply_fun L at h'
    simp only [map_sum, map_zsmul, h1] at h'
    simpa only [zsmul_eq_mul, mul_one, mul_comm, q] using h'
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, Int.cast_mul, hd, Int.cast_natCast, mul_assoc, ← mul_sum, h]

variable {N h r a B m H : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {v : ι → Fin r → ℤ} {x : ι → Fin N → ℤ}

theorem interpolationFromSplitting_aux_reach (ha : Fintype.card G ≤ a) (split : Splits T W B)
    (hm : m = a * B * (a * B).factorial) (hm' : 0 < m) (hH : 0 < H)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    {z : Fin r → ℤ} {w : ι → ℝ} (hw : Feasible H v z w) :
    ∃ y, Site T W γ m f t g z y := by
  have hι : Nonempty ι := by
    by_contra! h
    have e := hw.2.1
    simp at e
    exact (Nat.cast_ne_zero.mpr hH.ne') e.symm
  obtain ⟨i⟩ := hι
  obtain ⟨n, d, hn, hd⟩ := interpolationFromSplitting_aux_clear w
  have hd1 : ∑ k, d k = n * H := by
    simpa using hd (fun _ => 1) H (by simpa using hw.2.1)
  have hd2 : ∑ k, d k • v k = n • z := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hd (fun k => v k j) (z j) (hw.2.2 j)
  let u := ∑ k, d k • (x k - x i)
  have hu : T *ᵥ u = 0 := by
    unfold u
    rw [mulVec_sum]
    exact sum_eq_zero fun k _ => by rw [mulVec_smul, mulVec_sub, (hx k).1, (hx i).1,
      sub_self, smul_zero]
  have hγ : Gain.label γ u = 0 := by
    unfold u
    rw [label_sum]
    exact sum_eq_zero fun k _ => by rw [label_smul, label_sub, (hx k).2.1, (hx i).2.1,
      sub_self, smul_zero]
  have hW : W *ᵥ u = ((m : ℤ) * H * n) • (z - (H : ℤ) • v i) := by
    calc
      W *ᵥ u = ∑ k, (m : ℤ) • (H : ℤ) • (d k • v k - d k • v i) := by
        unfold u
        rw [mulVec_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mulVec_smul, mulVec_sub, (hx k).2.2, (hx i).2.2, add_sub_add_left_eq_sub,
          ← smul_sub, ← smul_sub, smul_comm (d k), smul_comm (d k), smul_sub (d k)]
      _ = _ := by
        rw [← smul_sum, ← smul_sum, sum_sub_distrib, ← sum_smul, hd1, hd2,
          mul_smul n, ← smul_sub, ← mul_smul, ← mul_smul]
  obtain ⟨p, hp, hl, hg⟩ := interpolationFromSplitting_aux_transfer ha split (by positivity) hu hγ hW
  rw [← hm] at hg
  refine ⟨x i + p, ?_, ?_, ?_⟩
  · rw [mulVec_add, (hx i).1, hp, add_zero]
  · rw [label_add, (hx i).2.1, hl, add_zero]
  · rw [mulVec_add, (hx i).2.2, hg, smul_sub, add_assoc, add_sub_cancel]

end GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

open Matrix Finset Gain Gain.Site
open private positive_part from GroupOptimization.DeltaModularIP.Shared.Gain.FiberCode

variable {ι : Type} [Fintype ι] {N h r m H : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {v : ι → Fin r → ℤ} {x : ι → Fin N → ℤ} {w : ι → ℝ} {z : Fin r → ℤ}

private theorem interpolationFromSplitting_aux_interpolate_local
    (hH : 4 ≤ H) (hc : 2 * Fintype.card ι ≤ H + 2)
    (hh : Halves T W γ m)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    (A : (Fin N → ℤ) → Prop) (p : (Fin N → ℤ) → ℝ)
    (hA : ∀ i, A (x i))
    (ha : ∀ z, (∃ u, Feasible H v z u) →
      ∃ y, Site T W γ m f t g z y ∧ A y ∧
        ∀ y', Site T W γ m f t g z y' → A y' → p y ≤ p y')
    (hb : ∀ a b c d, A a → A b → c + d = a + b →
      (∀ i, min (a i) (b i) ≤ c i ∧ c i ≤ max (a i) (b i)) →
        A c ∧ A d ∧ p c + p d ≤ p a + p b)
    (hw : Feasible H v z w) :
    ∃ y, Site T W γ m f t g z y ∧ A y ∧ (H : ℝ) * p y ≤ ∑ i, w i * p (x i) := by
  classical
  choose! y hy hAy hymin using ha
  let F := fun a => p (y a)
  have hmid (a b c : Fin r → ℤ) (ha : ∃ u, Feasible H v a u)
      (hb' : ∃ u, Feasible H v b u) (hc' : ∃ u, Feasible H v c u) (he : a + b = (2 : ℤ) • c) :
      2 * F c ≤ F a + F b := by
    obtain ⟨l, u, hl, hu, heq, hin⟩ := (hy a ha).midpoint (hy b hb') hh he
    obtain ⟨hl', hu', hp⟩ := hb _ _ _ _ (hAy _ ha) (hAy _ hb') heq hin
    rw [two_mul]
    exact (add_le_add (hymin _ hc' _ hl hl') (hymin _ hc' _ hu hu')).trans hp
  refine ⟨y z, hy z ⟨w,hw⟩, hAy z ⟨w,hw⟩, (Lattice.interpolationFromSplitting_aux_bound hw hmid hH hc).trans ?_⟩
  apply sum_le_sum
  intro i _
  have hi : Feasible H v ((H : ℤ) • v i) (fun j => if j = i then H else 0) := by
    refine ⟨fun j => by dsimp; split <;> positivity, by simp, fun j => ?_⟩
    simp [ite_mul]
  exact mul_le_mul_of_nonneg_left (hymin _ ⟨_,hi⟩ _ (hx i) (hA i)) (hw.1 i)

private def dist (l u y : Fin N → ℤ) : ℤ :=
  ∑ i, (max (l i - y i) 0 + max (y i - u i) 0)

private theorem interpolationFromSplitting_aux_dist_nonneg (l u y : Fin N → ℤ) : 0 ≤ dist l u y :=
  sum_nonneg fun _ _ => add_nonneg (le_max_right ..) (le_max_right ..)

private theorem interpolationFromSplitting_aux_dist_zero {l u y : Fin N → ℤ} : dist l u y = 0 ↔ y ∈ Set.Icc l u := by
  unfold dist
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (le_max_right ..) (le_max_right ..))]
  constructor
  · intro he
    have bounds (i : Fin N) : l i ≤ y i ∧ y i ≤ u i := by
      have hi : max (l i - y i) 0 + max (y i - u i) 0 = 0 := he i (mem_univ _)
      omega
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · rintro ⟨hl, hu⟩ i _
    have hlo : l i ≤ y i := hl i
    have hup : y i ≤ u i := hu i
    change max (l i - y i) 0 + max (y i - u i) 0 = 0
    omega

private theorem interpolationFromSplitting_aux_dist_between (l u a b c d : Fin N → ℤ) (he : c + d = a + b)
    (hd : ∀ i, min (a i) (b i) ≤ c i ∧ c i ≤ max (a i) (b i)) :
    dist l u c + dist l u d ≤ dist l u a + dist l u b := by
  unfold dist
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hs : c i + d i = a i + b i := congrFun he i
  have := hd i
  rw [add_add_add_comm, add_add_add_comm (max (l i - a i) 0)]
  exact add_le_add (positive_part (by omega) (by omega) (by omega))
    (positive_part (by omega) (by omega) (by omega))

private theorem interpolationFromSplitting_aux_reach_box
    (hH : 4 ≤ H) (hc : 2 * Fintype.card ι ≤ H + 2)
    (hh : Halves T W γ m)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    {l u : Fin N → ℤ} (hbox : ∀ i, x i ∈ Set.Icc l u)
    (hr : ∀ z, (∃ w, Feasible H v z w) → ∃ y, Site T W γ m f t g z y)
    (hw : Feasible H v z w) :
    ∃ y, Site T W γ m f t g z y ∧ y ∈ Set.Icc l u := by
  obtain ⟨y, hy, _, hle⟩ := interpolationFromSplitting_aux_interpolate_local hH hc hh hx (fun _ => True)
    (fun y => (dist l u y : ℝ)) (fun _ => trivial) (by
      intro a ha
      obtain ⟨b, hb⟩ := hr a ha
      let P := fun c => ∃ y, Site T W γ m f t g a y ∧ c = dist l u y
      have hbd : ∃ b, ∀ c, P c → b ≤ c := by
        refine ⟨0, ?_⟩
        rintro c ⟨y, _, rfl⟩
        exact interpolationFromSplitting_aux_dist_nonneg _ _ _
      obtain ⟨c, ⟨y, hy, rfl⟩, hmin⟩ := Int.exists_least_of_bdd hbd ⟨_, b, hb, rfl⟩
      exact ⟨y, hy, trivial, fun b hb _ => Int.cast_le.mpr (hmin _ ⟨b, hb, rfl⟩)⟩)
    (by
      intro a b c d _ _ he hi
      refine ⟨trivial, trivial, ?_⟩
      exact_mod_cast interpolationFromSplitting_aux_dist_between l u a b c d he hi) hw
  refine ⟨y, hy, interpolationFromSplitting_aux_dist_zero.mp ?_⟩
  have he (i) := interpolationFromSplitting_aux_dist_zero.mpr (hbox i)
  simp only [he, Int.cast_zero, mul_zero, sum_const_zero] at hle
  have hp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  exact le_antisymm (Int.cast_nonpos.mp (nonpos_of_mul_nonpos_right hle hp)) (interpolationFromSplitting_aux_dist_nonneg ..)

theorem interpolationFromSplitting_aux_price_box
    (hH : 4 ≤ H) (hc : 2 * Fintype.card ι ≤ H + 2)
    (hh : Halves T W γ m)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    {l u : Fin N → ℤ} (hbox : ∀ i, x i ∈ Set.Icc l u)
    (hr : ∀ z, (∃ w, Feasible H v z w) → ∃ y, Site T W γ m f t g z y)
    (hw : Feasible H v z w) (c : Fin N → ℝ) :
    ∃ y, Site T W γ m f t g z y ∧ y ∈ Set.Icc l u ∧
      (H : ℝ) * (c ⬝ᵥ fun j => (y j : ℝ)) ≤ ∑ i, w i * (c ⬝ᵥ fun j => (x i j : ℝ)) := by
  classical
  let p := fun y : Fin N → ℤ => (c ⬝ᵥ fun j => (y j : ℝ))
  refine interpolationFromSplitting_aux_interpolate_local hH hc hh hx (fun y => y ∈ Set.Icc l u) p hbox ?_ ?_ hw
  · rintro a ⟨b,hb⟩
    obtain ⟨y, hy, hin⟩ := interpolationFromSplitting_aux_reach_box hH hc hh hx hbox hr hb
    have fin : {y | Site T W γ m f t g a y ∧ y ∈ Set.Icc l u}.Finite :=
      (Set.Finite.pi (fun i => Set.finite_Icc (l i) (u i))).subset
        fun y h i _ => ⟨h.2.1 i, h.2.2 i⟩
    obtain ⟨y', hy', hmin⟩ := fin.toFinset.exists_min_image p
      ⟨y, fin.mem_toFinset.mpr ⟨hy, hin⟩⟩
    obtain ⟨ht, hb'⟩ := fin.mem_toFinset.mp hy'
    exact ⟨y', ht, hb', fun b h h' => hmin _ (fin.mem_toFinset.mpr ⟨h,h'⟩)⟩
  · intro a b y y' ha hb he hi
    have hd := interpolationFromSplitting_aux_dist_between l u a b y y' he hi
    rw [interpolationFromSplitting_aux_dist_zero.mpr ha, interpolationFromSplitting_aux_dist_zero.mpr hb] at hd
    have h1 := interpolationFromSplitting_aux_dist_nonneg l u y
    have h2 := interpolationFromSplitting_aux_dist_nonneg l u y'
    refine ⟨interpolationFromSplitting_aux_dist_zero.mp (by omega), interpolationFromSplitting_aux_dist_zero.mp (by omega), le_of_eq ?_⟩
    unfold p
    rw [← dotProduct_add, ← dotProduct_add]
    congr 1
    funext j
    simp only [Pi.add_apply]
    exact_mod_cast (show y j + y' j = a j + b j from congrFun he j)

end GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

open Matrix Gain Gain.Site

theorem interpolationFromSplitting_aux_priced {N h r a B H : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (hr : 0 < r) (ha : Fintype.card G ≤ a) (hB : 0 < B) (split : Splits T W B)
    (hscale : 2 * (r + 1) ≤ H) :
    PricedAt T W γ (H * (a * B * (a * B).factorial)) := by
  intro l u f t g c ι _ x w _ hx hp hw mean
  let m := a * B * (a * B).factorial
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB)
    (Nat.factorial_pos _)
  have hH : 0 < H := by omega
  choose v hv using fun i => (hx i).2.2.2
  have hs (i : ι) : Site T W γ m f t g ((H : ℤ) • v i) (x i) := by
    refine ⟨(hx i).2.1, (hx i).2.2.1, ?_⟩
    rw [hv, ← mul_smul, mul_comm (m : ℤ), ← Nat.cast_mul]
  have hmean (j : Fin r) : ∑ i, w i * (v i j : ℝ) = 0 :=
    centered (v := fun i => v i j) (u := fun i => (W *ᵥ x i) j)
      (Nat.mul_pos hH hm) hw (mean j) fun i => congrFun (hv i) j
  let p := fun i => c ⬝ᵥ (fun j => (x i j : ℝ))
  obtain ⟨κ, _, k, b, hc, hb, hsum, he, he'⟩ := sparse v p w hp hw
  have hzero : Feasible H (v ∘ k) 0 (fun i => (H : ℝ) * b i) := by
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) (hb i), ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, mul_one]
    · intro j
      simp [mul_assoc, ← Finset.mul_sum, he, hmean]
  have hsites (i) : Site T W γ m f t g ((H : ℤ) • (v ∘ k) i) ((x ∘ k) i) := hs (k i)
  obtain ⟨y, ⟨hy, hg, ht⟩, hyb, hle⟩ := interpolationFromSplitting_aux_price_box (by omega)
    (by omega) (interpolationFromSplitting_aux_halves ha hB split) hsites (fun i => (hx (k i)).1)
    (fun _ h => interpolationFromSplitting_aux_reach ha split rfl hm hH hsites h.choose_spec) hzero c
  rw [smul_zero, add_zero] at ht
  refine ⟨y, hyb, hy, hg, ht, ?_⟩
  change c ⬝ᵥ _ ≤ ∑ i, w i * p i
  rw [← he']
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hH : (0 : ℝ) < H)
  rw [Finset.mul_sum]
  simp only [mul_assoc] at hle
  exact hle

end GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationInWideResidueClass_aux_Proof

open Gain Matrix integerPointsInWidePolytopes_aux_Proof interpolationFromSplitting_aux_Proof

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def attainable (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (l u : Fin N → ℤ) (f : Fin h → ℤ) (g : G) : Set (Fin r → ℤ) :=
  {z | ∃ x ∈ Set.Icc l u, T *ᵥ x = f ∧ Gain.label γ x = g ∧ W *ᵥ x = z}

def grid (t : Fin r → ℤ) (S : ℕ) : Set (Fin r → ℤ) :=
  {z | ∃ p : Fin r → ℤ, z = t + (S : ℤ) • p}

def cushion (P : Set (Fin r → ℝ)) (η : ℝ) : Set (Fin r → ℝ) :=
  {v | ∃ x ∈ P, ∃ y ∈ P, v = η • (x - y)}

def ResidueAttainment : Prop :=
  ∀ {N h r a B : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G), 0 < r → Fintype.card G ≤ a → 0 < B → Splits T W B →
    ∀ (l u : Fin N → ℤ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G) (ℓ : ℕ),
    (∀ j, l j ≤ u j) → 0 < ℓ →
    let S := interpolationFromSplitting_aux_Proof.period r a B
    let J := ℓ * S + S + 1
    let η := ((S : ℝ) + 1) / (ℓ * (S : ℝ))
    let A := attainable T W γ l u f g
    let R := realGain '' (A ∩ grid t S)
    let K := convexHull ℝ (realGain '' A)
    let P := convexHull ℝ R
    let C := cushion P η
    R.Nonempty → Wide R (S * (J : ℝ) * flatConstant r) →
      (∀ w ∈ K, ∃ y ∈ P, ∃ v ∈ C, w = y + v) ∧
      (∀ z ∈ grid t S, (∀ v ∈ C, realGain z + v ∈ K) → z ∈ A)

open private image_hull wide_image from GroupOptimization.DeltaModularIP.Shared.Gain.ScaledFace

variable {r S J : ℕ} {R : Set (Fin r → ℝ)}

theorem interpolationInWideResidueClass_aux_hit (fin : R.Finite) (ne : R.Nonempty) (rat : RationalPoints R)
    (hs : 0 < S) (hj : 0 < J)
    (hw : Wide R (S * (J : ℝ) * flatConstant r)) (u : Fin r → ℤ) :
    ∃ p : Fin r → ℤ, realGain (u + ((S * J : ℕ) : ℤ) • p) ∈ convexHull ℝ R := by
  let D := (S : ℝ) * J
  have hd : 0 < D := by unfold D; positivity
  let b := D⁻¹ • -realGain u
  let F := fun y : Fin r → ℝ => b + D⁻¹ • y
  have rq : RationalPoints (F '' R) := by
    rintro _ ⟨x,hx,rfl⟩ j
    obtain ⟨q,hq⟩ := rat x hx j
    refine ⟨((S : ℚ) * J)⁻¹ * (-(u j : ℚ)) + ((S : ℚ) * J)⁻¹ * q, ?_⟩
    simp [F, b, D, realGain, hq]
  have wide : Wide R (flatConstant r / D⁻¹) := by rw [div_inv_eq_mul, mul_comm]; exact hw
  obtain ⟨p,hp⟩ := integerPointsInWidePolytopes_aux_elementaryFlat r (F '' R) (fin.image F) (ne.image F) rq
    (wide_image (inv_pos.mpr hd) wide b)
  obtain ⟨y,hy,h⟩ := image_hull R b D⁻¹ hp
  have he : D • realGain p = -realGain u + y := by
    rw [← h, smul_add]
    unfold b
    rw [smul_inv_smul₀ hd.ne', smul_inv_smul₀ hd.ne']
  have eq : realGain (u + ((S * J : ℕ) : ℤ) • p) = realGain u + D • realGain p := by
    ext
    simp [realGain, D]
  exact ⟨p, by rw [eq,he,add_neg_cancel_left]; exact hy⟩

theorem interpolationInWideResidueClass_aux_thick_convex (η : ℝ) (R : Set (Fin r → ℝ)) :
    Convex ℝ {w | ∃ y ∈ convexHull ℝ R, ∃ v ∈ cushion (convexHull ℝ R) η, w = y + v} := by
  rintro _ ⟨x,hx,_,⟨x₁,hx₁,x₂,hx₂,rfl⟩,rfl⟩ _ ⟨y,hy,_,⟨y₁,hy₁,y₂,hy₂,rfl⟩,rfl⟩
    a b ha hb hs
  have cv := convex_convexHull ℝ R
  refine ⟨_,cv hx hy ha hb hs,_,⟨_,cv hx₁ hy₁ ha hb hs,_,cv hx₂ hy₂ ha hb hs,rfl⟩,?_⟩
  rw [smul_add,smul_add,add_add_add_comm,smul_comm a η,smul_comm b η,
    ← smul_add,smul_sub a,smul_sub b,sub_add_sub_comm]

theorem interpolationInWideResidueClass_aux_cancel_cushion (fin : R.Finite) (ne : R.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    {x : Fin r → ℝ}
    (inside : ∀ v ∈ cushion (convexHull ℝ R) η, ∃ y ∈ convexHull ℝ R,
      ∃ u ∈ cushion (convexHull ℝ R) η, x + v = y + u) : x ∈ convexHull ℝ R := by
  apply Hull.support fin
  intro c
  obtain ⟨u,hu,w,hw,_,top,low⟩ := Hull.extrema fin ne c
  have lin : IsLinearMap ℝ (fun z => c ⬝ᵥ z) :=
    ⟨dotProduct_add c,fun t z => dotProduct_smul t c z⟩
  have upper : ∀ y ∈ convexHull ℝ R, c ⬝ᵥ y ≤ c ⬝ᵥ u := fun _ hy =>
    convexHull_min (s := R) (fun z hz => top z hz) (convex_halfSpace_le lin (c ⬝ᵥ u)) hy
  obtain ⟨y,hy,_,⟨a,ha,b,hb,rfl⟩,he⟩ := inside _
    ⟨u,subset_convexHull ℝ R hu,w,subset_convexHull ℝ R hw,rfl⟩
  have e := congrArg (fun z => c ⬝ᵥ z) he
  simp only [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul] at e
  have h := mul_le_mul_of_nonneg_left (sub_le_sub (upper _ ha) (low _ hb)) hη
  exact ⟨u,hu, by linarith [upper _ hy]⟩

end GroupOptimization.DeltaModularIP.Shared.interpolationInWideResidueClass_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationInWideResidueClass_aux_Proof

open Matrix Gain interpolationFromSplitting_aux_Proof

variable {N h r a B S ℓ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {γ : Fin N → G}
  {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G} {l u : Fin N → ℤ}

private theorem interpolationInWideResidueClass_aux_move_part (ha : Fintype.card G ≤ a) (hB : 0 < B) (sp : Splits T W B)
    (hS : a * B * (a * B).factorial ≤ S) (hd : (a * B).factorial ∣ S)
    {x : Fin N → ℤ} {z : Fin r → ℤ} (hx : T *ᵥ x = 0) (hγ : Gain.label γ x = 0)
    (hW : W *ᵥ x = ((ℓ * S + S + 1 : ℕ) : ℤ) • z) :
    ∃ y, T *ᵥ y = 0 ∧ Gain.label γ y = 0 ∧ W *ᵥ y = ((ℓ * S : ℕ) : ℤ) • z ∧
      ∀ i, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i) := by
  let J := ℓ * S + S + 1
  have hJ : (0 : ℤ) < J := by unfold J; positivity
  by_cases hz : W *ᵥ x = 0
  · have he : z = 0 := (smul_eq_zero.mp (hW.symm.trans hz)).resolve_left hJ.ne'
    exact ⟨0, mulVec_zero T, label_zero γ, by rw [he, mulVec_zero, smul_zero],
      fun i => ⟨min_le_left .., le_max_left ..⟩⟩
  obtain ⟨p,q,k,s,w,hp,ht,hw,hs⟩ := interpolationFromSplitting_aux_blocks ha sp hx hγ hz
  have e := congrArg (fun x => q ⬝ᵥ x) (hW.symm.trans ht)
  simp only [dotProduct_smul, hp, smul_eq_mul, mul_one] at e
  have pos : 0 < ∑ i ∈ s, w i := Nat.pos_of_ne_zero (by
    intro h
    exact hz (by rw [ht, h, Nat.cast_zero, zero_smul]))
  have hq : 0 < q ⬝ᵥ z := by
    have h : 0 < (J : ℤ) * (q ⬝ᵥ z) := e.symm ▸ (show (0:ℤ) < (∑ i ∈ s, w i : ℕ) by
      exact_mod_cast pos)
    exact pos_of_mul_pos_right h hJ.le
  let d := (q ⬝ᵥ z).toNat
  have eq : (d : ℤ) = q ⬝ᵥ z := Int.toNat_of_nonneg hq.le
  have hd' : 0 < d := by omega
  have et : ∑ i ∈ s, w i = J * d := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul,eq]
    exact e.symm
  have hz' : z = (d : ℤ) • p := by
    apply smul_right_injective _ hJ.ne'
    change (J : ℤ) • z = (J : ℤ) • (d : ℤ) • p
    rw [← mul_smul, ← Nat.cast_mul, ← et, ← ht]
    exact hW.symm
  obtain ⟨o, ho⟩ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd ℓ) d
  rw [mul_comm (a * B).factorial] at ho
  have big : a * B * (a * B).factorial + o * (a * B).factorial ≤ ∑ i ∈ s, w i := by
    rw [← ho, et]
    have hle := hS.trans (Nat.le_mul_of_pos_right S hd')
    unfold J
    rw [Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨D,hD,hDs⟩ := lots s w (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB) hw o big
  obtain ⟨y,hy,hg,hwy,box⟩ := hs D hD
  exact ⟨y,hy,hg, by rw [hwy,hDs,← ho,Nat.cast_mul,mul_smul,← hz'],box⟩

theorem interpolationInWideResidueClass_aux_move (ha : Fintype.card G ≤ a) (hB : 0 < B) (sp : Splits T W B)
    (hS : S = interpolationFromSplitting_aux_Proof.period r a B)
    {v w z : Fin r → ℤ} (hv : v ∈ attainable T W γ l u f g)
    (hw : w ∈ attainable T W γ l u f g) (hvw : w - v = ((ℓ * S + S + 1 : ℕ) : ℤ) • z) :
    v + ((ℓ * S : ℕ) : ℤ) • z ∈ attainable T W γ l u f g := by
  obtain ⟨x,hx,ht,hl,hv⟩ := hv
  obtain ⟨y,hy,ht',hl',hw⟩ := hw
  have hle : a * B * (a * B).factorial ≤ S := by
    rw [hS]
    exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 * (r + 1))
  have hd : (a * B).factorial ∣ S := by
    rw [hS]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  obtain ⟨d,hdT,hdg,hdW,box⟩ := interpolationInWideResidueClass_aux_move_part (ℓ := ℓ) (z := z) (x := y - x) (γ := γ) ha hB sp hle hd
    (by rw [mulVec_sub,ht',ht,sub_self]) (by rw [label_sub,hl',hl,sub_self])
    (by rw [mulVec_sub,hw,hv,hvw])
  refine ⟨x+d,?_,by rw [mulVec_add,ht,hdT,add_zero],by rw [label_add,hl,hdg,add_zero],?_⟩
  · refine ⟨fun i => ?_,fun i => ?_⟩ <;>
      have h := box i <;> have hx₁ : l i ≤ x i := hx.1 i <;> have hx₂ : x i ≤ u i := hx.2 i <;>
      have hy₁ : l i ≤ y i := hy.1 i <;> have hy₂ : y i ≤ u i := hy.2 i <;> simp only [Pi.sub_apply, Pi.add_apply] at h ⊢ <;> omega
  · rw [mulVec_add,hv,hdW]

omit [Fintype G] in
theorem interpolationInWideResidueClass_aux_closed_grid (solve : PricedAt T W γ S) (hlu : ∀ j, l j ≤ u j)
    {z : Fin r → ℤ} (hz : z ∈ grid t S)
    (hp : realGain z ∈ convexHull ℝ (realGain '' (attainable T W γ l u f g ∩ grid t S))) :
    z ∈ attainable T W γ l u f g := by
  obtain ⟨p,rfl⟩ := hz
  obtain ⟨ι, _, q, w, hq, _, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have rep (i : ι) : ∃ x : Fin N → ℤ, x ∈ Set.Icc l u ∧ T *ᵥ x = f ∧ Gain.label γ x = g ∧
      (∃ v : Fin r → ℤ, W *ᵥ x = t + (S : ℤ) • p + (S : ℤ) • v) ∧
      realGain (W *ᵥ x) = q i := by
    obtain ⟨a,⟨⟨x,hx,ht,hg,hu⟩,v,hv⟩,eq⟩ := hq ⟨i,rfl⟩
    exact ⟨x,hx,ht,hg,⟨v-p,by rw [hu,hv,smul_sub,add_assoc,add_sub_cancel]⟩,by rw [hu,eq]⟩
  choose x hx ht hg hu eq using rep
  have mean (j : Fin r) : ∑ i, w i * ((W *ᵥ x i) j : ℝ) = ((t + (S : ℤ) • p) j : ℝ) := by
    rw [← funext eq] at he
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realGain] using congrFun he j
  obtain ⟨y,hy,hty,hgy,hwy,_⟩ := solve l u f _ g 0 x w hlu
    (fun i => ⟨hx i,ht i,hg i,hu i⟩) (fun i => (hw i).le) hs mean
  exact ⟨y,hy,hty,hgy,hwy⟩

end GroupOptimization.DeltaModularIP.Shared.interpolationInWideResidueClass_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationInWideResidueClass_aux_Proof

open Gain Matrix integerPointsInWidePolytopes_aux_Proof interpolationFromSplitting_aux_Proof

private theorem interpolationInWideResidueClass_aux_displace {r ℓ S : ℕ} (hℓ : 0 < ℓ) (hS : 0 < S)
    {v w z : Fin r → ℤ} (he : w - v = ((ℓ * S + S + 1 : ℕ) : ℤ) • z) :
    let y := v + ((ℓ * S : ℕ) : ℤ) • z
    realGain w = realGain y + (((S : ℝ) + 1) / (ℓ * (S : ℝ))) • (realGain y - realGain v) := by
  rw [sub_eq_iff_eq_add.mp he]
  intro y
  funext i
  simp [realGain,y]
  field_simp
  ring

theorem interpolationInWideResidueClass_aux_residueAttainment : ResidueAttainment := by
  intro N h r a B G _ _ T W γ hr ha hB sp l u f t g ℓ hlu hℓ S J η A R K P C ne wide
  have hS : 0 < S :=
    Nat.mul_pos (by positivity : 0 < 2 * (r+1))
      (Nat.mul_pos (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB) (Nat.factorial_pos _))
  have hJ : 0 < J := by unfold J; positivity
  have fin : R.Finite := by
    have finbox : (Set.Icc l u).Finite :=
      (Set.Finite.pi (fun i => Set.finite_Icc (l i) (u i))).subset
        (fun _ h i _ => ⟨h.1 i,h.2 i⟩)
    refine Set.Finite.image _ ((finbox.image (fun x => W *ᵥ x)).subset ?_)
    rintro z ⟨⟨x,hx,_,_,he⟩,_⟩
    exact ⟨x,hx,he⟩
  have rat : RationalPoints R := by
    rintro _ ⟨p,_,rfl⟩ i
    exact ⟨(p i : ℚ), by simp [realGain]⟩
  have solve : PricedAt T W γ S := interpolationFromSplitting_aux_priced T W γ hr ha hB sp le_rfl
  have close : ∀ z ∈ grid t S, realGain z ∈ P → z ∈ A :=
    fun _ h hp => interpolationInWideResidueClass_aux_closed_grid solve hlu h hp
  have cover : ∀ w ∈ K, ∃ y ∈ P, ∃ v ∈ C, w = y + v := by
    suffices sub : realGain '' A ⊆ {w | ∃ y ∈ P, ∃ v ∈ C, w = y + v} from
      fun _ h => convexHull_min sub (interpolationInWideResidueClass_aux_thick_convex η R) h
    rintro _ ⟨w, hw, rfl⟩
    let u₀ := w + (J : ℤ) • (t - w)
    obtain ⟨p,hp⟩ := interpolationInWideResidueClass_aux_hit fin ne rat hS hJ wide u₀
    let v := u₀ + ((S * J : ℕ) : ℤ) • p
    have hv : v ∈ grid t S := by
      refine ⟨((ℓ + 1 : ℕ) : ℤ) • (t - w) + (J : ℤ) • p, ?_⟩
      funext i
      simp [v,u₀,J]
      ring
    let z := w - t - (S : ℤ) • p
    have he : w - v = (J : ℤ) • z := by
      funext i
      simp [v,u₀,z]
      ring
    let y := v + ((ℓ * S : ℕ) : ℤ) • z
    have hy : y ∈ A := interpolationInWideResidueClass_aux_move (ℓ := ℓ) ha hB sp rfl (close v hv hp) hw he
    have hg : y ∈ grid t S := by
      obtain ⟨q,hq⟩ := hv
      refine ⟨q + (ℓ : ℤ) • z, ?_⟩
      unfold y
      rw [hq, add_assoc, smul_add, Nat.cast_mul, mul_comm (ℓ : ℤ), mul_smul]
    have hpy : realGain y ∈ P := subset_convexHull ℝ R ⟨y,⟨hy,hg⟩,rfl⟩
    exact ⟨_,hpy,_,⟨_,hpy,_,hp,rfl⟩,interpolationInWideResidueClass_aux_displace hℓ hS he⟩
  refine ⟨cover,fun z hz hi => close z hz ?_⟩
  exact interpolationInWideResidueClass_aux_cancel_cushion fin ne (by unfold η; positivity : 0 ≤ η)
    (fun v hv => cover _ (hi v hv))

end GroupOptimization.DeltaModularIP.Shared.interpolationInWideResidueClass_aux_Proof
end
