import GroupOptimization.Circuits.Decomposition
import GroupOptimization.Corollaries.ErdosPosa
import GroupOptimization.DeltaModularIP.Shared.Gain.ScaledFace
import GroupOptimization.Positive.Transversal

/-! # Toggling a rounded signed union of parts

The negative positions can remove entries only from selected parts.
The positive positions can add entries only from the other parts.
This realizes the signed correction in the splitting argument.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r m c L : ℕ} {ε : ℝ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

private theorem union_bounds (hf : Partition T z f) (a : Fin m → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (j : Fin N) :
    0 ≤ SignedUnion f a j ∧ SignedUnion f a j ≤ z j := by
  have H (i) : 0 ≤ a i * f i j ∧ a i * f i j ≤ f i j := by
    rcases hf.binary i j with e | e <;> simp [e, ha i]
  rw [SignedUnion, ← hf.total, Finset.sum_apply, Finset.sum_apply]
  exact ⟨sum_nonneg fun i _ ↦ (H i).1, sum_le_sum fun i _ ↦ (H i).2⟩

theorem Partition.toggle (hf : Partition T z f) (round : OnParts T W f c L ε)
    (A : Finset (Fin m)) (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ)
    (hs : ∀ i, (i ∈ A → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ A → 0 ≤ s i ∧ s i ≤ 1))
    (hc : (univ.filter (fun i ↦ s i ≠ 0)).card ≤ c)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ ε)
    (he : (∑ i, (b i * (s i : ℝ)) • realGain (readings W f i)) = (L : ℝ) • realGain p) :
    ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧
      W *ᵥ v = (∑ i ∈ A, readings W f i) + (L : ℤ) • p ∧
      ∀ j, 0 ≤ v j ∧ v j ≤ z j := by
  let a := fun i ↦ if i ∈ A then (1 : ℤ) else 0
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 := by unfold a; split <;> decide
  have hsum (i) : 0 ≤ (a + s) i ∧ (a + s) i ≤ 1 := by
    rw [Pi.add_apply]
    by_cases hi : i ∈ A
    · have := (hs i).1 hi
      rw [show a i = 1 from ite_eq_left hi]
      omega
    simpa [a, hi] using (hs i).2 hi
  have hsign (i) : -1 ≤ s i ∧ s i ≤ 1 := by
    have := ha i
    have h := hsum i
    rw [Pi.add_apply] at h
    omega
  obtain ⟨u, ht, hw, hu⟩ := round s b p hsign hc hb he
  refine ⟨(∑ i ∈ A, f i) + u, ?_, ?_, ?_⟩
  · rw [mulVec_add, mulVec_sum, ht, add_zero]
    exact sum_eq_zero fun i _ ↦ hf.ker i
  · rw [mulVec_add, mulVec_sum, hw]
    rfl
  have start : SignedUnion f a = ∑ i ∈ A, f i := by
    simp [SignedUnion, a, ite_smul]
  have finish : SignedUnion f (a + s) = SignedUnion f a + SignedUnion f s := by
    simp only [SignedUnion, Pi.add_apply, add_smul, sum_add_distrib]
  intro j
  have h₀ := union_bounds hf a ha j
  have h₁ := union_bounds hf (a + s) hsum j
  rw [finish, Pi.add_apply] at h₁
  rw [← start, Pi.add_apply]
  have := hu j
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# A proper cut by rounding a bounded number of parts

First bound the number of gain types using two-part exchanges. Apply the
rounding hypothesis again, now at that type bound. This time it corrects
the small discrepancies of the selected counts. Neither the contents nor
the gain coordinates enter the choice of the threshold.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

theorem binary_of_parts {a d : ℕ} (round : UnionRounding a d) (types : BoundedTypes a d) :
    ∃ B, 0 < B ∧ BinarySplitting a d B := by
  obtain ⟨K,t⟩ := types
  obtain ⟨ε,L,hε,hL,small⟩ := round K
  obtain ⟨B,hB,approx⟩ := approximate_counts K L hL ε hε
  refine ⟨B,hB,?_⟩
  intro N h r T W hr stack z p q n hz ht hp hw hn
  have pos : 0 < n := hB.trans hn
  have nz : z ≠ 0 := by
    intro e
    have hh := congrArg (fun v ↦ q ⬝ᵥ v) hw
    simp only [e,mulVec_zero,dotProduct_zero,dotProduct_smul,hp,smul_eq_mul,mul_one] at hh
    omega
  obtain ⟨m,f,hf,count⟩ := t T W hr stack z hz ht nz
  let S := univ.image (readings W f)
  let g : Fin m → S := fun i ↦ ⟨_,mem_image_of_mem (readings W f) (mem_univ i)⟩
  have size : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact count
  let mult := fun y ↦ (univ.filter (fun i ↦ g i = y)).card
  obtain ⟨j,b,hj,lt,dvd,close⟩ := approx size mult n hn
  have proper : (j : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast lt
  obtain ⟨A,s,x,signs,bound,box,selected,errors⟩ := quota g b ((j : ℝ) / n) ε
    (by positivity) proper hε (fun y ↦ (close y).1) (fun y ↦ (close y).2.2)
  have total : ∑ i, readings W f i = (n : ℤ) • p := by
    rw [← hw,← hf.total,mulVec_sum]
    rfl
  obtain ⟨w,eq,read⟩ := quota_reading g Subtype.val b A s x p pos dvd
    (fun y ↦ (close y).2.1) total selected errors
  obtain ⟨v,hv,gain,sub⟩ := hf.toPartition.toggle (small T W hr stack z hz ht f hf)
    A s x w signs (bound.trans size) box read
  exact ⟨v,j,hj,lt,hv,gain.trans eq,sub⟩

theorem unionReduction :
    ∀ a d, UnionRounding a d → TUSplitting a d := fun a d round ↦
  (wordReduction a d).mpr (binary_of_parts round (typeReduction a d round))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Binary cuts from rounding on a class of equation spaces

Two-part rounding bounds the number of distinct readings in a
minimum-energy maximum partition. Rounding once more at that bound
corrects the selected multiplicities. Both arguments work with the
given equations and require no total unimodularity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N n h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {P : Family}

open Finset

theorem ClassRounding.types (round : ClassRounding P a d) :
    ∃ K : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → Frame T W d → Fits P T →
      ∀ z, (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 → z ≠ 0 →
        ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f ∧
          (univ.image (readings W f)).card ≤ K := by
  obtain ⟨ε, L, he, hl, pair⟩ := round 2
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  let Q := q + 3
  have large : 2 < Q := by unfold Q; omega
  have pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have small : 1 / (Q : ℝ) ≤ ε := by
    rw [div_le_iff₀ pos, mul_comm]
    apply (div_le_iff₀ he).mp
    exact hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega))
  let M := L * Q * (Q + 1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M ^ a, ?_⟩
  intro N h r T W hr frame fit z hz ker nz
  obtain ⟨m, f, hf, low⟩ := optimal_parts T W z hz ker nz
  refine ⟨m, f, hf, (mod_count hm _ ?_).trans (Nat.pow_le_pow_right hm hr)⟩
  exact Exchange.distinct hz hf.toPartition low (pair T W hr frame fit z hz ker f hf)
    hl large small

/-- The threshold for a single partition uses just its type count,
the correction modulus and the rounding radius. -/
theorem Partition.cut_threshold (K L : ℕ) (hl : 0 < L) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {N h r m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
      {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ},
      Partition T z f → (univ.image (readings W f)).card ≤ K → OnParts T W f K L ε →
      ∀ p : Fin r → ℤ, ∀ n : ℕ, W *ᵥ z = (n : ℤ) • p → B < n →
        ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧
          W *ᵥ v = (j : ℤ) • p ∧ ∀ i, 0 ≤ v i ∧ v i ≤ z i := by
  obtain ⟨B, hb, approx⟩ := approximate_counts K L hl ε he
  refine ⟨B, hb, ?_⟩
  intro N h r m T W z f part count round p n gain large
  have pos : 0 < n := hb.trans large
  let S := univ.image (readings W f)
  let g : Fin m → S := fun i ↦ ⟨_, mem_image_of_mem (readings W f) (mem_univ i)⟩
  have size : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact count
  let mult := fun y ↦ (univ.filter (fun i ↦ g i = y)).card
  obtain ⟨j, b, hj, lt, dvd, close⟩ := approx size mult n large
  have proper : (j : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast lt
  obtain ⟨A, s, x, signs, bound, box, selected, errors⟩ :=
    quota g b ((j : ℝ) / n) ε (by positivity) proper he
      (fun y ↦ (close y).1) (fun y ↦ (close y).2.2)
  have total : ∑ i, readings W f i = (n : ℤ) • p := by
    rw [← gain, ← part.total, mulVec_sum]
    rfl
  obtain ⟨w, eq, read⟩ := quota_reading g Subtype.val b A s x p pos dvd
    (fun y ↦ (close y).2.1) total selected errors
  obtain ⟨v, ker, value, sub⟩ := part.toggle round A s x w signs (bound.trans size) box read
  exact ⟨v, j, hj, lt, ker, value.trans eq, sub⟩

theorem ClassRounding.words (round : ClassRounding P a d) :
    ∃ B, 0 < B ∧ ClassWords P a d B := by
  obtain ⟨K, types⟩ := round.types
  obtain ⟨ε, L, he, hl, small⟩ := round K
  obtain ⟨B, hb, cut⟩ := Partition.cut_threshold K L hl ε he
  refine ⟨B, hb, ?_⟩
  intro N h r T W hr frame fit z p q n hz ker prim gain large
  have nz : z ≠ 0 := by
    intro eq
    have test := congrArg (fun y ↦ q ⬝ᵥ y) gain
    simp only [eq, mulVec_zero, dotProduct_zero, dotProduct_smul, prim, smul_eq_mul,
      mul_one] at test
    omega
  obtain ⟨m, f, hf, count⟩ := types T W hr frame fit z hz ker nz
  exact cut hf.toPartition count (small T W hr frame fit z hz ker f hf) p n gain large

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # From class rounding to conformal splitting -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem classReduction :
    open Matrix Finset Module in
    ∀ (P : Family) (a d : ℕ), CopyClosed P → ClassRounding P a d → ClassSplitting P a d := by
  intro P a d closed round
  obtain ⟨B, pos, words⟩ := round.words
  exact words.splitting closed pos

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Restricting the sites and the interior witness to a support

After deleting the zero coordinates, any presentation of the restricted
row space imposes the same kernel constraints. Padding binary words by
zero gives the converse inclusion for the sites.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r t d : ℕ}

private theorem int_transport {A : Matrix (Fin h) (Fin N) ℤ}
    {B : Matrix (Fin t) (Fin N) ℤ} (h : Cap.rowSpace A ≤ Cap.rowSpace B)
    {x : Fin N → ℤ} (hx : B *ᵥ x = 0) : A *ᵥ x = 0 :=
  int_combined_kernel_mono (h.trans le_sup_left) hx hx

theorem wordGain_restrict (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (U : Matrix (Fin t) (Fin F.card) ℤ)
    (hU : Cap.rowSpace U = Cap.rowSpace (restrictCols F T)) (v : Fin r → ℤ) :
    WordGain T W F v ↔ WordGain U (restrictCols F W) univ v := by
  constructor
  · rintro ⟨x, hx, bx, ht, hw⟩
    exact ⟨x ∘ F.orderEmbOfFin rfl, fun i hi ↦ (hi (mem_univ i)).elim, fun i ↦ bx _,
      int_transport hU.le ((restrict_int T hx).trans ht), (restrict_int W hx).trans hw⟩
  rintro ⟨y, _, bys, ht, hw⟩
  obtain ⟨z, hz, bz, he⟩ := pad_word F y bys
  refine ⟨z, hz, bz, ?_, ?_⟩
  · rw [← restrict_int T hz, he]
    exact int_transport hU.ge ht
  · rw [← restrict_int W hz, he, hw]

theorem sites_restrict (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (U : Matrix (Fin t) (Fin F.card) ℤ)
    (hU : Cap.rowSpace U = Cap.rowSpace (restrictCols F T)) (Q : ℕ) :
    sites T W F Q = sites U (restrictCols F W) univ Q := by
  simp only [sites, wordGain_restrict T W F U hU]

theorem InFace.restrict {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}
    {x : Fin N → ℝ} (hx : InFace T F d x) (U : Matrix (Fin t) (Fin F.card) ℤ)
    (hU : Cap.rowSpace U = Cap.rowSpace (restrictCols F T)) :
    InFace U univ d (x ∘ F.orderEmbOfFin rfl) :=
  ⟨fun i hi ↦ (hi (mem_univ i)).elim, fun i _ ↦ hx.2.1 _ (F.orderEmbOfFin_mem rfl i),
    real_kernel_mono hU.le ((restrict_real T hx.1).trans hx.2.2)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Robust rank forces large integer width

Pull the price test back to the supported columns. A narrow direction
would have a sparse representative modulo the equation rows. Removing
its support would eliminate that direction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

/-- Robust rank on the support forces large width of ordinary word gains.
The assertion is uniform in the number of gain rows and both sizes of T. -/
theorem fullWidth :
    ∀ d : ℕ, ∀ K : ℝ, 0 < K → ∃ c : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), BoundedStack T W d → ∀ F : Finset (Fin N),
        (∀ S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) = r) →
        (∃ y, InFace T F d y) → Wide (sites T W F 1) K := by
  intro d K _
  let δ := 1 / (2 * (d.factorial : ℝ))
  have pos : 0 < δ := by
    have := Nat.factorial_pos d
    unfold δ
    positivity
  obtain ⟨c,large⟩ := exists_nat_gt (K / δ)
  refine ⟨c,?_⟩
  intro N h r T W s F robust interior
  obtain ⟨y,hy⟩ := interior
  obtain ⟨t,U,hu,stack⟩ := fullRestriction T W s F (by simpa using robust ∅ (by simp))
  rw [sites_restrict T W F U hu]
  by_contra bad
  unfold Wide at bad
  push Not at bad
  obtain ⟨a,ha,narrow⟩ := bad
  have price (x : Fin F.card → ℝ) (hx : ∀ i, |x i| ≤ 1)
      (ht : realMatrix (restrictCols F T) *ᵥ x = 0) :
      realGain (a ᵥ* restrictCols F W) ⬝ᵥ x ≤ (c : ℝ) := by
    obtain ⟨u,hu',v,hv,le⟩ := width_price (W := restrictCols F W) stack.tu stack.full
      (hy.restrict U hu) a x hx (real_kernel_mono hu.le ht)
    have bound := le.trans_lt (narrow u hu' v hv)
    exact ((lt_div_iff₀ pos).mpr ((mul_comm ..).trans_lt bound)).le.trans large.le
  obtain ⟨S,hc,loss⟩ := sparse_drop sparseResidual W F s.tu a ha price
  exact loss.ne (robust S hc)

theorem widthReduction :
    ResidueWidth → RobustWidth := by
  intro residue r d Q hr hd hQ K hK
  obtain ⟨H,hH,test⟩ := residue r d Q hr hd hQ K hK
  obtain ⟨c,wide⟩ := fullWidth d H hH
  refine ⟨c,?_⟩
  intro N h T W s F robust interior
  have full := wide T W s F robust interior
  obtain ⟨y,hy⟩ := interior
  obtain ⟨t,U,hu,stack⟩ := fullRestriction T W s F (by simpa using robust ∅ (by simp))
  rw [sites_restrict T W F U hu] at full ⊢
  exact test U (restrictCols F W) stack ⟨_,hy.restrict U hu⟩ full

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Width or rank loss from a model on the interior support

We use the zero-residue words in the original gain coordinates. No
additional estimate comparing their lattice to a compressed lattice
is needed.
-/


/-! # The indicator of a union of binary parts -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem Partition.union_entry (hf : Partition T z f) (hz : ∀ i, z i = 0 ∨ z i = 1)
    (A : Finset (Fin m)) (j : Fin N) :
    (∑ i ∈ A, f i) j = if j ∈ unionSupport f A then 1 else 0 := by
  rw [Finset.sum_apply]
  split
  · rename_i hj
    obtain ⟨i, hi, hn⟩ := (mem_filter.mp hj).2
    have nonneg (k) : 0 ≤ f k j := by have := hf.binary k j; omega
    have lo := single_le_sum (f := fun k ↦ f k j) (fun k _ ↦ nonneg k) hi
    have le := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ f k j)
      (subset_univ A) (fun k _ _ ↦ nonneg k)
    have he := congrFun hf.total j
    rw [Finset.sum_apply] at he
    have := hf.binary i j
    have := hz j
    omega
  · rename_i hj
    refine sum_eq_zero fun i hi ↦ ?_
    by_contra hn
    exact hj (mem_filter.mpr ⟨mem_univ _, i, hi, hn⟩)

theorem union_face (hf : Partition T z f) (hz : ∀ i, z i = 0 ∨ z i = 1)
    (A : Finset (Fin m)) (d : ℕ) : ∃ y, InFace T (unionSupport f A) d y := by
  let u := ∑ i ∈ A, f i
  have ker : T *ᵥ u = 0 := by
    unfold u
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ hf.ker i
  have cast : realMatrix T *ᵥ realGain u = realGain (T *ᵥ u) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T u i).symm
  refine ⟨(1 / 2 : ℝ) • realGain u, ?_, ?_, ?_⟩
  · intro j hj
    simp [realGain, u, hf.union_entry hz, hj]
  · intro j hj
    have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    have le : 1 / (2 * (d.factorial : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    simpa [realGain, u, hf.union_entry hz, hj] using le
  · rw [mulVec_smul, cast, ker]
    ext
    simp [realGain]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Extending a partial packing to a full partition -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {J : Type} [Fintype J]

private theorem complete_bound (hf : Maximum T z f) (g : J → Fin N → ℤ)
    (hg : ∀ j, PositiveWord T univ (g j)) (he : ∑ j, g j = z) : Fintype.card J ≤ m := by
  let e := (Fintype.equivFin J).symm
  refine hf.maximal (g ∘ e) ⟨fun i ↦ (hg (e i)).2.1, fun i ↦ (hg (e i)).2.2.1,
    fun i ↦ (hg (e i)).2.2.2, ?_⟩
  exact (Equiv.sum_comp e g).trans he

/-- A packing bounded coordinatewise by the original word is no larger
than a maximum partition. Any unused positions form one more part. -/
theorem Maximum.partial_bound (hf : Maximum T z f) (hz : ∀ i, z i = 0 ∨ z i = 1)
    (g : J → Fin N → ℤ) (hg : ∀ j, PositiveWord T univ (g j))
    (hle : ∑ j, g j ≤ z) : Fintype.card J ≤ m := by
  let u := z - ∑ j, g j
  by_cases hu : u = 0
  · exact complete_bound hf g hg (sub_eq_zero.mp hu).symm
  have bu (i) : u i = 0 ∨ u i = 1 := by
    have lo : 0 ≤ (∑ j, g j) i := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ ↦ by have := (hg j).2.1 i; omega
    have hi : (∑ j, g j) i ≤ z i := hle i
    have := hz i
    unfold u
    rw [Pi.sub_apply]
    omega
  have tu : T *ᵥ u = 0 := by
    unfold u
    rw [mulVec_sub, ← hf.total, mulVec_sum, mulVec_sum,
      sum_eq_zero (fun i _ ↦ hf.ker i), sum_eq_zero (fun j _ ↦ (hg j).2.2.1), sub_zero]
  let w : J ⊕ Unit → Fin N → ℤ := Sum.elim g (fun _ ↦ u)
  have hw : ∀ j, PositiveWord T univ (w j) := by
    rintro (j | j)
    · exact hg j
    exact ⟨fun i hi ↦ (hi (mem_univ i)).elim, bu, tu, hu⟩
  have ew : ∑ j, w j = z := by simp [Fintype.sum_sum_type, w, u]
  exact le_trans (by simp) (complete_bound hf w hw ew)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A packing bound on the union of selected parts

Keep all unselected parts of a maximum partition. Replacing the
selected parts by any disjoint family on their support leaves a
partial packing, so the replacement cannot increase the count.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem unionPacking :
    ∀ {N h m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → ∀ (f : Fin m → Fin N → ℤ),
      Maximum T z f → ∀ A : Finset (Fin m), PackLimit T (unionSupport f A) A.card := by
  intro N h m T z hz f hf A k g hg cap
  have le : ∑ j, g j ≤ ∑ i ∈ A, f i := by
    intro i
    rw [Finset.sum_apply, hf.toPartition.union_entry hz]
    split
    · exact cap i
    · rename_i hi
      exact (sum_eq_zero fun j _ ↦ (hg j).1 i hi).le
  let w : Fin k ⊕ ↥(Aᶜ : Finset (Fin m)) → Fin N → ℤ := Sum.elim g (fun j ↦ f j.val)
  have hw : ∀ j, PositiveWord T univ (w j) := by
    rintro (j | j)
    · exact ⟨fun i hi ↦ (hi (mem_univ i)).elim, (hg j).2⟩
    exact ⟨fun i hi ↦ (hi (mem_univ i)).elim, hf.binary _, hf.ker _, hf.nonempty _⟩
  have bound : ∑ j, w j ≤ z := by
    rw [Fintype.sum_sum_type]
    change (∑ j, g j) + (∑ j ∈ Aᶜ.attach, f j.val) ≤ z
    rw [Finset.sum_attach]
    exact (add_le_add_left le _).trans_eq ((sum_add_sum_compl A f).trans hf.total)
  have hcard := hf.partial_bound hz w hw bound
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_compl,
    Fintype.card_fin] at hcard
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Loss of rank on bounded unions from positive circuit packing -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

theorem packingReduction :
    ∀ {N h b : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
      T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      Packed (PositiveCircuit T F) b → WordCover T F b := by
  intro N h b T F tu full pack
  exact cover_of_packed (packed_words tu full pack)

theorem thinViaPacking :
    PositivePacking → ThinSupports := by
  intro packing a d _ _ c
  obtain ⟨b,_,pack⟩ := packing c
  let τ := 1 / (((b : ℝ) + 1) * d.factorial)
  have pos : 0 < τ := by
    have := Nat.factorial_pos d
    unfold τ
    positivity
  obtain ⟨K,hK,tiny⟩ := wide_lift (a+1) (Nat.succ_pos _) τ pos
  obtain ⟨k,large⟩ := fullWidth d K hK
  refine ⟨k,?_⟩
  intro N h r T W hr s z hz _ m f hf A hc
  let F := unionSupport f A
  by_contra bad
  push Not at bad
  have eq : r = a+1 := by
    have hi := (bad ∅ (by simp)).trans_le (gainRank_le T W _)
    omega
  subst r
  have robust (S : Finset (Fin N)) (hS : S.card ≤ k) : gainRank T W (F \ S) = a + 1 :=
    le_antisymm (gainRank_le ..) (bad S hS)
  have width := large T W s F robust (union_face hf.toPartition hz A d)
  obtain ⟨x,v,hx,box,ht,hw,ne⟩ := tiny T W F width
  have lim := unionPacking T z hz f hf A
  have limit : PackLimit T F c := fun n g hg h ↦ (lim n g hg h).trans hc
  have cover := packingReduction T F s.tu s.full (pack T F s.tu s.full limit)
  exact ne (noSmallGain T W s F cover x v hx box ht hw)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Local signed rounding from rank loss on bounded unions

Find the deletion set using the unsigned partition. A simultaneous
column sign change preserves the rank loss and turns the signed lift
into a small nonnegative lift. Undo the sign change after rounding.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset SignedCopies

namespace LocalStep

variable {N h m r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem weighted_reading (A : Matrix (Fin r) (Fin N) ℤ)
    (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) (b : Fin m → ℝ) :
    realMatrix A *ᵥ weighted f s b =
      ∑ i, (b i * (s i : ℝ)) • realGain (readings A f i) := by
  rw [weighted,mulVec_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_smul]
  exact congrArg ((b i * (s i : ℝ)) • ·)
    (funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A (f i) j).symm)

theorem weighted_kernel (part : Partition T z f) (s : Fin m → ℤ) (b : Fin m → ℝ) :
    realMatrix T *ᵥ weighted f s b = 0 := by
  rw [weighted_reading]
  refine sum_eq_zero fun i _ ↦ ?_
  have hz : realGain (readings T f i) = 0 := by
    rw [readings,part.ker i]
    ext
    simp [realGain]
  rw [hz,smul_zero]

end LocalStep

open LocalStep

theorem localStep :
    ∀ a d, SmallLift a (roundCap a d) → ThinUnions a d → UnionRounding (a + 1) d := by
  intro a d lower thin c
  obtain ⟨k,loss⟩ := thin c
  obtain ⟨ε,L,hε,hL,round⟩ := thinReduction a d k lower
  refine ⟨ε,L,hε,hL,?_⟩
  intro N h r T W hr stack z hz ht m f part s b p hs hc hb he
  let F := unionSupport f (active s)
  let x := weighted f s b
  let σ := fun j ↦ direction (SignedUnion f s j)
  have units : ∀ j, |σ j| = 1 := fun _ ↦ SignedCopies.unit _
  have coord := fun {j} (hj : j ∈ F) ↦ coordinate part.toPartition hz hs hb hj
  have off : On F x := supported f s b
  have supp : On F (fun j ↦ |x j|) := fun j hj ↦ abs_eq_zero.mpr (off j hj)
  have box (j) : 0 ≤ |x j| ∧ |x j| ≤ ε := by
    refine ⟨abs_nonneg _,?_⟩
    by_cases hj : j ∈ F
    · exact (coord hj).2.1
    rw [off j hj,abs_zero]
    exact hε.le
  have restore : (fun j ↦ (σ j : ℝ) * |x j|) = x := by
    funext j
    by_cases hj : j ∈ F
    · exact (coord hj).2.2
    rw [off j hj,abs_zero,mul_zero]
  obtain ⟨S,size,rank⟩ := loss T W hr stack z hz ht f part (active s) hc
  have rank' : gainRank (orient T σ) (orient W σ) (F \ S) ≤ a := by
    rw [gainRank_orient T W units]
    exact rank
  obtain ⟨y,hy,word,yt,yw⟩ := round _ _ (stack.reorient units) F S size rank'
    (fun j ↦ |x j|) p supp box
    (by rw [real_orient_mul,restore]; exact weighted_kernel part.toPartition s b)
    (by rw [real_orient_mul,restore]; exact (weighted_reading W f s b).trans he)
  rw [orient_mul] at yt yw
  refine ⟨_,yt,yw,fun j ↦ conform ?_⟩
  rw [Int.natCast_natAbs]
  by_cases hj : j ∈ F
  · rw [(coord hj).1]
    have := word j
    omega
  rw [hy j (fun h ↦ hj (mem_sdiff.mp h).1)]
  exact ⟨le_rfl,abs_nonneg _⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Simultaneous induction on the gain rank, at all determinant bounds

The scalar case uses TU optimization and bounded circuit increments.
Neither geometric input is needed before rank two. To pass to the
next rank we first prove splitting, then use that splitting for lifting.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem roundCap_pos (a : ℕ) {d : ℕ} (hd : 0 < d) : 0 < roundCap a d :=
  Nat.mul_pos hd (pow_pos (Nat.factorial_pos d) a)

theorem lifting_by_rank (thin : ThinSupports) (dense : InteriorRecovery) (a : ℕ) :
    ∀ d, 0 < d → TUSplitting a d ∧ SmallLift a d := by
  induction a with
  | zero =>
    intro d hd
    obtain ⟨B,hB,split⟩ := singleSplitting d hd
    exact ⟨⟨B,hB,fun T W hr ↦ split T W (hr.trans (by decide))⟩,smallLift_zero d⟩
  | succ a ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · exact ⟨singleSplitting d hd,firstLift d hd⟩
    have lower := (ih _ (roundCap_pos a hd)).2
    have localRound := localStep a d lower (thin a d ha hd)
    have split := unionReduction (a+1) d localRound
    exact ⟨split,interiorStep a d lower split (dense (a+1) d (by omega) hd split)⟩

theorem liftInduction :
    open Matrix Finset in
    ThinSupports → InteriorRecovery → GeneralSplitting ∧ GeneralLift := fun thin dense ↦
  ⟨fun a d hd ↦ (lifting_by_rank thin dense a d hd).1,
    fun a d hd ↦ (lifting_by_rank thin dense a d hd).2⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Two coherent sheets on a balanced mirror

Choose a member of each unordered pair consisting of a reachable
component and its reverse. This choice is constant along walks. A
component chosen in both orientations can only contain fixed points.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset
open scoped Classical

namespace Mirror

variable {V : Type} {G : Mirror V} {S X : Finset V}

private def reachable (G : Mirror V) (S : Finset V) (u : V) : Set V :=
  {v | ∃ k, G.Walk S k u v}

private theorem same_reach {u v : V} {n : ℕ} (p : G.Walk S n u v) :
    reachable G S u = reachable G S v := by
  ext w
  constructor
  · rintro ⟨k, q⟩
    exact ⟨_, p.symm.trans q⟩
  rintro ⟨k, q⟩
  exact ⟨_, p.trans q⟩

private def chosen (G : Mirror V) (S : Finset V) (v : V) : Set V :=
  Classical.epsilon (fun C ↦ C ∈ ({reachable G S v, reachable G S (G.rev v)} : Set (Set V)))

private theorem chosen_rev (G : Mirror V) (S : Finset V) (v : V) :
    chosen G S (G.rev v) = chosen G S v := by
  unfold chosen
  rw [G.inv v, Set.pair_comm]

private def Closed (G : Mirror V) (S X : Finset V) : Prop :=
  ∀ v ∈ X, ∀ {n w}, G.Walk S n v w → w ∈ X

private theorem coherent (hs : G.Stable S) (sub : X ⊆ S) (closed : Closed G S X)
    (one : ∀ v ∈ X, G.rev v ≠ v → G.rev v ∉ X) : G.Coherent X := by
  refine ⟨one, ?_⟩
  intro v hv w edge hw
  have mem : w ∈ S := G.inv w ▸ hs _ (sub hw)
  exact one w (closed v hv (.step (sub hv) edge (.here mem))) (G.free (G.symm edge)) hw

private theorem orient (hs : G.Stable S) (hb : ¬ G.Bad S) :
    ∃ X : Finset V, X ⊆ S ∧ G.Coherent X ∧
      (∀ v ∈ S, v ∈ X ∨ G.rev v ∈ X) ∧ Closed G S X := by
  let X := S.filter fun v ↦ chosen G S v = reachable G S v
  have sub : X ⊆ S := filter_subset _ _
  have closed : Closed G S X := by
    intro v hv n w p
    refine mem_filter.mpr ⟨p.right, ?_⟩
    have eq := (mem_filter.mp hv).2
    unfold chosen at eq ⊢
    rwa [← same_reach p, ← same_reach (p.flip hs)]
  refine ⟨X, sub, coherent hs sub closed ?_, ?_, closed⟩
  · intro v hv ne hw
    have eq := (mem_filter.mp hw).2
    rw [chosen_rev, (mem_filter.mp hv).2] at eq
    have reach : G.rev v ∈ reachable G S v := by
      rw [eq]
      exact ⟨0, .here (sub hw)⟩
    obtain ⟨k, p⟩ := reach
    exact hb ⟨k, v, ne, k, le_rfl, p⟩
  intro v hv
  have pick : chosen G S v ∈ ({reachable G S v, reachable G S (G.rev v)} : Set (Set V)) :=
    Classical.epsilon_spec ⟨reachable G S v, Set.mem_insert _ _⟩
  rcases Set.mem_insert_iff.mp pick with left | right
  · exact Or.inl (mem_filter.mpr ⟨hv, left⟩)
  exact Or.inr (mem_filter.mpr ⟨hs v hv, (chosen_rev G S v).trans (Set.mem_singleton_iff.mp right)⟩)

private theorem ball_subset {v : V} (r : ℕ) (closed : Closed G S X) (hv : v ∈ X) :
    G.ball S r v ⊆ X := by
  intro w hw
  obtain ⟨_, _, p⟩ := mem_ball.mp hw
  exact closed v hv p

theorem padded_of_balanced (hs : G.Stable S) (hb : ¬ G.Bad S) (r : ℕ) : G.Padded S r 2 := by
  obtain ⟨X, sub, ok, cover, closed⟩ := orient hs hb
  let Y := S.filter fun v ↦ G.rev v ∈ X
  have subY : Y ⊆ S := filter_subset _ _
  have closedY : Closed G S Y := by
    intro v hv n w p
    exact mem_filter.mpr ⟨p.right, closed _ (mem_filter.mp hv).2 (p.flip hs)⟩
  have okY : G.Coherent Y := by
    apply coherent hs subY closedY
    intro v hv ne hw
    have mem : v ∈ X := by simpa using (mem_filter.mp hw).2
    exact ok.1 v mem ne (mem_filter.mp hv).2
  refine ⟨{X, Y}, ?_, ?_, ?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · intro Z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨sub, ok⟩
    exact ⟨subY, okY⟩
  intro v hv
  rcases cover v hv with h | h
  · exact ⟨X, by simp, ball_subset r closed h⟩
  exact ⟨Y, by simp, ball_subset r closedY (mem_filter.mpr ⟨hv, h⟩)⟩

end Mirror

theorem balancedSheets :
    ∀ {V : Type} (G : Mirror V) (S : Finset V), G.Stable S → ¬ G.Bad S →
      ∃ X : Finset V, X ⊆ S ∧ G.Coherent X ∧
        (∀ v ∈ S, v ∈ X ∨ G.rev v ∈ X) ∧
        ∀ v ∈ X, ∀ w ∈ S, G.adj v w → w ∈ X := by
  intro V G S hs hb
  obtain ⟨X, sub, ok, cover, closed⟩ := Mirror.orient hs hb
  exact ⟨X, sub, ok, cover, fun v hv w hw edge ↦ closed v hv (.step (sub hv) edge (.here hw))⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# An active packing bound linear in the residue group size

For a family of one sign, no nonempty subfamily has zero group sum.
Indeed its sum is a binary kernel word of strictly signed value.
The nonempty prefixes thus have distinct nonzero residues.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

private theorem prefix_bound {m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (g : Fin m → G) (s : Finset (Fin m))
    (nz : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, g i ≠ 0) : s.card < Fintype.card G := by
  classical
  let pref (i : Fin m) := s.filter (· ≤ i)
  let total (i) := ∑ j ∈ pref i, g j
  have sep (i j) (hj : j ∈ s) (lt : i < j) : total i ≠ total j := by
    intro same
    have sub : pref i ⊆ pref j := by
      intro k hk
      obtain ⟨h, le⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h, le.trans lt.le⟩
    have ne : (pref j \ pref i).Nonempty :=
      ⟨j, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj, le_rfl⟩, fun h ↦ lt.not_ge (mem_filter.mp h).2⟩⟩
    apply nz _ (sdiff_subset.trans (filter_subset ..)) ne
    unfold total at same
    rw [sum_sdiff_eq_sub sub, same, sub_self]
  have inj : Set.InjOn total s := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h ↦ sep j i hi h he.symm)
      (le_of_not_gt fun h ↦ sep i j hj h he)
  have sub : s.image total ⊂ univ := by
    refine ⟨subset_univ _, fun h ↦ ?_⟩
    obtain ⟨i, hi, eq⟩ := mem_image.mp (h (mem_univ 0))
    exact nz (pref i) (filter_subset ..) ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩ eq
  simpa only [card_image_iff.mpr inj, card_univ] using card_lt_card sub

theorem activeLimit :
    ∀ {N h r M : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (c : Fin N → ℤ), 0 < M → NullValue T W c M →
      ∀ (m : ℕ) (f : Fin m → Fin N → ℤ),
        (∀ i, PositiveWord T univ (f i) ∧ c ⬝ᵥ f i ≠ 0) →
        (∀ a, ∑ i, f i a ≤ 1) → m < 2 * M^r := by
  intro N h r M T W c hM null m f words load
  have : NeZero M := ⟨hM.ne'⟩
  let g (i : Fin m) (a : Fin r) := ((W *ᵥ f i) a : ZMod M)
  have zero (s : Finset (Fin m)) (hs : ∑ i ∈ s, g i = 0) : ∑ i ∈ s, c ⬝ᵥ f i = 0 := by
    rw [← dotProduct_sum]
    apply null
    · intro a
      have nn (i) : 0 ≤ f i a :=
        ((words i).1.2.1 a).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
      have lo : 0 ≤ ∑ i ∈ s, f i a := sum_nonneg fun i _ ↦ nn i
      have hi := (sum_le_sum_of_subset_of_nonneg (s := s) (f := fun i ↦ f i a)
        (subset_univ s) (fun i _ _ ↦ nn i)).trans (load a)
      rw [Finset.sum_apply]
      omega
    · rw [mulVec_sum]
      exact sum_eq_zero fun i _ ↦ (words i).1.2.2.1
    · intro a
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
      rw [mulVec_sum, Finset.sum_apply, Int.cast_sum]
      simpa only [Finset.sum_apply, Pi.zero_apply, g] using congrFun hs a
  let p (i) := 0 < c ⬝ᵥ f i
  have plus := prefix_bound g (univ.filter p) (by
    intro s sub ne eq
    exact (sum_pos (fun i hi ↦ (mem_filter.mp (sub hi)).2) ne).ne' (zero s eq))
  have minus := prefix_bound g (univ.filter (fun i ↦ ¬ p i)) (by
    intro s sub ne eq
    have neg (i) (hi : i ∈ s) : c ⬝ᵥ f i < 0 :=
      lt_of_le_of_ne (le_of_not_gt (mem_filter.mp (sub hi)).2) (words i).2
    exact (sum_neg neg ne).ne (zero s eq))
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at plus minus
  have size := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ, Fintype.card_fin] at size
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Combining two fractional packing bounds

Assign each witness in the overlap to the first class. Nonnegativity
of the vectors ensures that each subfamily respects the original load
bounds, even if the ambient predicates also admit signed vectors.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

variable {N b c : ℕ} {P Q : (Fin N → ℤ) → Prop}

/-- A nonnegative family may be restricted to any portion covered by `P`. -/
theorem Packed.restrict (hp : Packed P b) {I : Type} [Fintype I]
    {x : I → Fin N → ℤ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i a, 0 ≤ x i a)
    (cap : ∀ a, ∑ i, w i * (x i a : ℝ) ≤ 1) (S : Finset I)
    (good : ∀ i ∈ S, P (x i)) : ∑ i ∈ S, w i ≤ b := by
  rw [← sum_attach S w]
  refine hp (fun i : S ↦ x i) (fun i ↦ w i) (fun i ↦ good i i.property)
    (fun i ↦ hw i) (fun a ↦ ?_)
  let cost (i : I) := w i * (x i a : ℝ)
  change (∑ i ∈ S.attach, cost i.val) ≤ 1
  rw [sum_attach]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_).trans (cap a)
  exact fun i _ _ ↦ mul_nonneg (hw i) (by exact_mod_cast hx i a)

theorem packed_union_nonneg (hp : Packed P b) (hq : Packed Q c) :
    Packed (fun x ↦ (P x ∨ Q x) ∧ ∀ a, 0 ≤ x a) (b + c) := by
  classical
  intro I _ x w good hw cap
  have hx (i) := (good i).2
  rw [← sum_filter_add_sum_filter_not univ (fun i ↦ P (x i)), Nat.cast_add]
  exact add_le_add (hp.restrict hw hx cap _ (fun _ h ↦ (mem_filter.mp h).2))
    (hq.restrict hw hx cap _ (fun i h ↦ (good i).1.resolve_left (mem_filter.mp h).2))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Bounding one factor of a product packing

Give each pair `(i,j)` weight `w i` and select one dominated witness.
The total weight is `m * ∑ i, w i`. The coordinate loads are bounded by
`m + ∑ i, w i`, so the scaled union bound rules out two large factors.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

variable {I : Type} [Fintype I] {m N : ℕ}

private theorem pair_load (f : I → Fin N → ℤ) (g : Fin m → Fin N → ℤ)
    (w : I → ℝ) (x : I → Fin m → Fin N → ℤ) (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ a, ∑ i, w i * (f i a : ℝ) ≤ 1) (disj : ∀ a, ∑ j, g j a ≤ 1)
    (dom : ∀ i j a, x i j a ≤ f i a + g j a) (a : Fin N) :
    ∑ p : I × Fin m, w p.1 * (x p.1 p.2 a : ℝ) ≤ (m : ℝ) + ∑ i, w i := by
  have right : ∑ j, (g j a : ℝ) ≤ 1 := by exact_mod_cast disj a
  have total : 0 ≤ ∑ i, w i := sum_nonneg fun i _ ↦ hw i
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, w i * ((f i a : ℝ) + g j a) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
      exact_mod_cast dom i j a
    _ = (m : ℝ) * (∑ i, w i * (f i a : ℝ)) + (∑ i, w i) * (∑ j, (g j a : ℝ)) := by
      simp only [mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, ← sum_mul]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (by positivity) (cap a))
      (mul_le_of_le_one_right total right)

theorem productPacking :
    ∀ {N b m : ℕ} {I : Type} [Fintype I] (P Q : (Fin N → ℤ) → Prop)
      (f : I → Fin N → ℤ) (g : Fin m → Fin N → ℤ) (w : I → ℝ),
      Packed P b → Packed Q b → (∀ i, 0 ≤ w i) →
      (∀ i a, 0 ≤ f i a) → (∀ j a, 0 ≤ g j a) →
      (∀ a, ∑ i, w i * (f i a : ℝ) ≤ 1) → (∀ a, ∑ j, g j a ≤ 1) →
      (∀ i j, ∃ x, (P x ∨ Q x) ∧ ∀ a, 0 ≤ x a ∧ x a ≤ f i a + g j a) →
      (∑ i, w i) ≤ 4 * (b : ℝ) ∨ m ≤ 4 * b := by
  intro N b m I _ P Q f g w hp hq hw _ _ cap disj pair
  choose x good box using pair
  have total : 0 ≤ ∑ i, w i := sum_nonneg fun i _ ↦ hw i
  have bound := PackingDual.scale (P := fun z ↦ (P z ∨ Q z) ∧ ∀ a, 0 ≤ z a)
    (b := b + b) (packed_union_nonneg hp hq)
    (fun p : I × Fin m ↦ x p.1 p.2)
    (fun p ↦ ⟨good p.1 p.2, fun a ↦ (box p.1 p.2 a).1⟩)
    (fun p ↦ w p.1) (fun p ↦ hw p.1) ((m : ℝ) + ∑ i, w i) (by positivity)
    (pair_load f g w x hw cap disj (fun i j a ↦ (box i j a).2))
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, Nat.cast_add] at bound
  by_contra! large
  have big : 4 * (b : ℝ) < m := by exact_mod_cast large.2
  have hm : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) big
  have hw' : 0 < ∑ i, w i := lt_of_le_of_lt (by positivity) large.1
  linarith [mul_lt_mul_of_pos_right large.1 hm, mul_lt_mul_of_pos_right big hw']

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Hitting all nonzero second gains

Paper II's exact subgroup conclusion makes the surviving gains closed
under multiplication by the order of the first group. That order kills
the first component and is a unit modulo the marking prime.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GainGraphs PackingTransversals

variable {p : ℕ} {G V E : Type} [AddCommGroup G]
    {D : GainMultidigraph V E (G × ZMod p)}

/-- Exactness of the surviving subgroup makes each multiple a packing
gain of the original graph. -/
private theorem surviving_zero [Fintype G] (cop : p.Coprime (Fintype.card G))
    (null : ∀ P : CyclePacking D, P.totalGain.1 = 0 → P.totalGain.2 = 0)
    {X : Finset V} {L : AddSubgroup (G × ZMod p)}
    (eq : packingGains (D.deleteVerts X) = L) {z : G × ZMod p}
    (hz : z ∈ packingGains (D.deleteVerts X)) : z.2 = 0 := by
  have sub : packingGains (D.deleteVerts X) ⊆ packingGains D :=
    spectrum_subset_of_embedding (D := D.deleteVerts X) (D' := D)
      Subtype.val Subtype.val_injective Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [eq] at hz sub
  obtain ⟨P, hP⟩ := sub (L.nsmul_mem hz (Fintype.card G))
  have h := null P (by rw [hP, Prod.smul_fst, card_nsmul_eq_zero])
  rw [hP, Prod.smul_snd, nsmul_eq_mul] at h
  exact ((ZMod.isUnit_iff_coprime _ _).mpr cop.symm).mul_right_eq_zero.mp h

private theorem packing_hit (X : Finset V)
    (hit : ∀ C : SimpleCycle D, C.gain.2 ≠ 0 → ∃ v ∈ X, v ∈ C.verts)
    (P : CyclePacking D) (ne : P.totalGain.2 ≠ 0) :
    ∃ C ∈ P.cycles, ∃ v ∈ X, v ∈ C.verts := by
  by_contra none
  apply ne
  change AddMonoidHom.snd G (ZMod p) (P.cycles.map SimpleCycle.gain).sum = 0
  rw [map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hx
  exact by_contra fun h ↦ none ⟨C, hc, hit C h⟩

theorem markedGraph :
    ∀ g p : ℕ, p.Prime → ∃ b : ℕ,
      ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
        p.Coprime (Fintype.card G) →
        ∀ {V E : Type} [Fintype V] [Fintype E] (D : GainMultidigraph V E (G × ZMod p)),
          (∀ P : CyclePacking D, P.totalGain.1 = 0 → P.totalGain.2 = 0) →
          ∃ X : Finset V, X.card ≤ b ∧
            (∀ C : SimpleCycle D, C.gain.2 ≠ 0 → ∃ v ∈ X, v ∈ C.verts) ∧
            (∀ P : CyclePacking D, P.totalGain.2 ≠ 0 →
              ∃ C ∈ P.cycles, ∃ v ∈ X, v ∈ C.verts) ∧
            ∀ P : CyclePacking (D.deleteVerts X), P.totalGain.2 = 0 := by
  intro g p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨κ, _, _, confine⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨κ (g * p), ?_⟩
  intro G _ _ hg cop V E _ _ D null
  have omitted : packingGains D ≠ Set.univ := by
    intro eq
    have mem : ((0, 1) : G × ZMod p) ∈ packingGains D := by rw [eq]; exact Set.mem_univ _
    obtain ⟨P, hP⟩ := mem
    exact one_ne_zero (show (1 : ZMod p) = 0 by simpa [hP] using null P (by rw [hP]))
  have low : 2 ≤ Fintype.card (G × ZMod p) := by
    rw [Fintype.card_prod, ZMod.card]
    exact hp.two_le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have high : Fintype.card (G × ZMod p) ≤ g * p := by
    rw [Fintype.card_prod, ZMod.card]
    exact Nat.mul_le_mul_right p hg
  obtain ⟨X, L, size, _, eq⟩ :=
    confine _ (low.trans high) _ low high V E D omitted
  have hit (C : SimpleCycle D) (ne : C.gain.2 ≠ 0) : ∃ v ∈ X, v ∈ C.verts := by
    apply Finset.not_disjoint_iff.mp
    intro disj
    exact ne (surviving_zero cop null eq (avoiding_cycle_gain X C disj.symm))
  exact ⟨X, size, hit, packing_hit X hit, fun P ↦ surviving_zero cop null eq ⟨P, rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # One-sided residuals on the nonnegative cone

Apply the integral signed-box residual theorem of Paper II to the
all-ones upper bound. The price and its residual agree on all real
kernel vectors by decomposition into integral circuit directions.
Only the positive entries of the residual need to be pinned.
-/


/-!
# Pinning a narrow integral form on the nonnegative cone

Pass to a TU presentation for optimization and residual pinning.
A word for that presentation is also a word for the original equations.
Testing both signs against the zero site bounds both residual supports.
-/


/-! # Anchors along a path to ground

An odd potential vanishes at a fixed literal. The magnitude of a
measurement is the potential difference in absolute value, regardless
of the direction in which the path traverses the link. Recording the
indices along the path gives the required anchor.
-/


/-!
# Separating the two parts of a nonnegative reading vector

Each edge with two nonfixed endpoints lies outside the regular
coordinates. The margin on its reading is the strict height increment
between the corresponding literals.
-/


/-! # The connected classes of pinned links

The equivalence generated by forgotten measurements respects reversal.
An odd potential with supported readings is constant on each class,
so it descends to the quotient with no choice of representatives.
-/


/-! # Edges and grounded paths under a quotient map

Each retained measurement projects in both orientations. The others
collapse, so forgetting them cannot lengthen a path to ground. In the
reverse direction each arc on nonfixed literals lifts to an arc.
-/


/-! # Nonfixed classes are connected in the pair graph

A pinned link may touch ground and therefore need not be a pair edge.
Inside a nonfixed fiber, however, both ends project to the same
nonfixed literal. The entire chain of identifications lifts to a walk
in the original pair graph, confined to that fiber.
-/


/-!
# Covering a walk by consecutive short segments

A walk of length at most b stays in the ball of radius b at its
starting vertex. Split longer walks after b edges, adding that ball
and its center to the cover of the remaining walk.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset
open scoped Classical

namespace Mirror.Walk

variable {V : Type} {G : Mirror V} {S : Finset V} {u v c : V} {n b j : ℕ}

theorem in_ball (p : G.Walk S n u v) (start : G.Near S j c u) (size : j + n ≤ b) :
    G.Walk (G.ball S b c) n u v := by
  induction p generalizing j with
  | here _ => exact .here (mem_ball.mpr (start.mono Subset.rfl (by omega)))
  | step hu edge tail ih =>
    have next := start.trans ⟨1, le_rfl, .step hu edge (.here tail.left)⟩
    exact .step (mem_ball.mpr (start.mono Subset.rfl (by omega))) edge (ih next (by omega))

theorem split_at (p : G.Walk S n u v) (size : b ≤ n) :
    ∃ w, G.Walk S b u w ∧ G.Walk S (n-b) w v := by
  induction b generalizing n u with
  | zero => exact ⟨u, .here p.left, p⟩
  | succ b ih =>
    cases p with
    | here _ => omega
    | step hu edge tail =>
      obtain ⟨w, first, last⟩ := ih tail (Nat.le_of_succ_le_succ size)
      exact ⟨w, .step hu edge first, by simpa using last⟩

end Mirror.Walk

theorem traceCover :
    ∀ {V : Type} {G : Mirror V} {S : Finset V} {u v : V} {n : ℕ}, G.Walk S n u v →
      ∀ m b : ℕ, n ≤ m * b →
        ∃ X C : Finset V, X ⊆ S ∧ C ⊆ S ∧ G.Walk X n u v ∧ C.card ≤ m + 1 ∧
          ∀ w ∈ X, ∃ c ∈ C, G.Near S b c w := by
  intro V G S u v n walk m b size
  induction m generalizing n u with
  | zero =>
    have eq : n = 0 := by simpa using size
    subst n
    cases walk with
    | here hv =>
      exact ⟨{v}, {v}, singleton_subset_iff.mpr hv, singleton_subset_iff.mpr hv,
        .here (mem_singleton_self _), by simp, fun w hw ↦
          ⟨w, hw, 0, Nat.zero_le _, .here ((singleton_subset_iff.mpr hv) hw)⟩⟩
  | succ m ih =>
    have sub : G.ball S b u ⊆ S := filter_subset _ _
    have start : G.Near S 0 u u := ⟨0, le_rfl, .here walk.left⟩
    by_cases short : n ≤ b
    · exact ⟨G.ball S b u, {u}, sub, singleton_subset_iff.mpr walk.left,
        walk.in_ball start (by omega), by simp,
        fun _ hw ↦ ⟨u, mem_singleton_self _, Mirror.mem_ball.mp hw⟩⟩
    rw [Nat.succ_mul] at size
    obtain ⟨w, first, last⟩ := walk.split_at (show b ≤ n by omega)
    obtain ⟨X, C, xs, cs, path, card, cover⟩ := ih last (by omega)
    refine ⟨G.ball S b u ∪ X, insert u C, union_subset sub xs,
      insert_subset walk.left cs, ?_, (card_insert_le _ _).trans (Nat.succ_le_succ card), ?_⟩
    · have left := (first.in_ball start (by omega : 0 + b ≤ b)).mono
        (subset_union_left (s₂ := X))
      have both := left.trans (path.mono subset_union_right)
      rwa [Nat.add_sub_of_le (by omega : b ≤ n)] at both
    intro x hx
    rcases mem_union.mp hx with near | inside
    · exact ⟨u, mem_insert_self _ _, Mirror.mem_ball.mp near⟩
    obtain ⟨c, hc, close⟩ := cover x inside
    exact ⟨c, mem_insert_of_mem hc, close⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Coherent balls and deletion

A violation of coherence inside a ball of radius b gives a walk of
length at most 2b+1 to the reverse of its starting point. When a
smaller ball avoids the deletion set, all its witnessing walks remain.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

open Finset
open scoped Classical

variable {V : Type} {G : Mirror V} {S D C : Finset V} {n b r l q : ℕ} {u v w : V}

theorem coherent_ball (hs : G.Stable S) (short : ¬ G.Short S (2*b+1))
    (u : V) : G.Coherent (G.ball S b u) := by
  constructor
  · intro v hv ne hrev
    have near := (mem_ball.mp hv).symm.trans (mem_ball.mp hrev)
    exact short ⟨v, ne, near.mono Subset.rfl (by omega)⟩
  intro v hv w edge hrev
  have near := (mem_ball.mp hv).symm.trans (mem_ball.mp hrev)
  have hw : w ∈ S := by simpa using hs _ near.right
  have step : G.Near S 1 w v := ⟨1, le_rfl, .step hw (G.symm edge) (.here near.left)⟩
  exact short ⟨w, G.free (G.symm edge), (step.trans near).mono Subset.rfl (by omega)⟩

theorem ball_avoid (far : Disjoint (G.ball S r v) D) :
    G.ball S r v ⊆ G.ball (S \ D) r v := by
  have sub : G.ball S r v ⊆ S \ D := fun _ h ↦
    mem_sdiff.mpr ⟨(mem_ball.mp h).right, disjoint_left.mp far h⟩
  intro w hw
  obtain ⟨n, le, p⟩ := mem_ball.mp hw
  have start : G.Near S 0 v v := ⟨0, le_rfl, .here p.left⟩
  exact mem_ball.mpr ⟨n, le, (p.in_ball start (by omega : 0+n ≤ r)).mono sub⟩

theorem enlarge (touch : w ∈ G.ball S r v) (near : G.Near S b u w) :
    G.ball S r v ⊆ G.ball S (b+2*r) u := by
  intro x hx
  have walk := (near.trans (mem_ball.mp touch).symm).trans (mem_ball.mp hx)
  exact mem_ball.mpr (walk.mono Subset.rfl (by omega))

/-- Add one enlarged ball per center to handle every ball meeting D. -/
theorem Padded.extend (base : G.Padded (S \ D) r l) (hs : G.Stable S)
    (short : ¬ G.Short S (2*(b+2*r)+1)) (size : C.card ≤ 14)
    (cover : ∀ w ∈ D, ∃ c ∈ C, G.Near S b c w) : G.Padded S r (l+14) := by
  obtain ⟨A, bound, good, hit⟩ := base
  refine ⟨A ∪ C.image (G.ball S (b+2*r)), ?_, ?_, ?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add bound (card_image_le.trans size))
  · intro X hx
    rcases mem_union.mp hx with old | new
    · exact ⟨(good X old).1.trans sdiff_subset, (good X old).2⟩
    obtain ⟨c, _, rfl⟩ := mem_image.mp new
    exact ⟨filter_subset _ _, coherent_ball hs short c⟩
  intro v hv
  by_cases far : Disjoint (G.ball S r v) D
  · have mem : v ∈ G.ball S r v := mem_ball.mpr ⟨0, Nat.zero_le _, .here hv⟩
    obtain ⟨X, hx, sub⟩ := hit v (mem_sdiff.mpr ⟨hv, disjoint_left.mp far mem⟩)
    exact ⟨X, mem_union_left _ hx, (ball_avoid far).trans sub⟩
  obtain ⟨w, touch, hw⟩ := not_disjoint_iff.mp far
  obtain ⟨c, hc, near⟩ := cover w hw
  exact ⟨_, mem_union_right _ (mem_image_of_mem _ hc), enlarge touch near⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

end

/-!
# A stable deletion around a shortest walk

For a shortest walk from a vertex to its distinct reverse, use balls
of radius one quarter of its length. Six segments suffice. Add their
reversed copies to make the deletion stable, using at most fourteen
centers in total.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

open Finset
open scoped Classical

variable {V : Type} {G : Mirror V} {S D C : Finset V} {n b r l q : ℕ} {u v w : V}

private theorem double_cover (hs : G.Stable S) (sub : D ⊆ S) (bad : G.Bad D)
    (size : C.card ≤ 7) (cover : ∀ w ∈ D, ∃ c ∈ C, G.Near S b c w) :
    ∃ X A : Finset V, X ⊆ S ∧ G.Stable X ∧ G.Bad X ∧ A.card ≤ 14 ∧
      ∀ w ∈ X, ∃ c ∈ A, G.Near S b c w := by
  refine ⟨D ∪ D.image G.rev, C ∪ C.image G.rev, union_subset sub ?_, ?_,
    bad.mono subset_union_left, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact hs v (sub hv)
  · intro w hw
    rcases mem_union.mp hw with orig | rev
    · exact mem_union_right _ (mem_image_of_mem _ orig)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp rev
    rw [G.rev_rev]
    exact mem_union_left _ hv
  · exact (card_union_le _ _).trans (Nat.add_le_add size (card_image_le.trans size))
  intro w hw
  rcases mem_union.mp hw with orig | rev
  · obtain ⟨c, hc, near⟩ := cover w orig
    exact ⟨c, mem_union_left _ hc, near⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp rev
  obtain ⟨c, hc, near⟩ := cover v hv
  exact ⟨G.rev c, mem_union_right _ (mem_image_of_mem _ hc), near.flip hs⟩

theorem removal (hs : G.Stable S) (bad : G.Bad S) (long : ¬ G.Short S (8*r+10)) :
    ∃ (b : ℕ) (D C : Finset V), D ⊆ S ∧ G.Stable D ∧ G.Bad D ∧ C.card ≤ 14 ∧
      (∀ w ∈ D, ∃ c ∈ C, G.Near S b c w) ∧ ¬ G.Short S (2*(b+2*r)+1) := by
  unfold Bad at bad
  let n := Nat.find bad
  have short : G.Short S n := Nat.find_spec bad
  have large : 8*r+10 < n := lt_of_not_ge fun le ↦ long (short.mono Subset.rfl le)
  let b := n / 4
  have enough : n ≤ 6*b := by unfold b; omega
  have small : 2*(b+2*r)+1 < n := by unfold b; omega
  obtain ⟨v, ne, k, le, walk⟩ := short
  obtain ⟨X, A, sub, _, path, size, cover⟩ := traceCover walk 6 b (le.trans enough)
  have witness : G.Bad X := ⟨k, v, ne, k, le_rfl, path⟩
  obtain ⟨D, C, ds, stable, dual, count, hit⟩ := double_cover hs sub witness size cover
  exact ⟨b, D, C, ds, stable, dual, count, hit, Nat.find_min bad small⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

end

/-!
# A padded cover from the packing bound

Each stable bad deletion reduces the packing budget by one and
costs at most fourteen coherent sets. A balanced remainder uses
just two sets. The forbidden short length depends only on the
padding radius.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

namespace Mirror

variable {V : Type} {G : Mirror V} {S : Finset V} {q r : ℕ}

theorem padded_bound (hs : G.Stable S) (pack : G.Pack S q)
    (long : ¬ G.Short S (8*r+10)) : G.Padded S r (2+14*q) := by
  classical
  induction q generalizing S with
  | zero => simpa using padded_of_balanced hs (pack.zero hs) r
  | succ q ih =>
    by_cases bad : G.Bad S
    · obtain ⟨b, D, C, sub, stable, witness, size, cover, short⟩ := removal hs bad long
      have rest := ih (hs.sdiff stable) (pack.sdiff sub stable witness)
        (fun h ↦ long (h.mono Finset.sdiff_subset le_rfl))
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact rest.extend hs short size cover
    obtain ⟨A, size, good, cover⟩ := padded_of_balanced hs bad r
    exact ⟨A, size.trans (Nat.le_add_right _ _), good, cover⟩

end Mirror

theorem paddedCover :
    open Finset in
    open scoped Classical in
    ∀ q : ℕ, ∃ l : ℕ, ∀ r : ℕ, ∃ K : ℕ,
      ∀ {V : Type} (G : Mirror V) (S : Finset V), G.Stable S → G.Pack S q →
        ¬ G.Short S K → G.Padded S r l :=
  fun q ↦ ⟨2+14*q, fun r ↦ ⟨8*r+10, fun _ _ hs pack long ↦ Mirror.padded_bound hs pack long⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Literal pulses and odd potentials

The signed indicator of a closed coherent set has binary readings.
Closure rules out decreases on either orientation, and coherence
prevents both orientations from increasing on the same measurement.
Every odd potential is recovered from its positive part by reversal.
-/


/-!
# Building the support and pinning interface from a literal wiring

Positive literal heights recover the potential part. A path from each
literal to ground bounds both the heights on a box and the number of
pins needed to make any selected height vanish.
-/


/-! # The oriented pulse block

Keep one literal from each pair, setting unused rows to zero.
The parity signing counts the chosen endpoints, with an opposite
sign on reversed literals. Coherence prevents two contributions
of the same sign in a column.
-/


/-! # Kernel and spanning properties of oriented pulses

Every pulse is a reading of an odd signed indicator. Conversely a
row annihilating the chosen pulses annihilates all of them, since
the opposite literal has the negative pulse. The pulse expansion
then gives orthogonality to every odd reading.
-/


/-! # Recognizing regularity from generators of the kernel

It suffices to give a TU matrix whose rows lie in the kernel and
whose rational perpendicular annihilates the whole real kernel.
Rational double perpendicularity identifies its row space, and
complementary minors transfer the cap back to the equations.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PotentialRegular

open Matrix Cap
open Binary (dual mem_dual dual_dual)

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

def embed (x : Fin N → ℚ) : Fin N → ℝ := fun i ↦ x i

theorem mem_kernel {x : Fin N → ℚ} :
    x ∈ dual (rowSpace T) ↔ realMatrix T *ᵥ embed x = 0 := by
  rw [dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply, funext_iff,
    funext_iff (f := realMatrix T *ᵥ embed x)]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, Pi.zero_apply, ← Rat.cast_eq_zero (α := ℝ)]
  simp only [realMatrix, embed, mulVec, dotProduct, map_apply, Int.coe_castRingHom,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

end GroupOptimization.DeltaModularIP.Shared.Gain.PotentialRegular

end

/-! # Pinning both signs of a sheet value

The sum of vertex values is modular. Apply the positive transversal
theorem of Paper I to each sign and take the union of the two sets
of pins.
-/


/-! # Pinning individual values on the positive region

Apply the sheet transversal to each ring of closed tests. A reference
height isolates any positive vertex as the difference of two tests
inside the same sheet. Their sums both vanish when the pins are zero.
-/


/-! # Lifting with prescribed zeros for a class of rational equation spaces

After deleting the prescribed positions in a sufficiently small box,
the restricted system may have dependent rows. Compress it within the
same class and the original minor bound, solve there, and pad by zeros.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem ClassRounds.support {P : Family} {N h r a d L : ℕ} {ε : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
    (solve : ClassRounds P a d ε L) (hL : 0 < L) (s : Frame T W d)
    (rank : gainRank T W F ≤ a) (fits : Fits P (restrictCols F T))
    (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = ((L * d.factorial : ℕ) : ℤ) • p := by
  obtain ⟨z, hz, zt, zw⟩ := s.divide hL hx ht hw
  let π := F.orderEmbOfFin rfl
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw, zw, Nat.cast_mul, mul_smul]
    ext
    simp [realGain]
  obtain ⟨y, hy, yt, yw⟩ := solve.transfer (s.restricted_top_cap F) (s.restricted_cap F)
    rank fits (x ∘ π) (z ∘ π) (fun i ↦ box (π i)) ((restrict_real T hx).trans ht)
    ((restrict_int T hz).trans zt)
    (by rw [restrict_real W hx, restrict_int W hz]; exact eq)
  obtain ⟨v, hv, bv, ev⟩ := pad_word F y hy
  refine ⟨v, hv, bv, ?_, ?_⟩
  · rw [← restrict_int T hv, ev]
    exact yt
  rw [← restrict_int W hv, ev, yw, restrict_int W hz, zw, Nat.cast_mul, mul_smul]

theorem pinReduction :
    open Module in
    ∀ (P : Family) (a d c : ℕ), ClassLift P a d → PinLift P a d c := by
  intro P a d c lift
  obtain ⟨ε, L, hε, hL, solve⟩ := lift
  obtain ⟨δ, hδ, del⟩ := smallDeletion d c ε hε
  refine ⟨δ, L * d.factorial, hδ, Nat.mul_pos hL (Nat.factorial_pos d), ?_⟩
  intro N h r T W s F S hc rank fits x p hx box ht hw
  obtain ⟨y, hy, by', eq⟩ := del _ s.joint F S hc x _ hx box (stacked_reading ht hw)
  obtain ⟨yt, yw⟩ := split_reading eq
  exact ClassRounds.support (P := P) solve hL s rank fits y p hy by' yt yw

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Using a lower-rank solver or a simpler class

A single radius and modulus work for three situations. Lower gain
dimension needs no deletion. Passing to the simpler class uses its
pinned solver. For rank loss we delete first and then drop every
coordinate forced to zero on the remaining nonnegative cone.
-/


/-!
# The induction step for classes of equation spaces

Fix the width threshold before asking for a pin bound. Then choose a
single modulus for both smaller problems, scaled recovery and batching.
The support of the interior replacement determines which solver applies.
-/


/-! # Iterating the class lifting step from the zero gain space -/

