import TrimodularIP.Rounding.MeanDegree

/-!
# Independent sets in locally bipartite graphs (lem:count)

We give a direct counting proof of the special case of the independence-number bound
used by the paper. For a uniformly chosen independent set, condition on its intersection
with the complement of a closed neighborhood. Inside the open neighborhood, the remaining
available vertices split into two independent classes. The weighted powerset identity
then bounds the logarithm of the number of extensions in terms of their average size.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Finset Real
open scoped Classical

variable {ι : Type*}

/-- Each open neighborhood has its own two-coloring. Values outside that neighborhood
are irrelevant. -/
def LocallyBipartite (G : SimpleGraph ι) : Prop :=
  ∀ v, ∃ c : ι → Bool, ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → c x ≠ c y

namespace LocalCounting

/-- Independent vertex sets, including the empty set. -/
def Independent (G : SimpleGraph ι) (S : Finset ι) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y

private theorem Independent.subset {G : SimpleGraph ι} {S T : Finset ι}
    (h : Independent G S) (ht : T ⊆ S) : Independent G T :=
  fun x hx y hy ↦ h x (ht hx) y (ht hy)

/-- The finite sample space on a prescribed subset of vertices. -/
def samples (G : SimpleGraph ι) (S : Finset ι) :=
  S.powerset.filter (Independent G)

private theorem mem_samples {G : SimpleGraph ι} {S T : Finset ι} :
    T ∈ samples G S ↔ T ⊆ S ∧ Independent G T := by
  simp only [samples, mem_filter, mem_powerset]

private theorem samples_pos (G : SimpleGraph ι) (S : Finset ι) :
    0 < ((samples G S).card : ℝ) := by
  have : (samples G S).Nonempty :=
    ⟨∅, mem_samples.mpr ⟨empty_subset _, by simp [Independent]⟩⟩
  exact_mod_cast this.card_pos

private theorem half_independent {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    (v : ι) (S : Finset ι) (hneigh : ∀ x ∈ S, G.Adj v x) :
    ∃ A ∈ samples G S, S.card ≤ 2 * A.card := by
  obtain ⟨c, hc⟩ := hloc v
  let A := S.filter fun x ↦ c x = true
  let B := S.filter fun x ↦ ¬c x = true
  have hA : A ∈ samples G S := by
    refine mem_samples.mpr ⟨filter_subset _ _, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    exact hc x y (hneigh _ hx) (hneigh _ hy) hxy (ex.trans ey.symm)
  have hB : B ∈ samples G S := by
    refine mem_samples.mpr ⟨filter_subset _ _, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    apply hc x y (hneigh _ hx) (hneigh _ hy) hxy
    cases h : c x <;> cases k : c y <;> simp_all
  have he : A.card + B.card = S.card := card_filter_add_card_filter_not _
  rcases le_total B.card A.card with h | h
  · exact ⟨A, hA, by omega⟩
  · exact ⟨B, hB, by omega⟩

private theorem weighted_powerset (S : Finset ι) (w : ℝ) :
    ∑ J ∈ S.powerset, w ^ J.card = (1 + w) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, pow_succ, ih]
    have h : (∑ J ∈ S.powerset, w ^ (insert a J).card) = (1 + w) ^ S.card * w := by
      rw [← ih, sum_mul]
      refine sum_congr rfl fun J hJ ↦ ?_
      rw [card_insert_of_notMem (fun e ↦ ha (mem_powerset.mp hJ e)), pow_succ]
    rw [h]
    ring

private theorem weighted_samples {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    (v : ι) (S : Finset ι) (hneigh : ∀ x ∈ S, G.Adj v x) :
    ∑ J ∈ samples G S, (1 / 8 : ℝ) ^ J.card ≤ √(samples G S).card := by
  obtain ⟨A, hA, hhalf⟩ := half_independent hloc v S hneigh
  obtain ⟨hsub, hind⟩ := mem_samples.mp hA
  have hcard : (2 : ℝ) ^ A.card ≤ (samples G S).card := by
    have hp : A.powerset ⊆ samples G S := by
      intro J hJ
      have h := mem_powerset.mp hJ
      exact mem_samples.mpr ⟨h.trans hsub, hind.subset h⟩
    have h := card_le_card hp
    rw [card_powerset] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ J ∈ S.powerset, (1 / 8 : ℝ) ^ J.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = (1 + 1 / 8 : ℝ) ^ S.card := weighted_powerset _ _
    _ ≤ √(samples G S).card := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      calc
        _ = (1 + 1 / 8 : ℝ) ^ (S.card * 2) := (pow_mul _ _ _).symm
        _ ≤ (1 + 1 / 8 : ℝ) ^ (4 * A.card) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((1 + 1 / 8 : ℝ) ^ 4) ^ A.card := pow_mul _ _ _
        _ ≤ (2 : ℝ) ^ A.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ _ := hcard

/-- For a bipartite extension space of size Z the mean cardinality is at least
log Z / (2 log 8). This is the only entropy estimate in the counting argument. -/
private theorem log_samples {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    (v : ι) (S : Finset ι) (hneigh : ∀ x ∈ S, G.Adj v x) :
    (samples G S).card * Real.log (samples G S).card ≤
      2 * Real.log 8 * ∑ J ∈ samples G S, (J.card : ℝ) := by
  let Z : ℝ := (samples G S).card
  have hZ : 0 < Z := samples_pos G S
  have h (J : Finset ι) :
      Real.log Z / 2 - Real.log 8 * J.card ≤ √Z * (1 / 8 : ℝ)^J.card - 1 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < √Z * (1 / 8 : ℝ)^J.card by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hZ.le,
      Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hs := sum_le_sum (s := samples G S) fun J _ ↦ h J
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_sum, ← mul_sum] at hs
  have hw := mul_le_mul_of_nonneg_left (weighted_samples hloc v S hneigh) (Real.sqrt_nonneg Z)
  change √Z * _ ≤ √Z * √Z at hw
  rw [Real.mul_self_sqrt hZ.le] at hw
  dsimp only [Z] at hs hw
  linarith

private theorem log_extensions {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    (v : ι) (S : Finset ι) (hneigh : ∀ x ∈ S, G.Adj v x)
    (X : ℝ) (hX : 0 < X) :
    ((samples G S).card + 1 : ℝ) * Real.log X ≤
      2 * X + 2 * Real.log 8 * ∑ J ∈ samples G S, (J.card : ℝ) := by
  have hZ := samples_pos G S
  have h := Real.log_le_sub_one_of_pos (div_pos hX hZ)
  rw [Real.log_div hX.ne' hZ.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hZ.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hZ.ne'] at h'
  linarith [log_samples hloc v S hneigh, Real.log_le_sub_one_of_pos hX]

variable [Fintype ι]

private def exterior (G : SimpleGraph ι) (v : ι) (S : Finset ι) :=
  S.filter fun x ↦ x ≠ v ∧ ¬G.Adj v x

private def free (G : SimpleGraph ι) (v : ι) (B : Finset ι) :=
  (nbr G v).filter fun x ↦ ∀ y ∈ B, ¬G.Adj x y

private theorem mem_free {G : SimpleGraph ι} {v x : ι} {B : Finset ι} :
    x ∈ free G v B ↔ G.Adj v x ∧ ∀ y ∈ B, ¬G.Adj x y := by
  simp only [free, mem_filter, mem_nbr]

/-- With the exterior fixed at B, extensions consist of the vertex alone, or
an arbitrary independent subset of the free neighbors. -/
private theorem extensions (G : SimpleGraph ι) (v : ι) (B : Finset ι)
    (hb : Independent G B) (ho : ∀ x ∈ B, x ≠ v ∧ ¬G.Adj v x) :
    ((samples G univ).filter fun S ↦ exterior G v S = B) =
      insert (insert v B) ((samples G (free G v B)).image (fun J ↦ B ∪ J)) := by
  ext S
  rw [mem_filter, mem_samples, mem_insert, mem_image]
  constructor
  · rintro ⟨⟨_, hs⟩, rfl⟩
    by_cases hv : v ∈ S
    · left
      ext x
      rw [mem_insert, exterior, mem_filter]
      constructor
      · intro hx
        by_cases e : x = v
        · exact Or.inl e
        · exact Or.inr ⟨hx, e, hs _ hv _ hx⟩
      · rintro (rfl | ⟨hx, _⟩)
        · exact hv
        · exact hx
    · right
      refine ⟨S ∩ nbr G v, mem_samples.mpr ⟨?_, hs.subset inter_subset_left⟩, ?_⟩
      · intro x hx
        obtain ⟨hx, hn⟩ := mem_inter.mp hx
        exact mem_free.mpr ⟨mem_nbr.mp hn, fun y hy ↦ hs _ hx _ (mem_filter.mp hy).1⟩
      · ext x
        rw [mem_union, exterior, mem_filter, mem_inter, mem_nbr]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases h : G.Adj v x
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl ⟨hx, fun e ↦ hv (e ▸ hx), h⟩
  · rintro (rfl | ⟨J, hj, rfl⟩)
    · refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxb <;> rcases mem_insert.mp hy with rfl | hyb
        · exact hxy.ne rfl
        · exact (ho _ hyb).2 hxy
        · exact (ho _ hxb).2 hxy.symm
        · exact hb _ hxb _ hyb hxy
      · ext x
        rw [exterior, mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, h, _⟩
          · exact (h rfl).elim
          · exact hx
        · exact fun hx ↦ ⟨Or.inr hx, ho _ hx⟩
    · obtain ⟨hsub, hind⟩ := mem_samples.mp hj
      refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hb _ hx _ hy hxy
        · exact (mem_free.mp (hsub hy)).2 _ hx hxy.symm
        · exact (mem_free.mp (hsub hx)).2 _ hy hxy
        · exact hind _ hx _ hy hxy
      · ext x
        rw [exterior, mem_filter, mem_union]
        constructor
        · rintro ⟨hx | hx, _, hn⟩
          · exact hx
          · exact (hn (mem_free.mp (hsub hx)).1).elim
        · exact fun hx ↦ ⟨Or.inl hx, ho _ hx⟩

private def score (G : SimpleGraph ι) (X : ℝ) (v : ι) (S : Finset ι) : ℝ :=
  Real.log X - (if v ∈ S then 2 * X else 0) -
    2 * Real.log 8 * (S ∩ nbr G v).card

private theorem fiber_score {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    {X : ℝ} (hX : 0 < X) (v : ι) (B : Finset ι) :
    ∑ S ∈ (samples G univ).filter (fun S ↦ exterior G v S = B), score G X v S ≤ 0 := by
  by_cases hn : ((samples G univ).filter fun S ↦ exterior G v S = B).Nonempty
  · obtain ⟨S, hS⟩ := hn
    obtain ⟨hS, e⟩ := mem_filter.mp hS
    have hb : Independent G B := by
      rw [← e]
      exact (mem_samples.mp hS).2.subset (filter_subset _ _)
    have ho (x) (hx : x ∈ B) : x ≠ v ∧ ¬G.Adj v x := by
      rw [← e] at hx
      exact (mem_filter.mp hx).2
    have hv : v ∉ B := fun h ↦ (ho _ h).1 rfl
    have hno (J) (hJ : J ∈ samples G (free G v B)) : v ∉ B ∪ J := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hv h
      · exact (mem_free.mp ((mem_samples.mp hJ).1 h)).1.ne rfl
    have hproj (J) (hJ : J ∈ samples G (free G v B)) : (B ∪ J) ∩ nbr G v = J := by
      ext x
      rw [mem_inter, mem_union, mem_nbr]
      constructor
      · rintro ⟨hx | hx, ha⟩
        · exact ((ho _ hx).2 ha).elim
        · exact hx
      · exact fun hx ↦ ⟨Or.inr hx, (mem_free.mp ((mem_samples.mp hJ).1 hx)).1⟩
    have hnot : insert v B ∉ (samples G (free G v B)).image (fun J ↦ B ∪ J) := by
      intro h
      obtain ⟨J, hJ, he⟩ := mem_image.mp h
      apply hno J hJ
      rw [he]
      exact mem_insert_self v B
    have hinj : Set.InjOn (fun J ↦ B ∪ J) (↑(samples G (free G v B)) : Set (Finset ι)) := by
      intro J hJ K hK he
      exact (hproj J hJ).symm.trans
        ((congrArg (fun T ↦ T ∩ nbr G v) he).trans (hproj K hK))
    have hz : insert v B ∩ nbr G v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, ha⟩ := mem_inter.mp hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (mem_nbr.mp ha).ne rfl
      · exact (ho _ hx).2 (mem_nbr.mp ha)
    rw [extensions G v B hb ho, sum_insert hnot, sum_image hinj]
    have hsum : (∑ J ∈ samples G (free G v B), score G X v (B ∪ J)) =
        ∑ J ∈ samples G (free G v B), (Real.log X - 2 * Real.log 8 * J.card) := by
      refine sum_congr rfl fun J hJ ↦ ?_
      simp only [score, ite_eq_right (hno J hJ), sub_zero, hproj J hJ]
    rw [hsum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hs := log_extensions hloc v (free G v B) (fun _ h ↦ (mem_free.mp h).1) X hX
    simp only [score, mem_insert_self, ite_true, hz, card_empty, Nat.cast_zero, mul_zero, sub_zero]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]

private theorem expected_score {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    {X : ℝ} (hX : 0 < X) (v : ι) :
    ∑ S ∈ samples G univ, score G X v S ≤ 0 := by
  rw [← sum_fiberwise (samples G univ) (exterior G v) (score G X v)]
  exact sum_nonpos fun B _ ↦ fiber_score hloc hX v B

private theorem count_neighbors (G : SimpleGraph ι) (S : Finset ι) :
    ∑ v, ((S ∩ nbr G v).card : ℝ) = ∑ x ∈ S, ((nbr G x).card : ℝ) := by
  calc
    _ = ∑ v, ∑ x ∈ S, if G.Adj x v then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← sum_filter]
      have he : S ∩ nbr G v = S.filter fun x ↦ G.Adj x v := by
        ext x
        simp only [mem_inter, mem_nbr, mem_filter, G.adj_comm (v := v)]
      rw [he]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_filter]
      simp [nbr]

/-- A neighborhood splits into two independent sets. -/
theorem degree_le_double {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    {A : ℕ} (hmax : ∀ S : Finset ι, G.IsIndepSet (S : Set ι) → S.card ≤ A)
    (v : ι) : ((nbr G v).card : ℝ) ≤ 2 * A := by
  obtain ⟨B, hB, h⟩ := half_independent hloc v (nbr G v) (fun _ h ↦ mem_nbr.mp h)
  have hm := hmax B fun x hx y hy _ ↦ (mem_samples.mp hB).2 x hx y hy
  exact_mod_cast (show (nbr G v).card ≤ 2 * A by omega)

/-- Local counting with an arbitrary maximum-degree bound, used on the induced
low-degree subgraph in the average-degree estimate. -/
theorem boundedDegreeCount {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    {X : ℝ} (hX : 0 < X) {A : ℕ}
    (hmax : ∀ S : Finset ι, G.IsIndepSet (S : Set ι) → S.card ≤ A)
    {d : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v, ((nbr G v).card : ℝ) ≤ d) :
    (Fintype.card ι : ℝ) * Real.log X ≤ 2 * X * A + 2 * Real.log 8 * (d * A) := by
  have hsum : ∑ S ∈ samples G univ, ∑ v, score G X v S ≤ 0 := by
    rw [sum_comm]
    exact sum_nonpos fun v _ ↦ expected_score hloc hX v
  by_contra! hbad
  apply hsum.not_gt
  have hn : (samples G univ).Nonempty :=
    ⟨∅, mem_samples.mpr ⟨empty_subset _, by simp [Independent]⟩⟩
  refine sum_pos (fun S hS ↦ ?_) hn
  have hsize : (S.card : ℝ) ≤ A := by
    exact_mod_cast hmax S (fun x hx y hy _ ↦ (mem_samples.mp hS).2 x hx y hy)
  have hsub : ∑ x ∈ S, ((nbr G x).card : ℝ) ≤ d * A := by
    calc
      _ ≤ ∑ _x ∈ S, d := sum_le_sum fun x _ ↦ hdeg x
      _ = d * S.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize hd
  have he : (∑ v, if v ∈ S then 2 * X else 0) = S.card * (2 * X) := by
    rw [← sum_filter]
    simp
  simp only [score, sum_sub_distrib, he, sum_const, nsmul_eq_mul, card_univ, ← mul_sum,
    count_neighbors]
  have hlog : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hsize hX.le, mul_le_mul_of_nonneg_left hsub hlog]

private theorem average_bound {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    {X : ℝ} (hX : 0 < X) {A : ℕ} (hmax : ∀ S ∈ samples G univ, S.card ≤ A) :
    Fintype.card ι * Real.log X ≤ 2 * X * A + 4 * Real.log 8 * (A : ℝ)^2 := by
  have h : ∀ S : Finset ι, G.IsIndepSet (S : Set ι) → S.card ≤ A :=
    fun S hS ↦ hmax S (mem_samples.mpr ⟨subset_univ _,
      fun x hx y hy hxy ↦ hS hx hy hxy.ne hxy⟩)
  have b := boundedDegreeCount hloc hX h (by positivity : 0 ≤ 2 * (A : ℝ))
    (degree_le_double hloc h)
  linarith

private theorem numeric_bound {m a : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a)
    (h : m * Real.log (√(2 * m)) ≤ 2 * √(2 * m) * a + 4 * Real.log 8 * a^2) :
    √(m * Real.log (2 * m)) ≤ 16 * a := by
  have hm' : 0 < m := by linarith
  have hlog : 1 / 2 ≤ Real.log (2 * m) := by
    have hhalf := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hhalf
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 2 * m by linarith)]
  have hpos : 0 ≤ m * Real.log (2 * m) := mul_nonneg hm'.le (by linarith)
  let s := √(m * Real.log (2 * m))
  have hs : s ^ 2 = m * Real.log (2 * m) := Real.sq_sqrt hpos
  have hs' : 0 ≤ s := Real.sqrt_nonneg _
  have hcomp : √(2 * m) ≤ 2 * s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, hs]
    nlinarith [mul_le_mul_of_nonneg_left hlog hm'.le]
  rw [Real.log_sqrt (by positivity)] at h
  have h8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
  have hs2 : s^2 ≤ 8 * s * a + 56 * a^2 := by
    linarith [mul_le_mul_of_nonneg_right hcomp ha, mul_le_mul_of_nonneg_right h8 (sq_nonneg a)]
  change s ≤ _
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < s + 8 * a by linarith)]

end LocalCounting

open LocalCounting

/-- **Independent sets in locally bipartite graphs** (lem:count). The absolute
constant 1/16 works simultaneously for every finite graph. -/
theorem independentSetOfLocallyBipartite [Fintype ι] (G : SimpleGraph ι)
    (hloc : LocallyBipartite G) :
    ∃ S : Finset ι, G.IsIndepSet (S : Set ι) ∧ (Nonempty ι → S.Nonempty) ∧
      √((Fintype.card ι : ℝ) * Real.log (2 * Fintype.card ι)) ≤ 16 * S.card := by
  have hn : (samples G univ).Nonempty :=
    ⟨∅, mem_samples.mpr ⟨empty_subset _, by simp [Independent]⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image (samples G univ) card hn
  refine ⟨S, ?_, ?_, ?_⟩
  · exact fun x hx y hy _ ↦ (mem_samples.mp hS).2 x hx y hy
  · rintro ⟨x⟩
    have hx : ({x} : Finset ι) ∈ samples G univ := by
      refine mem_samples.mpr ⟨subset_univ _, ?_⟩
      intro a ha b hb hab
      exact hab.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    exact card_pos.mp ((by simp : 0 < ({x} : Finset ι).card).trans_le (hmax _ hx))
  · by_cases h : Nonempty ι
    · have hm : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
      exact numeric_bound hm (by positivity) (average_bound hloc (by positivity) hmax)
    · have : IsEmpty ι := not_nonempty_iff.mp h
      simp

end GroupOptimization.TrimodularIP
