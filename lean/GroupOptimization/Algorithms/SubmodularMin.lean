import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import GroupOptimization.Statements.SchrijverSFM
import GroupOptimization.Computation.IntArithProgram
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace GroupOptimization.SchrijverSFM

noncomputable section
open scoped Classical
variable {n : ℕ}

private def before (o : Order n) (A : Finset (Fin n)) (v : Fin n) :=
  A.filter fun u ↦ o u < o v

private def marginal (f : ValueFunction n) (o : Order n) (A : Finset (Fin n)) (v : Fin n) :=
  f (insert v (before o A v)) - f (before o A v)

private theorem greedy_eq_marginal (f : ValueFunction n) (o : Order n) (v : Fin n) :
    greedy f o v = marginal f o Finset.univ v := by
  unfold greedy marginal before
  congr 2
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [le_iff_eq_or_lt, o.injective.eq_iff]

private theorem sum_marginal (f : ValueFunction n) (o : Order n) (A : Finset (Fin n)) :
    ∑ v ∈ A, marginal f o A v = f A - f ∅ := by
  induction A using Finset.induction_on_max_value o with
  | empty => simp
  | insert a A ha hmax ih =>
    have hlt : ∀ v ∈ A, o v < o a := fun v hv ↦
      (hmax v hv).lt_of_ne (fun h ↦ ha (o.injective h ▸ hv))
    have hall : before o (insert a A) a = A := by
      simp [before, Finset.filter_insert, Finset.filter_true_of_mem hlt]
    have hrest (v) (hv : v ∈ A) : before o (insert a A) v = before o A v := by
      simp [before, Finset.filter_insert, not_lt_of_ge (hmax v hv)]
    rw [Finset.sum_insert ha]
    calc
      _ = (f (insert a A) - f A) + ∑ v ∈ A, marginal f o A v := by
        congr 1
        · simp [marginal, hall]
        · exact Finset.sum_congr rfl fun v hv ↦ by simp [marginal, hrest v hv]
      _ = _ := by rw [ih]; abel

private theorem diminishing {f : ValueFunction n} (hs : Submodular f)
    {A B : Finset (Fin n)} {v : Fin n} (hAB : A ⊆ B) (hv : v ∉ B) :
    f (insert v B) - f B ≤ f (insert v A) - f A := by
  have hi : (insert v A) ∩ B = A := by ext u; grind
  have hu : (insert v A) ∪ B = insert v B := by ext u; grind
  have h := hs (insert v A) B
  rw [hi, hu] at h
  linarith

private theorem sum_greedy (f : ValueFunction n) (o : Order n) :
    ∑ v, greedy f o v = f Finset.univ - f ∅ := by
  simpa only [greedy_eq_marginal] using sum_marginal f o Finset.univ

theorem greedyBases : GreedyBases := by
  intro n f hs hz o
  refine ⟨fun A ↦ ?_, by simp [sum_greedy, hz]⟩
  calc
    ∑ v ∈ A, greedy f o v ≤ ∑ v ∈ A, marginal f o A v := by
      apply Finset.sum_le_sum
      intro v _
      rw [greedy_eq_marginal]
      apply diminishing hs
      · intro u hu
        simpa [before] using (Finset.mem_filter.mp hu).2
      · simp [before]
    _ = f A := by simp [sum_marginal, hz]

private theorem greedy_tight {f : ValueFunction n} (hz : f ∅ = 0) (o : Order n)
    {A : Finset (Fin n)} (hA : ∀ v ∈ A, ∀ u, o u < o v → u ∈ A) :
    ∑ v ∈ A, greedy f o v = f A := by
  have heq (v) (hv : v ∈ A) : before o Finset.univ v = before o A v := by
    ext u
    simp [before, and_iff_right_of_imp (hA v hv u)]
  calc
    _ = ∑ v ∈ A, marginal f o A v := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [greedy_eq_marginal, marginal, heq v hv]
    _ = _ := by simp [sum_marginal, hz]

private theorem sum_point (f : ValueFunction n) (w : Mixture n) (A : Finset (Fin n)) :
    ∑ u ∈ A, point f w u = ∑ o ∈ w.support, w o * ∑ u ∈ A, greedy f o u := by
  simp only [point, Finset.mul_sum]
  exact Finset.sum_comm

private theorem point_mem_base {f : ValueFunction n} {w : Mixture n} (hs : Submodular f)
    (hz : f ∅ = 0) (hw : ConvexWeights w) : point f w ∈ basePolyhedron f := by
  constructor
  · intro A
    rw [sum_point]
    calc
      _ ≤ ∑ o ∈ w.support, w o * f A := Finset.sum_le_sum fun o ho ↦
        mul_le_mul_of_nonneg_left ((greedyBases n f hs hz o).1 A) (hw.1 o ho).le
      _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]
  · simp_rw [sum_point, sum_greedy, hz, sub_zero, ← Finset.sum_mul, hw.2, one_mul]

/-! Shortest paths with the sentinel used by the caller. -/

private def HasPath (f : ValueFunction n) (w : Mixture n) (v : Fin n) (k : ℕ) :=
  ∃ path : Fin (k + 1) → Fin n, 0 < point f w (path 0) ∧ path (Fin.last k) = v ∧
    ∀ j : Fin k, Arc w (path j.castSucc) (path j.succ)

private theorem distance_le_n (f : ValueFunction n) (w : Mixture n) (v : Fin n) :
    distance f w v ≤ n := Nat.sInf_le (Set.mem_insert _ _)

private theorem HasPath.bound {f : ValueFunction n} {w : Mixture n} {v : Fin n} {k : ℕ}
    (h : HasPath f w v k) : distance f w v ≤ k :=
  Nat.sInf_le (Set.mem_insert_of_mem _ h)

private theorem path_at_distance {f : ValueFunction n} {w : Mixture n} {v : Fin n}
    (h : distance f w v < n) : HasPath f w v (distance f w v) := by
  have hm := Nat.sInf_mem (Set.insert_nonempty n {k | HasPath f w v k})
  exact (Set.mem_insert_iff.mp hm).resolve_left (ne_of_lt h)

private theorem HasPath.append {f : ValueFunction n} {w : Mixture n} {u v : Fin n} {k : ℕ}
    (h : HasPath f w u k) (a : Arc w u v) : HasPath f w v (k+1) := by
  obtain ⟨p, hp, hu, he⟩ := h
  refine ⟨Fin.lastCases v p, ?_, by simp, ?_⟩
  · change 0 < point f w (Fin.lastCases v p (Fin.castSucc 0))
    rw [Fin.lastCases_castSucc]
    exact hp
  · intro j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last, hu] using a
    | cast j =>
        change Arc w (Fin.lastCases v p j.castSucc.castSucc) (Fin.lastCases v p j.succ.castSucc)
        simpa only [Fin.lastCases_castSucc] using he j

private theorem distance_le_step {f : ValueFunction n} {w : Mixture n} {u v : Fin n}
    (a : Arc w u v) : distance f w v ≤ distance f w u + 1 := by
  by_cases hu : distance f w u < n
  · exact ((path_at_distance hu).append a).bound
  · have := distance_le_n f w v
    omega

private theorem distance_pred {f : ValueFunction n} {w : Mixture n} {v : Fin n} {k : ℕ}
    (he : distance f w v = k + 1) (hv : distance f w v < n) :
    ∃ u, Arc w u v ∧ distance f w u = k := by
  have h := path_at_distance hv
  rw [he] at h
  obtain ⟨p, hp, hlast, ha⟩ := h
  let u := p (Fin.last k).castSucc
  have a : Arc w u v := by simpa [u, Fin.succ_last, hlast] using ha (Fin.last k)
  have pref : HasPath f w u k := by
    exact ⟨fun i ↦ p i.castSucc, hp, rfl, fun j ↦ ha j.castSucc⟩
  have := pref.bound
  have := distance_le_step (f := f) a
  exact ⟨u, a, by omega⟩

private theorem distance_levels {f : ValueFunction n} {w : Mixture n} {v : Fin n}
    (hv : distance f w v < n) {k : ℕ} (hk : k ≤ distance f w v) :
    ∃ u, distance f w u = k := by
  generalize he : distance f w v = d at hk hv
  induction d generalizing v with
  | zero => exact ⟨v, by omega⟩
  | succ d ih =>
    by_cases ht : k = d + 1
    · exact ⟨v, he.trans ht.symm⟩
    obtain ⟨u, _, hu⟩ := distance_pred he (by omega)
    exact ih hu (by omega) (by omega)

/-- The sentinel denotes genuine unreachability even when an arc is appended to
a path of length n−1. Such a shortest path already realizes every finite level. -/
private theorem reachable_step {f : ValueFunction n} {w : Mixture n} {u v : Fin n}
    (hu : distance f w u < n) (a : Arc w u v) : distance f w v < n := by
  by_contra! h
  have hv : distance f w v = n := le_antisymm (distance_le_n ..) h
  have hstep := distance_le_step (f := f) a
  have sub : Finset.range (n+1) ⊆ Finset.univ.image (distance f w) := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases he : k = n
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv.trans he.symm⟩
    obtain ⟨z, hz⟩ := distance_levels hu (k := k) (by omega)
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  simp at hc

private theorem distance_zero_iff {f : ValueFunction n} {w : Mixture n} {v : Fin n} :
    distance f w v = 0 ↔ 0 < point f w v := by
  have hn := v.isLt
  constructor
  · intro h
    have path := path_at_distance (v := v) (f := f) (w := w) (by omega)
    rw [h] at path
    obtain ⟨p, hp, he, _⟩ := path
    exact he ▸ hp
  · intro h
    have path : HasPath f w v 0 := ⟨fun _ ↦ v, h, rfl, Fin.elim0⟩
    exact Nat.le_zero.mp path.bound

theorem terminalOptimality : TerminalOptimality := by
  intro n f w hs hz hw ht
  let X := unreachable f w
  have hb := point_mem_base hs hz hw
  have hmem (v) : v ∈ X ↔ distance f w v = n := by simp [X, unreachable]
  have htight : ∑ u ∈ X, point f w u = f X := by
    rw [sum_point]
    calc
      _ = ∑ o ∈ w.support, w o * f X := by
        refine Finset.sum_congr rfl fun o ho ↦ congrArg _ (greedy_tight hz o ?_)
        intro v hv u hlt
        by_contra h
        have hu := lt_of_le_of_ne (distance_le_n f w u) (fun e ↦ h ((hmem u).2 e))
        exact (reachable_step hu ⟨o, ho, hlt⟩).ne ((hmem v).1 hv)
      _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]
  refine ⟨hb, htight, fun A ↦ ?_⟩
  have hneg (u) (hu : u ∈ X) : point f w u ≤ 0 := by
    by_contra! h
    have := distance_zero_iff.mpr h
    have := (hmem u).mp hu
    have := u.isLt
    omega
  rw [← htight]
  apply le_trans _ (hb.1 A)
  calc
    _ ≤ ∑ u ∈ X ∩ A, point f w u := by
      apply Finset.sum_le_sum_of_subset_of_nonpos Finset.inter_subset_left
      exact fun u hu _ ↦ hneg u hu
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      intro u hu hout
      exact le_of_not_gt fun h ↦ hout (Finset.mem_inter.mpr ⟨ht u h, hu⟩)

/-! Reduction in the hyperplane of equal coordinate sums. -/

private theorem independent_card {f : ValueFunction n} {S : Finset (Order n)}
    (hi : AffineIndepOn ℚ (greedy f) (S : Set (Order n))) : S.card ≤ max 1 n := by
  classical
  let pts : S → Vector n := fun o ↦ greedy f o.val
  have h := (show AffineIndependent ℚ pts from hi).card_le_finrank_succ
  rw [Fintype.card_coe] at h
  by_cases hn : n = 0
  · subst n
    simpa using (Finset.card_le_univ S)
  have : NeZero n := ⟨hn⟩
  let total : Vector n →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ ∑ u, x u
      map_add' := fun x y ↦ Finset.sum_add_distrib
      map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
  have hsub : vectorSpan ℚ (Set.range pts) ≤ LinearMap.ker total := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨o, rfl⟩, _, ⟨p, rfl⟩, rfl⟩
    change ∑ u, (greedy f o.val u - greedy f p.val u) = 0
    simp [Finset.sum_sub_distrib, sum_greedy]
  have hproper : LinearMap.ker total ≠ ⊤ := by
    intro eqtop
    have hm : (fun u : Fin n ↦ if u = 0 then (1 : ℚ) else 0) ∈ LinearMap.ker total := by
      rw [eqtop]; trivial
    change (∑ u : Fin n, if u = 0 then (1 : ℚ) else 0) = 0 at hm
    simp at hm
  have hd : Module.finrank ℚ (LinearMap.ker total) < n := by
    simpa using Submodule.finrank_lt hproper
  exact (h.trans (Nat.succ_le_succ (Submodule.finrank_mono hsub))).trans (hd.trans_le (le_max_right 1 n))

private theorem sum_on_support {w : Mixture n} {S : Finset (Order n)} (hS : w.support ⊆ S)
    (g : Order n → ℚ → ℚ) (hg : ∀ o, g o 0 = 0) :
    ∑ o ∈ w.support, g o (w o) = ∑ o ∈ S, g o (w o) := by
  apply Finset.sum_subset hS
  intro o _ ho
  rw [Finsupp.notMem_support_iff.mp ho, hg]

private theorem rational_relation {f : ValueFunction n} {S : Finset (Order n)}
    (hi : ¬ AffineIndepOn ℚ (greedy f) (S : Set (Order n))) :
    ∃ a : Order n → ℚ, (∑ o ∈ S, a o) = 0 ∧
      (∀ u, (∑ o ∈ S, a o * greedy f o u) = 0) ∧ ∃ p ∈ S, 0 < a p := by
  classical
  change ¬ AffineIndependent ℚ (fun o : S ↦ greedy f o.val) at hi
  rw [affineIndependent_iff_of_fintype] at hi
  push Not at hi
  obtain ⟨a, hsum, hpoint, p, hp⟩ := hi
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hpoint
  let b : Order n → ℚ := fun o ↦ if h : o ∈ S then a ⟨o,h⟩ else 0
  have hb (o : S) : b o.val = a o := by simp [b, o.property]
  have hb0 : ∑ o ∈ S, b o = 0 := by
    rw [← Finset.sum_coe_sort]
    simpa only [hb] using hsum
  refine ⟨b, hb0, fun u ↦ ?_, ?_⟩
  · rw [← Finset.sum_coe_sort]
    simpa only [hb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hpoint u
  · apply Finset.exists_pos_of_sum_zero_of_exists_nonzero b hb0
    exact ⟨p.val, p.property, (hb p).trans_ne hp⟩

/-- A minimum-ratio step works with any dependence of the displayed points.
This also provides the weight update for an integer dependence. -/
private theorem eliminate {f : ValueFunction n} {w : Mixture n} (hw : ConvexWeights w)
    (a : Order n → ℚ) (h0 : (∑ o ∈ w.support, a o) = 0)
    (ha : ∀ u, (∑ o ∈ w.support, a o * greedy f o u) = 0)
    (hpos : ∃ p ∈ w.support, 0 < a p) :
    ∃ p ∈ w.support, 0 < a p ∧ ∃ z : Mixture n,
      let τ := w p / a p
      (∀ o ∈ w.support, 0 < a o → τ ≤ w o / a o) ∧
      (∀ o ∈ w.support, z o = w o - τ * a o) ∧
      z.support ⊆ w.support ∧ p ∉ z.support ∧ ConvexWeights z ∧ point f z = point f w := by
  classical
  let S := w.support.filter fun o ↦ 0 < a o
  have hS : S.Nonempty := by
    obtain ⟨p, hp, ha⟩ := hpos
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, ha⟩⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun o ↦ w o / a o) hS
  obtain ⟨hpw, hpa⟩ := Finset.mem_filter.mp hp
  let τ := w p / a p
  have hτ : 0 ≤ τ := (div_pos (hw.1 p hpw) hpa).le
  have hmin' (o) (ho : o ∈ w.support) (h : 0 < a o) : τ ≤ w o / a o :=
    hmin o (Finset.mem_filter.mpr ⟨ho, h⟩)
  let z : Mixture n := Finsupp.indicator w.support (fun o _ ↦ w o - τ * a o)
  have heq (o) (ho : o ∈ w.support) : z o = w o - τ * a o := Finsupp.indicator_of_mem ho _
  have hsub : z.support ⊆ w.support := Finsupp.support_indicator_subset _ _
  refine ⟨p, hpw, hpa, z, hmin', heq, hsub, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Finsupp.notMem_support_iff, heq p hpw]
    simp [τ, hpa.ne']
  · intro o ho
    apply lt_of_le_of_ne _ (Finsupp.mem_support_iff.mp ho).symm
    rw [heq o (hsub ho), sub_nonneg]
    by_cases h : 0 < a o
    · exact (le_div_iff₀ h).mp (hmin' o (hsub ho) h)
    · exact (mul_nonpos_of_nonneg_of_nonpos hτ (le_of_not_gt h)).trans (hw.1 o (hsub ho)).le
  · rw [sum_on_support hsub (fun _ q ↦ q) (fun _ ↦ rfl)]
    calc
      _ = ∑ o ∈ w.support, (w o - τ * a o) := Finset.sum_congr rfl heq
      _ = 1 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, hw.2]; ring
  · funext u
    unfold point
    rw [sum_on_support hsub (fun o q ↦ q * greedy f o u) (fun _ ↦ zero_mul _)]
    calc
      _ = ∑ o ∈ w.support, (w o * greedy f o u - τ * (a o * greedy f o u)) := by
        apply Finset.sum_congr rfl
        intro o ho
        rw [heq o ho]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha u]; ring

private theorem reduceWeights (f : ValueFunction n) (w : Mixture n) (hw : ConvexWeights w) :
    ∃ kept, Reduces f w kept := by
  classical
  by_cases hi : AffineIndepOn ℚ (greedy f) (w.support : Set (Order n))
  · exact ⟨w, hw, Finset.Subset.rfl, rfl, hi, independent_card hi⟩
  obtain ⟨a, h0, ha, hpos⟩ := rational_relation hi
  obtain ⟨p, hp, _, z, _, _, hz, hpz, hzw, hzpt⟩ := eliminate hw a h0 ha hpos
  have hlt : z.support.card < w.support.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hz, fun he ↦ hpz (he ▸ hp)⟩)
  obtain ⟨kept, hk, hsub, hpt, hind, hcard⟩ := reduceWeights f z hzw
  exact ⟨kept, hk, hsub.trans hz, hpt.trans hzpt, hind, hcard⟩
termination_by w.support.card

theorem supportReduction : SupportReduction := fun _ ↦ reduceWeights

/-! Moving one vertex and the signs of the exchange column. -/

private theorem exists_move (o : Order n) {s v : Fin n} (hsv : o s < o v) :
    ∃ p, MovedBefore o p s v := by
  let b (u : Fin n) := if u = v then (o s).val
    else if o s ≤ o u ∧ o u < o v then (o u).val + 1 else (o u).val
  have hb (u) : b u < n := by
    dsimp [b]
    split_ifs <;> have := (o s).isLt <;> have := (o v).isLt <;> have := (o u).isLt <;> omega
  let rank (u : Fin n) : Fin n := ⟨b u, hb u⟩
  have inj : Function.Injective rank := by
    intro x y h
    have he : b x = b y := congrArg Fin.val h
    by_contra hxy
    have ne : (o x).val ≠ (o y).val := fun h ↦ hxy (o.injective (Fin.ext h))
    have xy (z : Fin n) (hz : z ≠ v) : (o z).val ≠ (o v).val := fun e ↦ hz (o.injective (Fin.ext e))
    have ex := xy x
    have ey := xy y
    dsimp [b] at he
    split_ifs at he <;> first | subst x; omega | subst y; omega | omega
  exact ⟨Equiv.ofBijective rank inj.bijective_of_finite, fun _ ↦ rfl⟩

private theorem moved_before_sets {o p : Order n} {s v : Fin n} (hsv : o s < o v)
    (hp : MovedBefore o p s v) :
    before p Finset.univ v = before o Finset.univ s ∧
    (∀ u, o s ≤ o u → o u < o v →
      before p Finset.univ u = insert v (before o Finset.univ u)) ∧
    ∀ u, o u < o s ∨ o v < o u → before p Finset.univ u = before o Finset.univ u := by
  have hv := hp v
  simp only at hv
  constructor
  · ext x
    simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hv, hp x]
    split_ifs <;> subst_vars <;> omega
  constructor
  · intro u hsu huv
    have hne : u ≠ v := fun e ↦ huv.ne (congrArg o e)
    have hu := hp u
    simp [hne, hsu, huv] at hu
    ext x
    simp only [before, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hu, hp x]
    by_cases hx : x = v
    · simp [hx, Fin.le_def.mp hsu]
    have hxv : (o x).val ≠ (o v).val := fun he ↦ hx (o.injective (Fin.ext he))
    split_ifs <;> omega
  · intro u hu
    have hne : u ≠ v := by rintro rfl; omega
    have hout : ¬ (o s ≤ o u ∧ o u < o v) := by omega
    have hr := hp u
    simp [hne, hout] at hr
    ext x
    simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hr, hp x]
    split_ifs <;> subst_vars <;> omega

private theorem moved_column {f : ValueFunction n} (hs : Submodular f)
    {o p : Order n} {s v : Fin n} (hsv : o s < o v) (hp : MovedBefore o p s v) :
    let col := fun u ↦ greedy f p u - greedy f o u
    0 ≤ col v ∧ (∀ u, u ≠ v → col u ≤ 0) ∧
      (∀ u, o u < o s ∨ o v < o u → col u = 0) := by
  obtain ⟨hv, hmid, hout⟩ := moved_before_sets hsv hp
  have outside (u) (h : o u < o s ∨ o v < o u) : greedy f p u = greedy f o u := by
    simp [greedy_eq_marginal, marginal, hout u h]
  refine ⟨?_, ?_, fun u h ↦ sub_eq_zero.mpr (outside u h)⟩
  · simp only [sub_nonneg, greedy_eq_marginal, marginal, hv]
    apply diminishing hs
    · intro x hx
      simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans hsv
    · simp [before]
  · intro u hne
    rcases lt_or_ge (o u) (o s) with hu | hsu
    · exact sub_nonpos.mpr (outside u (.inl hu)).le
    rcases lt_or_ge (o u) (o v) with huv | hvu
    · simp only [sub_nonpos, greedy_eq_marginal, marginal, hmid u hsu huv]
      apply diminishing hs (Finset.subset_insert ..)
      simp [before, hne]
    · exact sub_nonpos.mpr (outside u (.inr (hvu.lt_of_ne (fun e ↦ hne (o.injective e.symm))))).le

private theorem triangular_solve (o : Order n) (t : Fin n) (col : Fin n → Vector n)
    (A : Finset (Fin n)) (hd : ∀ v ∈ A, 0 < col v v)
    (hoff : ∀ v ∈ A, ∀ u, u ≠ v → col v u ≤ 0) :
    ∃ k : Fin n → ℚ, ∀ v ∈ A, 0 ≤ k v ∧
      k v * col v v + ∑ w ∈ A.filter (fun w ↦ o v < o w), k w * col w v =
        (if v = t then 1 else 0) := by
  classical
  induction A using Finset.induction_on_min_value o with
  | empty => exact ⟨0, by simp⟩
  | insert a A ha hmin ih =>
    have ins : A ⊆ insert a A := Finset.subset_insert _ _
    obtain ⟨k, hk⟩ := ih (fun v hv ↦ hd v (ins hv)) (fun v hv ↦ hoff v (ins hv))
    let R := ∑ w ∈ A, k w * col w a
    let b : ℚ := if a = t then 1 else 0
    let x := (b - R) / col a a
    have hD := hd a (Finset.mem_insert_self ..)
    have hR : R ≤ 0 := Finset.sum_nonpos fun w hw ↦
      mul_nonpos_of_nonneg_of_nonpos (hk w hw).1 (hoff w (ins hw) a (fun e ↦ ha (e ▸ hw)))
    have hb : 0 ≤ b := by dsimp [b]; split <;> norm_num
    have hgt (w) (hw : w ∈ A) : o a < o w :=
      (hmin w hw).lt_of_ne (fun he ↦ ha (o.injective he ▸ hw))
    let k' := Function.update k a x
    have heq (w) (hw : w ∈ A) : k' w = k w :=
      Function.update_of_ne (show w ≠ a from fun he ↦ ha (he ▸ hw)) ..
    refine ⟨k', fun v hv ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · have hf : (insert v A).filter (fun w ↦ o v < o w) = A := by
        simp [Finset.filter_insert, Finset.filter_true_of_mem hgt]
      rw [hf]
      have hx : k' v = x := Function.update_self ..
      rw [hx]
      refine ⟨div_nonneg (sub_nonneg.mpr (hR.trans hb)) hD.le, ?_⟩
      change x * col v v + _ = b
      have hsum : ∑ w ∈ A, k' w * col w v = R :=
        Finset.sum_congr rfl fun w hw ↦ by rw [heq w hw]
      rw [hsum]
      dsimp [x]
      field_simp
      abel
    · have hf : (insert a A).filter (fun w ↦ o v < o w) = A.filter (fun w ↦ o v < o w) := by
        simp [Finset.filter_insert, not_lt_of_ge (hmin v hv)]
      rw [hf, heq v hv]
      have hsum : ∑ w ∈ A.filter (fun w ↦ o v < o w), k' w * col w v =
          ∑ w ∈ A.filter (fun w ↦ o v < o w), k w * col w v :=
        Finset.sum_congr rfl fun w hw ↦ by rw [heq w (Finset.mem_filter.mp hw).1]
      simpa only [hsum] using hk v hv

private theorem interval_mem {o : Order n} {s t u : Fin n} :
    u ∈ interval o s t ↔ o s < o u ∧ o u ≤ o t := by simp [interval]

private theorem lifted_rows {o : Order n} {s t : Fin n} (hst : o s < o t)
    (col : Fin n → Vector n) (k : Fin n → ℚ)
    (hsum : ∀ w ∈ interval o s t, (∑ u, col w u) = 0)
    (hout : ∀ w ∈ interval o s t, ∀ u, o u < o s ∨ o w < o u → col w u = 0)
    (hrow : ∀ v ∈ interval o s t, k v * col v v +
      ∑ w ∈ (interval o s t).filter (fun w ↦ o v < o w), k w * col w v =
      (if v = t then 1 else 0)) :
    ∀ u, ∑ w ∈ interval o s t, k w * col w u = direction s t u := by
  classical
  let I := interval o s t
  let y (u) := ∑ w ∈ I, k w * col w u
  have heq (u) (hne : u ≠ s) : y u = direction s t u := by
    by_cases hu : u ∈ I
    · let T := I.filter (fun w ↦ o u < o w)
      have sub : T ⊆ I.erase u := by
        intro w hw
        obtain ⟨hw, h⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_erase.mpr ⟨fun e ↦ h.ne (congrArg o e.symm), hw⟩
      have he : ∑ w ∈ T, k w * col w u = ∑ w ∈ I.erase u, k w * col w u := by
        apply Finset.sum_subset sub
        intro w hw hn
        obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
        have hle : o w ≤ o u := le_of_not_gt fun h ↦ hn (Finset.mem_filter.mpr ⟨hw,h⟩)
        rw [hout w hw u (.inr (hle.lt_of_ne (fun h ↦ hne (o.injective h)))), mul_zero]
      have h := hrow u hu
      change k u * col u u + ∑ w ∈ T, k w * col w u = _ at h
      rw [he, Finset.add_sum_erase I (fun w ↦ k w * col w u) hu] at h
      simpa [direction, hne] using h
    · have hor : o u < o s ∨ o t < o u := by
        have hne' : o u ≠ o s := fun h ↦ hne (o.injective h)
        rw [show I = interval o s t from rfl, interval_mem] at hu
        omega
      have hut : u ≠ t := by rintro rfl; exact hu (interval_mem.mpr ⟨hst, le_rfl⟩)
      have H (w) (hw : w ∈ I) : col w u = 0 := by
        apply hout w hw
        exact hor.imp_right ((interval_mem.mp hw).2.trans_lt ·)
      simpa [y, direction, hne, hut] using
        (Finset.sum_eq_zero fun w hw ↦ mul_eq_zero_of_right (k w) (H w hw))
  have hy : ∑ u, y u = 0 := by
    dsimp only [y]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun w hw ↦ by rw [← Finset.mul_sum, hsum w hw, mul_zero]
  have hd : ∑ u, direction s t u = 0 := by simp [direction, Finset.sum_sub_distrib]
  intro u
  by_cases hne : u = s
  · subst u
    have hr := Finset.sum_congr (s₁ := Finset.univ.erase s) rfl
      (fun u hu ↦ heq u (Finset.mem_erase.mp hu).1)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hy hd
    change y s = _
    linarith
  · exact heq u hne

theorem triangularExchange : TriangularExchange := by
  classical
  intro n f hs o s t hst
  let I := interval o s t
  have mex (v) : ∃ p : Order n, v ∈ I → MovedBefore o p s v := by
    by_cases hv : v ∈ I
    · obtain ⟨p,hp⟩ := exists_move o (interval_mem.mp hv).1
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨o, fun h ↦ (hv h).elim⟩
  choose m hm using mex
  let col (v u : Fin n) := greedy f (m v) u - greedy f o u
  have hcol (v) (hv : v ∈ I) := moved_column hs (interval_mem.mp hv).1 (hm v hv)
  have cols (v) (hv : v ∈ I) : MovedBefore o (m v) s v ∧ 0 ≤ col v v ∧
      (∀ u, u ≠ v → col v u ≤ 0) ∧ (∀ u, o u < o s ∨ o v < o u → col v u = 0) :=
    ⟨hm v hv, hcol v hv⟩
  have zeroSum (v) : ∑ u, col v u = 0 := by simp [col, Finset.sum_sub_distrib, sum_greedy]
  by_cases he : ∃ v ∈ I, col v v = 0
  · obtain ⟨v, hv, hzero⟩ := he
    have hn (u) : col v u ≤ 0 := by
      by_cases h : u = v
      · simpa [h] using hzero.le
      · exact (cols v hv).2.2.1 u h
    have hall (u) : col v u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun u _ ↦ hn u)).mp (zeroSum v) u (Finset.mem_univ _)
    refine ⟨⟨m, fun w ↦ if w = v then 1 else 0, 0⟩, cols,
      Or.inl ⟨rfl, v, hv, hall, fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩
    · intro w _; dsimp; split <;> norm_num
    · change (∑ w ∈ I, if w = v then (1 : ℚ) else 0) = 1
      simp [hv]
    · intro u
      change (∑ w ∈ I, (if w = v then 1 else 0) * col w u) = 0 * _
      simp [ite_mul, hall]
  · have hd (v) (hv : v ∈ I) : 0 < col v v :=
      (cols v hv).2.1.lt_of_ne (fun h ↦ he ⟨v,hv,h.symm⟩)
    obtain ⟨k,hk⟩ := triangular_solve o t col I hd (fun v hv ↦ (cols v hv).2.2.1)
    have ht : t ∈ I := interval_mem.mpr ⟨hst, le_rfl⟩
    have hf : I.filter (fun w ↦ o t < o w) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw
      exact not_lt_of_ge (interval_mem.mp hw).2
    have hkpos : 0 < k t := by
      have h := (hk t ht).2
      rw [hf] at h
      simp at h
      exact pos_of_mul_pos_left (by linarith : 0 < k t * col t t) (hd t ht).le
    let S := ∑ w ∈ I, k w
    have hS : 0 < S := Finset.sum_pos' (fun v hv ↦ (hk v hv).1) ⟨t, ht, hkpos⟩
    let δ := S⁻¹
    have hdpos : 0 < δ := inv_pos.mpr hS
    have hunit : δ * S = 1 := inv_mul_cancel₀ hS.ne'
    refine ⟨⟨m, fun w ↦ δ * k w, δ⟩, cols, Or.inr ⟨hdpos, k,
      fun v hv ↦ ⟨hd v hv, (hk v hv).1, rfl, (hk v hv).2⟩, hunit⟩,
      fun v hv ↦ mul_nonneg hdpos.le (hk v hv).1, ?_, ?_⟩
    · exact (Finset.mul_sum ..).symm.trans hunit
    · intro u
      change (∑ v ∈ I, δ * k v * col v u) = δ * direction s t u
      simp only [mul_assoc, ← Finset.mul_sum]
      exact congrArg _ (lifted_rows hst col k (fun w _ ↦ zeroSum w)
        (fun w hw ↦ (cols w hw).2.2.2) (fun w hw ↦ (hk w hw).2) u)

private theorem exists_pivot {f : ValueFunction n} {w : Mixture n} (hnt : ¬ Terminal f w) :
    ∃ s t o, Pivot f w s t o := by
  classical
  let d := distance f w
  let N := Finset.univ.filter fun v ↦ point f w v < 0 ∧ d v < n
  have hN : N.Nonempty := by
    unfold Terminal at hnt
    push Not at hnt
    obtain ⟨v, hneg, hv⟩ := hnt
    have hdn : distance f w v ≠ n := by simpa [unreachable] using hv
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg, (distance_le_n ..).lt_of_ne hdn⟩⟩
  obtain ⟨t, ht, hmax⟩ := N.exists_max_image (fun v ↦ toLex (d v,v)) hN
  obtain ⟨hnt, hdt⟩ := (Finset.mem_filter.mp ht).2
  have hp : 0 < d t := Nat.pos_of_ne_zero fun h ↦ hnt.not_gt (distance_zero_iff.mp h)
  have ⟨u, hau, hud⟩ := distance_pred (v := t) (k := d t - 1) (by change d t = _; omega) hdt
  let P := Finset.univ.filter fun s ↦ Arc w s t ∧ d s + 1 = d t
  have hP : P.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau, by dsimp [d] at *; omega⟩⟩
  let s := P.max' hP
  have hs : s ∈ P := Finset.max'_mem _ _
  obtain ⟨has, hds⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨q, hqw, hsq⟩ := has
  have hpos : 0 < (interval q s t).card := Finset.card_pos.mpr ⟨t, interval_mem.mpr ⟨hsq,le_rfl⟩⟩
  obtain ⟨o, ho, hlen⟩ := w.support.exists_max_image (fun p ↦ (interval p s t).card) ⟨q,hqw⟩
  have hpos' := Finset.card_pos.mp (hpos.trans_le (hlen q hqw))
  obtain ⟨v,hv⟩ := hpos'
  have hv' := interval_mem.mp hv
  refine ⟨s,t,o,hnt,hdt,?_, ⟨q,hqw,hsq⟩,hds,?_,ho,hv'.1.trans_le hv'.2,hlen⟩
  · intro v hn hd
    exact Prod.Lex.toLex_le_toLex.mp (hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hd⟩))
  · intro v ha hd
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hd⟩)

private theorem moved_ne {o p : Order n} {s v : Fin n} (hsv : o s < o v)
    (hm : MovedBefore o p s v) : p ≠ o := by
  rintro rfl
  have h := hm v
  simp at h
  omega

private theorem coeff_nonneg {w : Mixture n} (hw : ConvexWeights w) (p : Order n) : 0 ≤ w p := by
  by_cases hp : p ∈ w.support
  · exact (hw.1 _ hp).le
  · rw [Finsupp.notMem_support_iff.mp hp]

private theorem redistribute_apply (w : Mixture n) (o : Order n) (s t : Fin n)
    (e : Exchange n) (a : ℚ) (p : Order n) :
    redistribute w o s t e a p = w p - (if o = p then a else 0) +
      ∑ v ∈ interval o s t, if e.moved v = p then a * e.share v else 0 := by
  simp [redistribute, Finsupp.single_apply]

private theorem redistribute_eval (w : Mixture n) (o : Order n) (s t : Fin n)
    (e : Exchange n) (a : ℚ) (g : Order n → ℚ) :
    Finsupp.linearCombination ℚ g (redistribute w o s t e a) =
      Finsupp.linearCombination ℚ g w - a * g o +
      a * ∑ v ∈ interval o s t, e.share v * g (e.moved v) := by
  simp [redistribute, Finset.mul_sum, mul_assoc]

private theorem mass_eval (w : Mixture n) :
    Finsupp.linearCombination ℚ (fun _ : Order n ↦ (1 : ℚ)) w = ∑ o ∈ w.support, w o := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

private theorem point_eval (f : ValueFunction n) (w : Mixture n) (u : Fin n) :
    Finsupp.linearCombination ℚ (fun o ↦ greedy f o u) w = point f w u := rfl

private def moveMass (f : ValueFunction n) (w : Mixture n) (o : Order n) (t : Fin n) (e : Exchange n) :=
  if e.delta = 0 then w o else min (w o) (-point f w t / e.delta)

private theorem pivot_step {f : ValueFunction n} {w : Mixture n} (hw : ConvexWeights w)
    {s t : Fin n} {o : Order n} {e : Exchange n} (piv : Pivot f w s t o) (he : Triangular f o s t e) :
    let raw := redistribute w o s t e (moveMass f w o t e)
    ConvexWeights raw ∧ ∀ next, Reduces f raw next → Iteration f w next := by
  classical
  obtain ⟨hneg,_,_,_,_,_,how,hst,_⟩ := piv
  obtain ⟨hcol, hcases, hnshare, hsum, hdir⟩ := he
  have hd : 0 ≤ e.delta := hcases.elim (fun h ↦ h.1.ge) (fun h ↦ h.1.le)
  let a := if e.delta = 0 then w o else min (w o) (-point f w t / e.delta)
  have hwo := hw.1 o how
  have ha : 0 ≤ a := by
    dsimp [a]
    split
    · exact hwo.le
    · exact le_min hwo.le (div_nonneg (by linarith) hd)
  have haw : a ≤ w o := by dsimp [a]; split <;> first | exact le_rfl | exact min_le_left ..
  let raw := redistribute w o s t e a
  have hc : ConvexWeights raw := by
    constructor
    · intro p hp
      apply lt_of_le_of_ne _ (Finsupp.mem_support_iff.mp hp).symm
      rw [show raw p = _ from redistribute_apply w o s t e a p]
      apply add_nonneg _ (Finset.sum_nonneg fun v hv ↦ by split <;> first | exact mul_nonneg ha (hnshare v hv) | rfl)
      by_cases h : o = p
      · simpa [h] using (sub_nonneg.mpr haw)
      · simp [h, coeff_nonneg hw]
    · rw [← mass_eval, show raw = _ from rfl, redistribute_eval, mass_eval, hw.2]
      simp [hsum]
  refine ⟨hc,?_⟩
  intro next red
  change Reduces f raw next at red
  have hupdate (u) : point f next u = point f w u + a * e.delta * direction s t u := by
    rw [red.2.2.1, ← point_eval, show raw = _ from rfl, redistribute_eval, point_eval]
    have h := hdir u
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at h
    linear_combination a * h
  refine ⟨s,t,o,e, ?_, ?_, hc, red, hupdate, ?_⟩
  · exact ⟨hneg, by assumption, by assumption, by assumption, by assumption, by assumption,
      how, hst, by assumption⟩
  · exact ⟨hcol,hcases,hnshare,hsum,hdir⟩
  · intro hstill ho
    have hst' : t ≠ s := fun h ↦ hst.ne (congrArg o h.symm)
    have eqmass : a = w o := by
      by_cases h : e.delta = 0
      · simp [a,h]
      have hpos := hd.lt_of_ne (Ne.symm h)
      by_contra hne
      have hlt : -point f w t / e.delta < w o := lt_of_not_ge fun hge ↦
        hne (by simp [a,h,min_eq_left hge])
      have ha' : a = -point f w t / e.delta := by simp [a,h,min_eq_right hlt.le]
      rw [hupdate, ha', div_mul_cancel₀ _ h, direction] at hstill
      simp [hst'] at hstill
    have hsame (v) (hv : v ∈ interval o s t) : e.moved v ≠ o :=
      moved_ne (interval_mem.mp hv).1 (hcol v hv).1
    have hzero : raw o = 0 := by
      rw [show raw o = _ from redistribute_apply w o s t e a o, eqmass]
      simp [Finset.sum_eq_zero (fun v hv ↦ by simp [hsame v hv] : ∀ v ∈ interval o s t,
        (if e.moved v = o then w o * e.share v else 0) = 0)]
    exact (Finsupp.mem_support_iff.mp (red.2.1 ho)) hzero

theorem progress : Progress := by
  intro n f w hs _ hw hnt
  obtain ⟨s,t,o,piv⟩ := exists_pivot hnt
  obtain ⟨e,he⟩ := triangularExchange n f hs o s t piv.2.2.2.2.2.2.2.1
  obtain ⟨hc,hi⟩ := pivot_step hw piv he
  obtain ⟨next,hr⟩ := supportReduction n f _ hc
  exact ⟨next,hi next hr⟩

/-! Integral affine dependences of bounded height. -/

open Matrix

private theorem gram_minor_size {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n K : ℕ} (hk : Fintype.card ι ≤ n+1) (Z : Matrix ι ι ℤ)
    (hz : ∀ i j, (Z i j).natAbs ≤ (n+1) * (2*(K+1)*(n+1))^2) :
    Z.det.natAbs.size ≤ increment 12 K n := by
  let k := Fintype.card ι
  let H := 2*(K+1)*(n+1)
  let M := (n+1)*H^2
  have hab (i j) : |Z i j| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hz i j
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hab
  change |Z.det| ≤ k.factorial • (M : ℤ)^k at h
  rw [← Int.natCast_natAbs, nsmul_eq_mul] at h
  have hd : Z.det.natAbs ≤ k.factorial * M^k := by exact_mod_cast h
  have hd' := (Nat.size_le_size hd).trans (Nat.size_mul_le _ _)
  have hn := Nat.size_le_size (show n+1 ≤ n+2 by omega)
  have hk' := Nat.size_le_size (show k ≤ n+2 by omega)
  have hK := Nat.size_le_size (show K+1 ≤ K+2 by omega)
  have hs2 : (2 : ℕ).size = 2 := by decide
  have hN : 1 ≤ (n+2).size := Nat.size_pos.mpr (by omega)
  have hK' : 1 ≤ (K+2).size := Nat.size_pos.mpr (by omega)
  have hH : H.size ≤ 2 + (K+2).size + (n+2).size := by
    have := Nat.size_mul_le (2*(K+1)) (n+1)
    have := Nat.size_mul_le 2 (K+1)
    dsimp [H]
    omega
  have hM : M.size ≤ (n+2).size + 2 * H.size := by
    have h1 := Nat.size_mul_le (n+1) (H*H)
    have h2 := Nat.size_mul_le H H
    dsimp [M]
    rw [pow_two]
    omega
  have hf := (Nat.size_factorial_le k).trans (Nat.add_le_add_right (Nat.mul_le_mul hk hk') _)
  have hM' : M.size ≤ 5*((K+2).size+(n+2).size) := by omega
  have hpow := (Nat.size_pow_le M k).trans (Nat.add_le_add_right (Nat.mul_le_mul hk hM') _)
  unfold increment
  nlinarith [Nat.mul_le_mul_right (n+1) hN]

private def aug (F : IntegralOracle n) (o : Order n) : Fin (n+1) → ℤ :=
  Fin.cons 1 fun v ↦ F (Finset.univ.filter fun u ↦ o u ≤ o v) -
    F (Finset.univ.filter fun u ↦ o u < o v)

private def augQ (F : IntegralOracle n) (o : Order n) (i : Fin (n+1)) : ℚ := aug F o i

@[simp] private theorem augQ_zero (F : IntegralOracle n) (o : Order n) : augQ F o 0 = 1 := by
  simp [augQ, aug]

@[simp] private theorem augQ_succ (F : IntegralOracle n) (o : Order n) (u : Fin n) :
    augQ F o u.succ = greedy (values F) o u := by simp [augQ, aug, greedy, values]

private theorem aug_bound {F : IntegralOracle n} {K : ℕ} (hF : LinearlyBounded K F)
    (o : Order n) (i : Fin (n+1)) : (aug F o i).natAbs ≤ 2*(K+1)*(n+1) := by
  cases i using Fin.cases with
  | zero => change 1 ≤ 2*(K+1)*(n+1); nlinarith
  | succ u =>
    simp only [aug, Fin.cons_succ]
    apply (Int.natAbs_sub_le ..).trans
    exact (Nat.add_le_add (hF _) (hF _)).trans (by nlinarith)

private theorem dot_bound {ι : Type*} [Fintype ι] {x y : ι → ℤ} {H : ℕ}
    (hx : ∀ i, (x i).natAbs ≤ H) (hy : ∀ i, (y i).natAbs ≤ H) :
    (dotProduct x y).natAbs ≤ Fintype.card ι * H^2 := by
  apply (Int.natAbs_sum_le ..).trans
  calc
    _ ≤ ∑ _ : ι, H^2 := Finset.sum_le_sum fun i _ ↦ by
      rw [Int.natAbs_mul, pow_two]; exact Nat.mul_le_mul (hx i) (hy i)
    _ = _ := by simp

/-- Clear the coefficients in an independent representation with the determinant
of the Gram matrix. Its updated columns are integer inner products as well. -/
private theorem clear_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n K : ℕ} (A : Matrix (Fin (n+1)) ι ℤ) (b : Fin (n+1) → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2*(K+1)*(n+1))
    (hi : LinearIndependent ℚ (fun j i ↦ (A i j : ℚ)))
    (hm : (fun i ↦ (b i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun j i ↦ (A i j : ℚ)))) :
    ∃ (d : ℤ) (z : ι → ℤ), d ≠ 0 ∧ d.natAbs.size ≤ increment 12 K n ∧
      ((∀ i, (b i).natAbs ≤ 2*(K+1)*(n+1)) → ∀ j, (z j).natAbs.size ≤ increment 12 K n) ∧
      ∀ i, (∑ j, (z j : ℚ) * (A i j : ℚ)) = (d : ℚ) * (b i : ℚ) := by
  classical
  let Q := A.map (fun z ↦ (z : ℚ))
  let G := A.transpose * A
  let U := A.transpose *ᵥ b
  let W := Q.transpose * Q
  let V := Q.transpose *ᵥ (fun i ↦ (b i : ℚ))
  have hW : G.map (fun z ↦ (z : ℚ)) = W := by
    ext i j; simp [G, W, Q, Matrix.mul_apply]
  have hV (j) : (U j : ℚ) = V j := by simp [U, V, Q, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective Q.mulVec := Matrix.mulVec_injective_iff.mpr hi
  have hdet : W.det ≠ 0 := by
    intro h
    obtain ⟨x, hx, hw⟩ := W.exists_mulVec_eq_zero_iff.mpr h
    have hm : x ∈ LinearMap.ker W.mulVecLin := hw
    change x ∈ LinearMap.ker (Q.transpose * Q).mulVecLin at hm
    rw [Matrix.ker_mulVecLin_transpose_mul_self] at hm
    exact hx (hinj ((show Q *ᵥ x = 0 from hm).trans (Q.mulVec_zero).symm))
  have hcast : (G.det : ℚ) = W.det := (Int.cast_det G).trans (congrArg Matrix.det hW)
  have hk : Fintype.card ι ≤ n+1 := by simpa using hi.fintype_card_le_finrank
  have hg (i j) : (G i j).natAbs ≤ (n+1) * (2*(K+1)*(n+1))^2 := by
    simpa [G, Matrix.mul_apply, dotProduct] using dot_bound (fun u ↦ hA u i) (fun u ↦ hA u j)
  have hu (hb : ∀ i, (b i).natAbs ≤ 2*(K+1)*(n+1)) (i) : (U i).natAbs ≤ (n+1) * (2*(K+1)*(n+1))^2 := by
    simpa [U, Matrix.mulVec] using dot_bound (fun u ↦ hA u i) hb
  let z (j) := (G.updateCol j U).det
  have hz (hb : ∀ i, (b i).natAbs ≤ 2*(K+1)*(n+1)) (j) : (z j).natAbs.size ≤ increment 12 K n := by
    apply gram_minor_size hk
    intro i l
    by_cases hl : l = j <;> simp [hl,hg,hu hb]
  refine ⟨G.det,z, fun h ↦ hdet (hcast.symm.trans (by simp [h])), gram_minor_size hk G hg,hz,?_⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hm
  have hqx : Q *ᵥ x = fun i ↦ (b i : ℚ) := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Q, Finset.sum_apply, mul_comm] using congrFun hx i
  have hwx : W *ᵥ x = V := by simp [W,V, ← Matrix.mulVec_mulVec,hqx]
  have hzq (j) : (z j : ℚ) = x j * (G.det : ℚ) := by
    change ((G.updateCol j U).det : ℚ) = _
    rw [Int.cast_det, hcast]
    have hmat : (G.updateCol j U).map (fun z ↦ (z : ℚ)) = W.updateCol j V := by
      ext i l
      by_cases h : l = j <;> simp [h,hV, ← hW]
    rw [hmat, ← hwx]
    rw [show W *ᵥ x = (fun k ↦ ∑ l, x l • W k l) from by
      ext k; simp [Matrix.mulVec, dotProduct, mul_comm], W.det_updateCol_sum]
    rfl
  intro i
  calc
    _ = (G.det : ℚ) * ∑ j, Q i j * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hzq]
      change _ = _ * ((A i j : ℚ) * x j)
      ring
    _ = _ := congrArg _ (congrFun hqx i)

private theorem integral_relation {F : IntegralOracle n} {K : ℕ} (hF : LinearlyBounded K F)
    {S : Finset (Order n)} (hi : ¬ AffineIndepOn ℚ (greedy (values F)) (S : Set (Order n))) :
    ∃ a : Order n → ℤ, (∀ o ∈ S, (a o).natAbs.size ≤ increment 12 K n) ∧
      (∑ o ∈ S, a o) = 0 ∧ (∀ u, (∑ o ∈ S, a o * greedy (values F) o u) = 0) ∧
      ∃ p ∈ S, 0 < a p := by
  classical
  obtain ⟨b, hb, _, hsp, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ (augQ F)) (Set.empty_subset (S : Set (Order n)))
  let B := b.toFinite.toFinset
  have heB : (B : Set (Order n)) = b := by simp [B]
  have sub : B ⊆ S := by simpa [← Finset.coe_subset,heB] using hb
  have hind' : LinearIndependent ℚ (fun j : B ↦ augQ F j.val) :=
    (show LinearIndepOn ℚ (augQ F) (B : Set (Order n)) from heB ▸ hind)
  have houtside : ∃ p ∈ S, p ∉ B := by
    by_contra! h
    have eq := Finset.Subset.antisymm sub h
    have hl : LinearIndepOn ℚ (augQ F) (S : Set (Order n)) := eq ▸ hind'
    obtain ⟨a,h0,ha,p,hp,hpos⟩ := rational_relation hi
    have hs : (∑ o ∈ S, a o • augQ F o) = 0 := by
      funext i
      cases i using Fin.cases with
      | zero => simpa [Finset.sum_apply] using h0
      | succ u => simpa [Finset.sum_apply] using ha u
    exact hpos.ne' (linearIndepOn_finset_iff.mp hl a hs p hp)
  obtain ⟨p,hp,hpb⟩ := houtside
  have hmem := hsp (Set.mem_image_of_mem (augQ F) hp)
  rw [← heB, Set.image_eq_range] at hmem
  obtain ⟨d,z,hd,hds,hzs,hlin⟩ := clear_basis
    (fun i (j : B) ↦ aug F j.val i) (aug F p)
    (fun i j ↦ aug_bound hF j.val i) hind' hmem
  specialize hzs (aug_bound hF p)
  let g := Finsupp.indicator B fun o ho ↦ z ⟨o,ho⟩
  let a (o : Order n) := (if o = p then d else 0) - g o
  have hgp : g p = 0 := Finsupp.indicator_of_notMem hpb _
  have hap : a p = d := by simp [a,hgp]
  have hsum (i) : (∑ o ∈ S, (a o : ℚ) * augQ F o i) = 0 := by
    have hg : (∑ o ∈ B, (g o : ℚ) * augQ F o i) = ∑ o ∈ S, (g o : ℚ) * augQ F o i := by
      apply Finset.sum_subset sub
      intro o _ ho
      simp [g,ho]
    have hB : ∑ o ∈ B, (g o : ℚ) * augQ F o i = ∑ j : B, (z j : ℚ) * augQ F j.val i := by
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g]
    simp only [a, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib]
    rw [← hg, hB]
    change _ - (∑ j : B, (z j : ℚ) * (aug F j.val i : ℚ)) = 0
    rw [hlin i]
    simp [hp,augQ]
  have h0 : ∑ o ∈ S, a o = 0 := by
    have h := hsum 0
    simp only [augQ_zero, mul_one, ← Int.cast_sum, Int.cast_eq_zero] at h
    exact h
  refine ⟨a, fun o _ ↦ ?_, h0, fun u ↦ by simpa using hsum u.succ,
    Finset.exists_pos_of_sum_zero_of_exists_nonzero a h0 ⟨p,hp,hap.trans_ne hd⟩⟩
  by_cases he : o = p
  · simpa only [he,hap] using hds
  by_cases ho : o ∈ B
  · simpa [a,he,g,ho] using hzs ⟨o,ho⟩
  · simp [a,he,g,ho]

theorem integralElimination : IntegralElimination := by
  classical
  refine ⟨12, ?_⟩
  intro n K F hF
  dsimp only
  intro w D hw hD hi
  obtain ⟨a, hsize, hsum, hpt, hpos⟩ := integral_relation hF hi
  have hsumQ : (∑ o ∈ w.support, (a o : ℚ)) = 0 := by exact_mod_cast hsum
  obtain ⟨p,hp,hap,z,hmin,heq,hsub,hpz,hzw,hzpt⟩ :=
    eliminate hw (fun o ↦ (a o : ℚ)) hsumQ hpt (by exact_mod_cast hpos)
  have hpa : 0 < a p := by exact_mod_cast hap
  have hden : ((a p : ℚ)⁻¹).den = (a p).natAbs := by
    rw [Rat.den_inv_of_ne_zero (ne_of_gt hap), Rat.num_intCast]
  have hτ : (w p / (a p : ℚ)).den ∣ D * (a p).natAbs := by
    rw [div_eq_mul_inv]
    apply (Rat.mul_den_dvd ..).trans
    rw [hden]
    exact mul_dvd_mul (hD.2.1 p hp) dvd_rfl
  refine ⟨a,p,z,hp,hpa,hsize,hsum,hpt,fun o ho ha ↦ hmin o ho (by exact_mod_cast ha),
    heq,hsub,hpz,hzw,hzpt, Nat.mul_pos hD.1 (Int.natAbs_pos.mpr hpa.ne'), ?_, ?_⟩
  · intro o ho
    rw [heq o (hsub ho)]
    apply (Rat.sub_den_dvd_lcm ..).trans
    apply Nat.lcm_dvd
    · exact (hD.2.1 o (hsub ho)).trans (Nat.dvd_mul_right ..)
    · apply (Rat.mul_den_dvd ..).trans
      simpa using hτ
  · intro u
    rw [hzpt]
    exact (hD.2.2 u).trans (Nat.dvd_mul_right ..)

/-! Counting all legal execution prefixes. -/

private structure Stage (f : ValueFunction n) (w z : Mixture n) where
  s : Fin n
  t : Fin n
  o : Order n
  piv : Pivot f w s t o
  orders : ∀ p ∈ z.support, p ∈ w.support ∨
    ∃ v ∈ interval o s t, MovedBefore o p s v
  positive : ∀ v, 0 < point f z v → 0 < point f w v
  negative : ∀ v, point f z v < 0 → point f w v < 0 ∨ v = s
  drops : point f z t < 0 → o ∉ z.support
  convex : ConvexWeights z
  card : z.support.card ≤ max 1 n

private theorem stage_exists {f : ValueFunction n} {w z : Mixture n} (hw : ConvexWeights w)
    (it : Iteration f w z) : Nonempty (Stage f w z) := by
  classical
  obtain ⟨s,t,o,e,piv,he,rest⟩ := it
  let a := if e.delta = 0 then w o else min (w o) (-point f w t / e.delta)
  let raw := redistribute w o s t e a
  obtain ⟨_,red,hup,hdrop⟩ := rest
  have how := piv.2.2.2.2.2.2.1
  have hst := piv.2.2.2.2.2.2.2.1
  have ht := piv.1
  have hne : t ≠ s := fun eq ↦ hst.ne (congrArg o eq.symm)
  have hd : 0 ≤ e.delta := he.2.1.elim (fun h ↦ h.1.ge) (fun h ↦ h.1.le)
  have hwo := (hw.1 _ how).le
  have ha : 0 ≤ a := by
    dsimp [a]; split
    · exact hwo
    · exact le_min hwo (div_nonneg (by linarith) hd)
  have hmax : a * e.delta ≤ -point f w t := by
    by_cases h : e.delta = 0
    · simp [h,ht.le]
    · exact (le_div_iff₀ (hd.lt_of_ne (Ne.symm h))).mp (by simp [a,h])
  have hn := mul_nonneg ha hd
  change ∀ u, point f z u = point f w u + a * e.delta * direction s t u at hup
  refine ⟨⟨s,t,o,piv,?_,?_,?_,hdrop,red.1,red.2.2.2.2⟩⟩
  · intro p hp
    by_cases old : p ∈ w.support
    · exact .inl old
    right
    by_contra! h
    have hdiff (v) (hv : v ∈ interval o s t) : e.moved v ≠ p := by
      rintro rfl
      exact h v hv (he.1 v hv).1
    have hop : o ≠ p := fun eq ↦ old (eq ▸ how)
    have hz : raw p = 0 := by
      rw [show raw p = _ from redistribute_apply w o s t e a p, Finsupp.notMem_support_iff.mp old]
      simp [hop, Finset.sum_eq_zero (fun v hv ↦ by simp [hdiff v hv] : ∀ v ∈ interval o s t,
        (if e.moved v = p then a * e.share v else 0) = 0)]
    exact (Finsupp.mem_support_iff.mp (red.2.1 hp)) hz
  · intro v hv
    rw [hup] at hv
    by_cases h : v = t
    · subst v; simp [direction,hne] at hv; linarith
    by_cases h' : v = s
    · simp [direction,h'] at hv; subst v; simp [hne.symm] at hv; linarith
    · simpa [direction,h,h'] using hv
  · intro v hv
    by_cases h : v = s
    · exact .inr h
    left
    rw [hup] at hv
    by_cases he : v = t
    · simpa [he] using ht
    · simpa [direction,he,h] using hv

private theorem new_arc {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z) {v y : Fin n}
    (ha : Arc z v y) :
    Arc w v y ∨ M.o M.s ≤ M.o y ∧ M.o y < M.o v ∧ M.o v ≤ M.o M.t := by
  classical
  obtain ⟨p,hp,hvy⟩ := ha
  have how := M.piv.2.2.2.2.2.2.1
  rcases M.orders p hp with old | ⟨x,hx,hm⟩
  · exact .inl ⟨p,old,hvy⟩
  have hx' := interval_mem.mp hx
  obtain ⟨hmx,hmid,hout⟩ := moved_before_sets hx'.1 hm
  have hva : v ∈ before p Finset.univ y := by simpa [before] using hvy
  by_cases he : y = x
  · subst y
    rw [hmx] at hva
    have hvs : M.o v < M.o M.s := by simpa [before] using hva
    exact .inl ⟨M.o,how,hvs.trans hx'.1⟩
  by_cases H : M.o M.s ≤ M.o y ∧ M.o y < M.o x
  · rw [hmid y H.1 H.2] at hva
    rcases Finset.mem_insert.mp hva with rfl | hv
    · exact .inr ⟨H.1,H.2,hx'.2⟩
    · exact .inl ⟨M.o,how, by simpa [before] using hv⟩
  · have hne : M.o y ≠ M.o x := fun h ↦ he (M.o.injective h)
    rw [hout y (by omega)] at hva
    exact .inl ⟨M.o,how,by simpa [before] using hva⟩

private theorem order_dist {f : ValueFunction n} {w : Mixture n} {o : Order n}
    (ho : o ∈ w.support) {v y : Fin n} (h : o v ≤ o y) :
    distance f w y ≤ distance f w v + 1 := by
  rcases h.lt_or_eq with h | h
  · exact distance_le_step ⟨o,ho,h⟩
  · rw [o.injective h]; omega

private theorem new_arc_dist {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z)
    {v y : Fin n} (ha : Arc z v y) : distance f w y ≤ distance f w v + 1 := by
  rcases new_arc M ha with h | ⟨hsy,_,hvt⟩
  · exact distance_le_step h
  have ho := M.piv.2.2.2.2.2.2.1
  have ds := M.piv.2.2.2.2.1
  have hy := order_dist (f := f) ho hsy
  have ht := order_dist (f := f) ho hvt
  omega

private theorem stage_distance_mono {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z)
    (v : Fin n) : distance f w v ≤ distance f z v := by
  generalize eq : distance f z v = d
  induction d generalizing v with
  | zero => exact (distance_zero_iff.mpr (M.positive v (distance_zero_iff.mp eq))).le
  | succ d ih =>
    by_cases h : distance f z v < n
    · obtain ⟨u,ha,hu⟩ := distance_pred eq h
      exact (new_arc_dist M ha).trans (Nat.succ_le_succ (ih u hu))
    · have := distance_le_n f w v
      omega

private def preds (f : ValueFunction n) (w : Mixture n) (y : Fin n) :=
  Finset.univ.filter fun v ↦ Arc w v y ∧ distance f w v + 1 = distance f w y

/-- Code zero means there is no tight predecessor. Other codes are one plus its ID. -/
private def predCode (f : ValueFunction n) (w : Mixture n) (y : Fin n) :=
  (preds f w y).sup fun v ↦ v.val + 1

private theorem predCode_le (f : ValueFunction n) (w : Mixture n) (y : Fin n) :
    predCode f w y ≤ n := Finset.sup_le fun v _ ↦ v.isLt

private theorem pivot_predCode {f : ValueFunction n} {w : Mixture n} {s t : Fin n} {o : Order n}
    (h : Pivot f w s t o) : predCode f w t = s.val + 1 := by
  obtain ⟨_,_,_,ha,hd,hm,_⟩ := h
  apply le_antisymm
  · apply Finset.sup_le
    intro v hv
    obtain ⟨ha,hd⟩ := (Finset.mem_filter.mp hv).2
    exact Nat.succ_le_succ (hm v ha hd)
  · exact Finset.le_sup (f := fun v : Fin n ↦ v.val+1)
      (show s ∈ preds f w t from Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hd⟩)

private theorem predCode_antitone {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z)
    {y : Fin n} (hy : distance f w y = distance f z y) : predCode f z y ≤ predCode f w y := by
  apply Finset.sup_le
  intro v hv
  obtain ⟨ha,hd⟩ := (Finset.mem_filter.mp hv).2
  have mono := stage_distance_mono M v
  have hedge := new_arc_dist M ha
  have htight : distance f w v + 1 = distance f w y := by omega
  rcases new_arc M ha with old | ⟨hsy,hyv,hvt⟩
  · exact Finset.le_sup (f := fun v : Fin n ↦ v.val+1)
      (show v ∈ preds f w y from Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,htight⟩)
  have ho := M.piv.2.2.2.2.2.2.1
  have hds := M.piv.2.2.2.2.1
  have hsy' := order_dist (f := f) ho hsy
  have hvt' := order_dist (f := f) ho hvt
  have hvd : distance f w v = distance f w M.s := by omega
  have hya : M.o M.s < M.o y := hsy.lt_of_ne fun e ↦ by
    have he := M.o.injective e
    rw [← he] at htight
    omega
  have hva : M.o v < M.o M.t := hvt.lt_of_ne fun e ↦ by
    have he := M.o.injective e
    rw [he] at hvd
    omega
  have hvs := M.piv.2.2.2.2.2.1 v ⟨M.o,ho,hva⟩ (by omega)
  apply (Nat.succ_le_succ hvs).trans
  exact Finset.le_sup (f := fun v : Fin n ↦ v.val+1)
    (show M.s ∈ preds f w y from Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨M.o,ho,hya⟩,by omega⟩)

private def predBudget (f : ValueFunction n) (w : Mixture n) (y : Fin n) :=
  (n - distance f w y) * (n+1) + predCode f w y

private theorem lex_nat_lt {a b x y m : ℕ} (h : a < b) (hx : x < m) :
    a*m+x < b*m+y := by
  have h1 := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at h1
  omega

private theorem predBudget_le {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z)
    (y : Fin n) : predBudget f z y ≤ predBudget f w y := by
  have h := stage_distance_mono M y
  by_cases he : distance f w y = distance f z y
  · simpa [predBudget,he] using predCode_antitone M he
  · have hn := distance_le_n f z y
    exact (lex_nat_lt (show n-distance f z y < n-distance f w y by omega)
      (Nat.lt_succ_of_le (predCode_le f z y))).le

private def priority (d : Fin n → ℕ) (v : Fin n) := toLex (d v,v)

private def targetRank (d : Fin n → ℕ) (t : Fin n) :=
  (Finset.univ.filter fun v ↦ priority d v ≤ priority d t).card

private theorem targetRank_le (d : Fin n → ℕ) (v : Fin n) : targetRank d v ≤ n := by
  simpa [targetRank] using (Finset.card_le_univ (Finset.univ.filter fun u ↦ priority d u ≤ priority d v))

private theorem targetRank_strict (d : Fin n → ℕ) {v t : Fin n} (h : priority d v < priority d t) :
    targetRank d v < targetRank d t := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans h.le⟩, ?_⟩
  intro he
  have ht : t ∈ Finset.univ.filter (fun u ↦ priority d u ≤ priority d t) := by simp
  rw [← he] at ht
  exact h.not_ge (Finset.mem_filter.mp ht).2

private theorem targetPriority_le {f : ValueFunction n} {w z r : Mixture n}
    (M : Stage f w z) (N : Stage f z r) (hd : distance f w = distance f z) :
    priority (distance f w) N.t ≤ priority (distance f w) M.t := by
  apply Prod.Lex.toLex_le_toLex.mpr
  have hnew := N.piv.1
  have hdz := N.piv.2.1
  rw [← hd] at hdz
  rcases M.negative _ hnew with h | h
  · exact M.piv.2.2.1 _ h hdz
  · left
    have hds := M.piv.2.2.2.2.1
    rw [h]
    omega

private def targetBudget (f : ValueFunction n) (w : Mixture n) (t : Fin n) :=
  (∑ v, (n - distance f w v)) * (n+1) + targetRank (distance f w) t

private theorem targetBudget_strict_distance {f : ValueFunction n} {w z : Mixture n}
    (M : Stage f w z) (t' : Fin n) (h : distance f w ≠ distance f z) :
    targetBudget f z t' < targetBudget f w M.t := by
  have ⟨v,hv⟩ : ∃ v, distance f w v ≠ distance f z v := by
    by_contra! h'; exact h (funext h')
  apply lex_nat_lt _ (Nat.lt_succ_of_le (targetRank_le ..))
  apply Finset.sum_lt_sum (fun u _ ↦ Nat.sub_le_sub_left (stage_distance_mono M u) n)
  have := distance_le_n f z v
  have := stage_distance_mono M v
  exact ⟨v, Finset.mem_univ _, by omega⟩

private def blockBudget (f : ValueFunction n) (w : Mixture n) (t : Fin n) :=
  targetBudget f w t + ∑ v, predBudget f w v

private theorem blocks_descend {f : ValueFunction n} {w z r : Mixture n} (M : Stage f w z)
    (N : Stage f z r) : blockBudget f z N.t < blockBudget f w M.t ∨
      (blockBudget f z N.t = blockBudget f w M.t ∧ N.t = M.t ∧ N.s = M.s) := by
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ predBudget_le M u)
  by_cases hd : distance f w = distance f z
  · have hprio := targetPriority_le M N hd
    by_cases ht : N.t = M.t
    · have htar : targetBudget f z N.t = targetBudget f w M.t := by simp [targetBudget,hd,ht]
      by_cases he : N.s = M.s
      · exact ((Nat.add_le_add (le_of_eq htar) hp).lt_or_eq).imp_right (fun h ↦ ⟨h,ht,he⟩)
      · have hpred := predCode_antitone M (congrFun hd M.t)
        have hp1 := pivot_predCode M.piv
        have hp2 := pivot_predCode N.piv
        rw [ht] at hp2
        have hne : N.s.val ≠ M.s.val := fun h ↦ he (Fin.ext h)
        have hlt : predBudget f z M.t < predBudget f w M.t := by
          simp only [predBudget, hd, Nat.add_lt_add_iff_left]
          omega
        exact .inl (Nat.add_lt_add_of_le_of_lt htar.le (Finset.sum_lt_sum
          (fun u _ ↦ predBudget_le M u) ⟨M.t, Finset.mem_univ _, hlt⟩))
    · have hlt : priority (distance f w) N.t < priority (distance f w) M.t :=
        hprio.lt_of_ne (fun he ↦ ht (congrArg (fun x ↦ (ofLex x).2) he))
      have htar : targetBudget f z N.t < targetBudget f w M.t := by
        simpa [targetBudget,← hd] using targetRank_strict _ hlt
      exact .inl (Nat.add_lt_add_of_lt_of_le htar hp)
  · exact .inl (Nat.add_lt_add_of_lt_of_le (targetBudget_strict_distance M _ hd) hp)

private theorem size_interval (o : Order n) (s t : Fin n) :
    (interval o s t).card = (o t).val - (o s).val := by
  have he : (interval o s t).map o.toEmbedding = Finset.Ioc (o s) (o t) := by
    ext v
    simp [Finset.mem_map_equiv, interval_mem]
  rw [← Finset.card_map (f := o.toEmbedding),he,Fin.card_Ioc]

private theorem moved_shrinks {o p : Order n} {s t v : Fin n} (hv : v ∈ interval o s t)
    (hm : MovedBefore o p s v) :
    (interval p s t).card < (interval o s t).card := by
  obtain ⟨hsv,hvt⟩ := interval_mem.mp hv
  have hne : s ≠ v := fun h ↦ hsv.ne (congrArg o h)
  have hs := hm s
  simp [hne,hsv] at hs
  have ht := hm t
  simp only [size_interval]
  by_cases h : t = v
  · subst t; simp at ht; omega
  · have hx : ¬ o t < o v := not_lt.mpr hvt
    simp [h,hx] at ht
    omega

private def maximizers (w : Mixture n) (s t : Fin n) (a : ℕ) :=
  w.support.filter fun p ↦ (interval p s t).card = a

private def fineBudget (w : Mixture n) (s t : Fin n) (o : Order n) :=
  let a := (interval o s t).card
  a*(n+2) + (maximizers w s t a).card

private theorem fine_lt {w : Mixture n} (hw : w.support.card ≤ max 1 n) (s t : Fin n)
    (o : Order n) : fineBudget w s t o < (n+2)^2 := by
  have ha : (interval o s t).card ≤ n := by simpa using (interval o s t).card_le_univ
  have hb := (Finset.card_le_card (Finset.filter_subset (fun p ↦
    (interval p s t).card = (interval o s t).card) w.support)).trans hw
  change _*(n+2) + (maximizers ..).card < _
  rw [pow_two]
  simpa only [Nat.add_zero] using
    (lex_nat_lt (b := n+2) (by omega : (interval o s t).card < n+2)
      (by dsimp [maximizers]; omega : (maximizers w s t (interval o s t).card).card < n+2)
      (y := 0))

private theorem fine_descends {f : ValueFunction n} {w z r : Mixture n} (M : Stage f w z)
    (N : Stage f z r) (ht : N.t = M.t) (hs : N.s = M.s) :
    fineBudget z N.s N.t N.o < fineBudget w M.s M.t M.o := by
  classical
  let a := (interval M.o M.s M.t).card
  let a' := (interval N.o M.s M.t).card
  have hm := M.piv.2.2.2.2.2.2.2.2
  have him (p) (hp : p ∈ z.support) : (interval p M.s M.t).card ≤ a := by
    rcases M.orders p hp with h | ⟨v,hv,hmove⟩
    · exact hm p h
    · exact (moved_shrinks hv hmove).le
  have h' : a' ≤ a := him _ N.piv.2.2.2.2.2.2.1
  rw [hs,ht]
  by_cases he : a' = a
  · have hsub : maximizers z M.s M.t a ⊆ maximizers w M.s M.t a := by
      intro p hp
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
      rcases M.orders p hp with h | ⟨v,hv,hmove⟩
      · exact Finset.mem_filter.mpr ⟨h,he⟩
      · exact ((moved_shrinks hv hmove).ne he).elim
    have hp : M.o ∈ maximizers w M.s M.t a := Finset.mem_filter.mpr ⟨M.piv.2.2.2.2.2.2.1,rfl⟩
    have hz := M.drops (ht ▸ N.piv.1)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun h ↦ hz (Finset.mem_filter.mp (h ▸ hp)).1⟩)
    change a'*(n+2) + (maximizers z M.s M.t a').card < a*(n+2) + (maximizers w M.s M.t a).card
    rw [he]
    exact Nat.add_lt_add_left hlt _
  · have hb : (maximizers z M.s M.t a').card ≤ z.support.card :=
      Finset.card_le_card (Finset.filter_subset ..)
    exact lex_nat_lt (h'.lt_of_ne he) (show (maximizers z M.s M.t a').card < n+2 by have := M.card; omega)

private def stageBudget {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z) :=
  blockBudget f w M.t * (n+2)^2 + fineBudget w M.s M.t M.o

private theorem budget_descends {f : ValueFunction n} {w z r : Mixture n} (M : Stage f w z)
    (N : Stage f z r) : stageBudget N < stageBudget M := by
  rcases blocks_descend M N with h | ⟨he,ht,hs⟩
  · exact lex_nat_lt h (fine_lt M.card ..)
  · unfold stageBudget
    rw [he]
    exact Nat.add_lt_add_left (fine_descends M N ht hs) _

private theorem init_convex (o : Order n) : ConvexWeights (Finsupp.single o 1) := by
  classical
  simp [ConvexWeights]

private theorem iteration_end {f : ValueFunction n} {w z : Mixture n} (it : Iteration f w z) :
    ConvexWeights z ∧ z.support.card ≤ max 1 n := by
  obtain ⟨_,_,_,_,_,_,_,red,_⟩ := it
  exact ⟨red.1,red.2.2.2.2⟩

private theorem budget_bound {f : ValueFunction n} {w z : Mixture n} (M : Stage f w z)
    (hw : w.support.card ≤ max 1 n) : stageBudget M < 20*(n+1)^5 := by
  have hd : (∑ v, (n-distance f w v)) ≤ n*n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ Nat.sub_le n (distance f w v))
  have hp (v) : predBudget f w v ≤ n*(n+1) + n :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (predCode_le ..)
  have hsum : ∑ v, predBudget f w v ≤ n*(n*(n+1)+n) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hp v)
  have ht := Nat.add_le_add (Nat.mul_le_mul_right (n+1) hd) (targetRank_le (distance f w) M.t)
  have hblock : blockBudget f w M.t ≤ (n*n*(n+1)+n) + n*(n*(n+1)+n) := Nat.add_le_add ht hsum
  have h := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right ((n+2)^2) hblock)
    (fine_lt hw M.s M.t M.o)
  apply h.trans_le
  nlinarith only [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3), Nat.zero_le (n^4),
    Nat.zero_le (n^5)]

theorem iterationBound20 {f : ValueFunction n} (k : ℕ) (w : Fin (k+1) → Mixture n)
    (o : Order n) (h0 : w 0 = Finsupp.single o 1)
    (hi : ∀ i : Fin k, Iteration f (w i.castSucc) (w i.succ)) : k ≤ 20*(n+1)^5 := by
  classical
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hc (i : Fin (k+2)) : ConvexWeights (w i) ∧ (w i).support.card ≤ max 1 n := by
      cases i using Fin.cases with
      | zero => rw [h0]; exact ⟨init_convex o, by simp⟩
      | succ i => exact iteration_end (hi i)
    let M (i : Fin (k+1)) := (stage_exists (hc i.castSucc).1 (hi i)).some
    have dec (j : Fin k) : stageBudget (M j.succ) < stageBudget (M j.castSucc) :=
      budget_descends (M j.castSucc) (M j.succ)
    have dist (i : Fin (k+1)) : i.val + stageBudget (M i) ≤ stageBudget (M 0) := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have h := dec i
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega
    have h := dist (Fin.last k)
    have bound := budget_bound (M 0) (hc _).2
    simp only [Fin.val_last] at h
    omega

theorem iterationBound : IterationBound := ⟨20,fun _ _ _ _ ↦ iterationBound20⟩

/-! Linking a value evaluator on precisely the reached stores. -/

private theorem replace_value_calls {n : ℕ} {p : IntegerTape.Code ℕ} {f : ValueFunction n}
    {input : IntegerTape.Store} {eval : IntegerTape.Program} {γ b bits : ℕ}
    (he : ∀ s, ValueSite p f input s → ∃ t, IntegerTape.Executes eval s t (reply f s) ∧
      t.length ≤ γ ∧ IntegerTape.WritesFit t b)
    {k s t l z} (h : IntegerTape.Reach none (valueCall f) k s t l z) (fit : IntegerTape.WritesFit t bits)
    (site : ∃ pre, IntegerTape.Reach none (valueCall f) [some p] input pre k s) :
    ∃ u, IntegerTape.Reach none (fun _ : ℕ ↦ IntegerTape.Executes eval) k s u l z ∧
      u.length ≤ t.length + entries t * γ ∧ IntegerTape.WritesFit u (max bits b) := by
  induction h with
  | refl => exact ⟨[], .refl .., by simp, by simp [IntegerTape.WritesFit]⟩
  | @next k s e q rest t l z hs _ ih =>
    obtain ⟨pre,hpre⟩ := site
    have hrel : IntegerTape.Reach none (valueCall f) k s [e] rest q := .next hs (.refl ..)
    obtain ⟨u,hu,hlen,hfit⟩ := ih (fun a ha ↦ fit a (by simp [ha])) ⟨_,IntegerTape.reach_trans hpre hrel⟩
    refine ⟨e::u,.next hs hu,?_,?_⟩
    · simp only [entries,List.countP_cons,List.length_cons] at *
      split <;> simp_all [Nat.add_mul] <;> omega
    · intro a ha x hx
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (fit a (by simp) x hx).trans (le_max_left ..)
      · exact hfit a ha x hx
  | @call k s i rest inner q t l z hs hc _ ih =>
    obtain ⟨rfl,rfl,hinner⟩ := hc
    obtain ⟨pre,hpre⟩ := site
    obtain ⟨body,hrun,hbody,hbits⟩ := he s ⟨k,pre,rest,hpre,hs⟩
    have hrel := IntegerTape.Reach.call (oracle := none) (calls := valueCall f) hs
      (show valueCall f 0 s inner (reply f s) from ⟨rfl,rfl,hinner⟩) (.refl rest (reply f s))
    obtain ⟨u,hu,hlen,hfit⟩ := ih (fun a ha ↦ fit a (by simp [ha])) ⟨_,IntegerTape.reach_trans hpre hrel⟩
    refine ⟨.base .enter :: (body ++ .base .leave :: u),.call hs hrun hu,?_,?_⟩
    · simp [entries,Nat.add_mul] at *
      omega
    · intro a ha x hx
      simp only [List.mem_cons,List.mem_append] at ha
      rcases ha with rfl | hb | rfl | hu
      · simp [IntegerTape.Event.rationals,RationalTape.Event.rational] at hx
      · exact (hbits a hb x hx).trans (le_max_right ..)
      · simp [IntegerTape.Event.rationals,RationalTape.Event.rational] at hx
      · exact hfit a hu x hx

theorem linked_of_run {n : ℕ} {p : IntegerTape.Code ℕ} {f : ValueFunction n}
    {s z : IntegerTape.Store} {t : IntegerTape.Trace} {bits : ℕ} (run : IntegerTape.Runs none (valueCall f) p s t z)
    (hinit : IntegerTape.Fits s bits) (hw : IntegerTape.WritesFit t bits) :
    Linked p f s z.result t.length (entries t) bits := by
  intro eval γ b he
  obtain ⟨u,hu,hlen,hfit⟩ := replace_value_calls he run hw ⟨[],.refl ..⟩
  refine ⟨u,z,(IntegerTape.callComposition (fun _ ↦ eval) p none s u z).mp hu,⟨hlen,?_,hfit⟩,rfl⟩
  exact ⟨fun i j ↦ (hinit.1 i j).trans (le_max_left ..),
    fun q hq ↦ (hinit.2 q hq).trans (le_max_left ..)⟩

/-! Bit growth from the point at a reduced checkpoint. -/

private theorem den_div_int (a b : ℤ) : ((a : ℚ) / b).den ∣ b.natAbs := by
  rw [Rat.intCast_div_eq_divInt, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact Rat.den_dvd a b

private theorem den_clears {q : ℚ} {D : ℕ} (h : q.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = D * q := by
  obtain ⟨d,rfl⟩ := h
  refine ⟨q.num * d, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem augmented_independent {F : IntegralOracle n} {S : Finset (Order n)}
    (hi : AffineIndepOn ℚ (greedy (values F)) (S : Set (Order n))) :
    LinearIndependent ℚ (fun o : S ↦ augQ F o.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have H (i) := congrFun hc i
  have h0 : ∑ o, c o = 0 := by simpa [Finset.sum_apply] using H 0
  apply (affineIndependent_iff_of_fintype ..).mp hi c h0
  rw [Finset.weightedVSub_eq_linear_combination _ h0]
  funext u
  simpa [Finset.sum_apply] using H u.succ

private theorem weights_den {F : IntegralOracle n} {K : ℕ} (hF : LinearlyBounded K F)
    {w : Mixture n} (hw : ConvexWeights w)
    (hi : AffineIndepOn ℚ (greedy (values F)) (w.support : Set (Order n)))
    {D : ℕ} (hd : 0 < D) (hpoint : ∀ u, (point (values F) w u).den ∣ D) :
    ∃ q, 0 < q ∧ q.size ≤ increment 12 K n ∧ CommonDenominator (values F) w (D*q) := by
  classical
  let S := w.support
  let u : Fin (n+1) → ℚ := Fin.cons 1 (point (values F) w)
  have hu (i) : (u i).den ∣ D := by
    cases i using Fin.cases with
    | zero => simp [u]
    | succ v => simpa [u] using hpoint v
  choose b hb using fun i ↦ den_clears (hu i)
  let x (o : S) : ℚ := (D : ℚ) * w o.val
  have hsum (i : Fin (n+1)) : ∑ j : S, x j * augQ F j.val i = (b i : ℚ) := by
    rw [hb]
    simp only [x,mul_assoc, ← Finset.mul_sum]
    congr 1
    cases i using Fin.cases with
    | zero =>
      simp only [augQ_zero,mul_one,u,Fin.cons_zero]
      exact (Finset.sum_coe_sort S w).trans hw.2
    | succ v =>
      simp only [augQ_succ,u,Fin.cons_succ]
      exact Finset.sum_coe_sort S (fun j ↦ w j * greedy (values F) j v)
  have hm : (fun i ↦ (b i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun j : S ↦ augQ F j.val)) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    exact ⟨x, funext fun i ↦ by simpa [Finset.sum_apply] using hsum i⟩
  obtain ⟨d,z,hd0,hds,_,hz⟩ := clear_basis (fun i (j : S) ↦ aug F j.val i) b
    (fun _ j ↦ aug_bound hF j.val _) (augmented_independent hi) hm
  have eqcoef (j : S) : (z j : ℚ) = d * x j := by
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp (augmented_independent hi) (fun j ↦ z j - d*x j) _ j
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
      ← Finset.mul_sum,Pi.zero_apply]
    apply sub_eq_zero.mpr
    exact (hz i).trans (congrArg _ (hsum i).symm)
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd0,hds,Nat.mul_pos hd (Int.natAbs_pos.mpr hd0),?_,
    fun v ↦ (hpoint v).trans (Nat.dvd_mul_right ..)⟩
  intro o ho
  have eq : w o = (z ⟨o,ho⟩ : ℚ) / ((D : ℤ) * d : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.mpr hd.ne') hd0)).mpr
    rw [eqcoef]
    push_cast
    dsimp [x]
    ring
  rw [eq]
  simpa [Int.natAbs_mul] using den_div_int (z ⟨o,ho⟩) ((D : ℤ)*d)

private theorem triangular_det_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℕ) (hr : Function.Injective r) (Z : Matrix ι ι ℤ)
    (ht : ∀ i j, r j < r i → Z i j = 0) (hd : ∀ i, Z i i ≠ 0) : Z.det ≠ 0 := by
  let _ := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular (M := Z) (fun {i j} h ↦ ht i j h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

private theorem exchange_minors {F : IntegralOracle n} {K : ℕ} (hF : LinearlyBounded K F)
    {o : Order n} {s t : Fin n} (hst : o s < o t) (moved : Fin n → Order n) (k : Fin n → ℚ)
    (vanish : ∀ v ∈ interval o s t, ∀ u, o u < o s ∨ o v < o u →
      greedy (values F) (moved v) u - greedy (values F) o u = 0)
    (diag : ∀ v ∈ interval o s t, 0 < greedy (values F) (moved v) v - greedy (values F) o v)
    (rows : ∀ v ∈ interval o s t,
      k v * (greedy (values F) (moved v) v - greedy (values F) o v) +
        ∑ u ∈ (interval o s t).filter (fun u ↦ o v < o u), k u * (greedy (values F) (moved u) v - greedy (values F) o v)
        = if v=t then 1 else 0) :
    ∃ (d : ℤ) (z : ↥(interval o s t) → ℤ), d ≠ 0 ∧ d.natAbs.size ≤ increment 12 K n ∧
      (∀ j, (z j).natAbs.size ≤ increment 12 K n) ∧ ∀ j,(z j : ℚ) = k j.val*(d:ℚ) := by
  classical
  let I := interval o s t
  let col (v u) := greedy (values F) (moved v) u - greedy (values F) o u
  let Z : Matrix I I ℤ := fun u v ↦ aug F (moved v.val) u.val.succ - aug F o u.val.succ
  let b (u : I) : ℤ := if u.val = t then 1 else 0
  let Q := Z.map (fun x ↦ (x : ℚ))
  have hQ (u v : I) : Q u v = col v.val u.val := by
    change ((_ - _ : ℤ) : ℚ) = _
    rw [Int.cast_sub]
    exact congrArg₂ (· - ·) (augQ_succ F _ _) (augQ_succ F _ _)
  have hc0 : ∀ w ∈ I, ∑ u, col w u = 0 := fun w _ ↦ by
    simp [col,Finset.sum_sub_distrib,sum_greedy]
  have hrow := lifted_rows hst col k hc0 vanish
    rows
  have hmul (i : I) : (b i : ℚ) = ∑ j : I, k j.val • Q i j := by
    simp only [smul_eq_mul,hQ]
    rw [Finset.sum_coe_sort I (fun j ↦ k j * col j i.val)]
    have hne : i.val ≠ s := fun h ↦ (interval_mem.mp i.property).1.ne (congrArg o h.symm)
    simpa [direction,hne,b,apply_ite Int.cast] using (hrow i.val).symm
  have hdZ : Z.det ≠ 0 := by
    apply triangular_det_ne (fun j : I ↦ (o j.val).val)
      (Fin.val_injective.comp (o.injective.comp Subtype.val_injective)) Z
    · intro i j hij
      have h := vanish j.val j.property i.val (Or.inr (show o j.val < o i.val from hij))
      have he : (Z i j : ℚ) = 0 := (hQ i j).trans h
      exact_mod_cast he
    · intro i
      have h : 0 < (Z i i : ℚ) := by change 0 < Q i i; rw [hQ]; exact diag i.val i.property
      exact fun hh ↦ h.ne' (by simp [hh])
  have hcI : Fintype.card I ≤ n+1 := by
    rw [Fintype.card_coe]
    exact (show I.card ≤ n by simpa using I.card_le_univ).trans (Nat.le_succ _)
  let B := (n+1)*(2*(K+1)*(n+1))^2
  have hb1 : 1 ≤ B := Nat.succ_le_of_lt (by dsimp [B]; positivity)
  have hZ (i j : I) : (Z i j).natAbs ≤ B := by
    apply (Int.natAbs_sub_le ..).trans
    apply (Nat.add_le_add (aug_bound hF _ _) (aug_bound hF _ _)).trans
    dsimp [B]
    nlinarith only [Nat.zero_le K, Nat.zero_le n, Nat.zero_le (K*n), Nat.zero_le (K^2),
      Nat.zero_le (n^2), Nat.zero_le (K^2*n), Nat.zero_le (K*n^2),
      Nat.zero_le (K^2*n^2), Nat.zero_le (n^3), Nat.zero_le (K*n^3), Nat.zero_le (K^2*n^3)]
  let z (j : I) := (Z.updateCol j b).det
  have hz (j : I) : (z j).natAbs.size ≤ increment 12 K n := by
    apply gram_minor_size hcI
    intro i v
    by_cases h : v = j
    · subst v
      rw [Matrix.updateCol_self]
      change (if _ then (1 : ℤ) else 0).natAbs ≤ B
      split <;> simp [hb1]
    · simpa [h] using hZ i v
  have hcoeff (j : I) : (z j : ℚ) = k j.val * (Z.det : ℚ) := by
    change ((Z.updateCol j b).det : ℚ) = _
    rw [Int.cast_det,Int.cast_det,Matrix.map_updateCol]
    change (Q.updateCol j (fun i ↦ (b i : ℚ))).det = k j.val * Q.det
    rw [funext hmul]
    exact Q.det_updateCol_sum j (fun i ↦ k i.val)
  exact ⟨Z.det,z,hdZ,gram_minor_size hcI Z hZ,hz,hcoeff⟩

private theorem delta_den_size {F : IntegralOracle n} {K : ℕ} (hF : LinearlyBounded K F)
    {o : Order n} {s t : Fin n} {e : Exchange n} (hst : o s < o t)
    (he : Triangular (values F) o s t e) : e.delta.den.size ≤ increment 15 K n := by
  classical
  obtain ⟨hc, he,_,_,_⟩ := he
  rcases he with he | ⟨hd,k,hk,hdnorm⟩
  · rw [he.1]
    have h := Nat.size_pos.mpr (show 0 < n+2 by omega)
    simp only [Rat.den_zero, Nat.size_one, increment]
    nlinarith
  let I := interval o s t
  obtain ⟨d,z,hdZ,_,hz,hcoeff⟩ := exchange_minors hF hst e.moved k
    (fun v hv ↦ (hc v hv).2.2.2) (fun v hv ↦ (hk v hv).1) (fun v hv ↦ (hk v hv).2.2.2)
  have hcI : Fintype.card I ≤ n+1 := by
    rw [Fintype.card_coe]
    exact (show I.card ≤ n by simpa using I.card_le_univ).trans (Nat.le_succ _)
  let S : ℤ := ∑ j, z j
  have hS : (S : ℚ) = (∑ j ∈ I, k j) * (d : ℚ) := by
    simp only [S, Int.cast_sum,hcoeff, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort I k]
  have hdelta : e.delta * (S : ℚ) = d := by rw [hS, ← mul_assoc,hdnorm,one_mul]
  have hSn : (S : ℚ) ≠ 0 := by intro h; rw [h,mul_zero] at hdelta; exact hdZ (by exact_mod_cast hdelta.symm)
  have hquot := (eq_div_iff hSn).mpr hdelta
  have hdvd : e.delta.den ∣ S.natAbs := hquot ▸ den_div_int d S
  have hAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (fun h ↦ hSn (by simp [h]))) hdvd
  have hSabs : S.natAbs ≤ (n+1)*2^(increment 12 K n) := by
    apply (Int.natAbs_sum_le ..).trans
    calc
      _ ≤ ∑ _ : I, 2^(increment 12 K n) :=
        Finset.sum_le_sum fun j _ ↦ (Nat.size_le.mp (hz j)).le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^(increment 12 K n)) hcI
  apply (Nat.size_le_size (hAbs.trans hSabs)).trans
  have h := Nat.size_mul_le (n+1) (2^(increment 12 K n))
  rw [Nat.size_pow] at h
  have hn := Nat.size_le_size (show n+1 ≤ n+2 by omega)
  have hn' := Nat.size_pos.mpr (show 0 < n+2 by omega)
  unfold increment at *
  nlinarith only [h,hn,hn',Nat.zero_le (n*(n+2).size),Nat.zero_le ((n+1)*(K+2).size)]

theorem iteration_denominator {F : IntegralOracle n} {K D : ℕ} (hF : LinearlyBounded K F)
    {w z : Mixture n} (hd : CommonDenominator (values F) w D) (it : Iteration (values F) w z) :
    ∃ q : ℕ, 0 < q ∧ q.size ≤ increment 27 K n ∧
      CommonDenominator (values F) z (D*q) ∧ (D*q).size ≤ D.size + increment 27 K n := by
  obtain ⟨s,t,o,e,piv,he,_,red,hu,_⟩ := it
  have hst := piv.2.2.2.2.2.2.2.1
  have how := piv.2.2.2.2.2.2.1
  let a := if e.delta = 0 then w o else min (w o) (-point (values F) w t / e.delta)
  let d := e.delta.den
  have hD : D ∣ D*d := Nat.dvd_mul_right ..
  have hmove : (a*e.delta).den ∣ D*d := by
    by_cases heq : e.delta = 0
    · simp [heq]
    by_cases h : w o ≤ -point (values F) w t / e.delta
    · rw [show a = w o by simp [a,heq,min_eq_left h]]
      exact (Rat.mul_den_dvd ..).trans (mul_dvd_mul (hd.2.1 o how) dvd_rfl)
    · rw [show a = -point (values F) w t / e.delta by simp [a,heq,min_eq_right (le_of_not_ge h)],
        div_mul_cancel₀ _ heq, Rat.neg_den]
      exact (hd.2.2 t).trans hD
  have hzden (u) : (point (values F) z u).den ∣ D*d := by
    rw [hu u]
    apply (Rat.add_den_dvd_lcm ..).trans
    apply Nat.lcm_dvd ((hd.2.2 u).trans hD)
    have hdir : (direction s t u).den = 1 := by unfold direction; split <;> split <;> norm_num
    apply (Rat.mul_den_dvd ..).trans
    simpa only [hdir,mul_one] using hmove
  obtain ⟨q,hq,hs,hcommon⟩ := weights_den hF red.1 red.2.2.2.1 (Nat.mul_pos hd.1 e.delta.pos) hzden
  have hsize := delta_den_size hF hst he
  have hqsize : (d*q).size ≤ increment 27 K n := by
    apply (Nat.size_mul_le ..).trans
    change e.delta.den.size + q.size ≤ _
    exact (Nat.add_le_add hsize hs).trans (by unfold increment; nlinarith)
  exact ⟨d*q,Nat.mul_pos e.delta.pos hq,hqsize, Nat.mul_assoc D d q ▸ hcommon,
    (Nat.size_mul_le ..).trans (Nat.add_le_add_left hqsize _)⟩

/-! Tape programs for the value caller. Time, arithmetic, and entries are
counted separately. Primitive executions carry their continuation, so compound
instructions preserve the exact prefix at which a mixture is displayed. -/

namespace Tape

open IntegerTape
abbrev Cmd := IntegerTape.Code ℕ

private structure Cost where
  steps : ℕ
  arith : ℕ := 0
  calls : ℕ := 0

private def Cost.join (x y : Cost) : Cost :=
  ⟨1 + x.steps + y.steps, x.arith + y.arith, x.calls + y.calls⟩

private def Cost.tick (x : Cost) : Cost := { x with steps := x.steps + 1 }

private structure Paid (B : ℕ) (c : Cost) (t : Trace) : Prop where
  steps : t.length ≤ c.steps
  arith : arithmetic t ≤ c.arith
  calls : entries t ≤ c.calls
  writes : WritesFit t B

private def Run (f : ValueFunction n) (B : ℕ) (c : Cost) (p : Cmd) (s z : Store) : Prop :=
  ∃ t, (∀ k, Reach none (valueCall f) (some p :: k) s t k z) ∧ Paid B c t

private theorem Paid.join {B c d t u} (h : Paid B c t) (g : Paid B d u) :
    Paid B (c.join d) (.base .tick :: (t ++ u)) := by
  constructor
  · have := h.steps; have := g.steps; simp [Cost.join]; omega
  · simpa [arithmetic,Cost.join] using Nat.add_le_add h.arith g.arith
  · simpa [entries,Cost.join] using Nat.add_le_add h.calls g.calls
  · intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · exact nomatch hx
    · exact (List.mem_append.mp he).elim (fun q ↦ h.writes _ q _ hx) (fun q ↦ g.writes _ q _ hx)

private theorem Paid.tick {B c t} (h : Paid B c t) : Paid B c.tick (.base .tick :: t) := by
  constructor
  · exact Nat.succ_le_succ h.steps
  · simpa [arithmetic,Cost.tick] using h.arith
  · simpa [entries,Cost.tick] using h.calls
  · intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · exact nomatch hx
    · exact h.writes _ he _ hx

private theorem Run.mono {f : ValueFunction n} {B c d p s z}
    (h : Run f B c p s z) (ht : c.steps ≤ d.steps) (ha : c.arith ≤ d.arith)
    (he : c.calls ≤ d.calls) : Run f B d p s z := by
  obtain ⟨t,r,h⟩ := h
  exact ⟨t,r,h.steps.trans ht,h.arith.trans ha,h.calls.trans he,h.writes⟩

private theorem Run.seq {f : ValueFunction n} {B c d p q s u z}
    (h : Run f B c p s u) (g : Run f B d q u z) : Run f B (c.join d) (.seq p q) s z := by
  obtain ⟨t,r,h⟩ := h
  obtain ⟨v,rr,g⟩ := g
  exact ⟨_,fun k ↦ .next rfl (reach_trans (r (some q :: k)) (rr k)),h.join g⟩

private theorem Run.branch {f : ValueFunction n} {B c p q s z}
    (h : Run f B c (if s.flag then p else q) s z) :
    Run f B c.tick (.branch p q) s z := by
  obtain ⟨t,r,h⟩ := h
  exact ⟨_,fun k ↦ .next rfl (r k), h.tick⟩

private theorem Run.loop_false {f : ValueFunction n} {B p s} (h : s.flag = false) :
    Run f B ⟨1,0,0⟩ (.loop p) s s := by
  exact ⟨[.base .tick], fun k ↦ .next (by simp [step,h]) (.refl k s), le_rfl,le_rfl,le_rfl,
    by simp [WritesFit,Event.rationals,RationalTape.Event.rational]⟩

private theorem Run.loop_true {f : ValueFunction n} {B c d p s u z}
    (hf : s.flag = true) (h : Run f B c p s u) (g : Run f B d (.loop p) u z) :
    Run f B (c.join d) (.loop p) s z := by
  obtain ⟨t,r,h⟩ := h
  obtain ⟨v,rr,g⟩ := g
  exact ⟨_,fun k ↦ .next (by simp [step,hf]) (reach_trans (r (some (.loop p)::k)) (rr k)),
    h.join g⟩

private def op (i : RationalTape.Instr) : Cmd := .op (.base i)

private theorem one {f : ValueFunction n} {B t a s z i} (e : RationalTape.Event)
    (hs : ∀ k : Stack ℕ, step none s (some (op i)::k) = .next (.base e) z k)
    (ht : 1 ≤ t) (ha : arithmetic [.base e] ≤ a) (hc : entries [.base e] = 0)
    (hw : ∀ x ∈ e.rational.toList, RationalTape.ratSize x ≤ B) : Run f B ⟨t,a,0⟩ (op i) s z := by
  refine ⟨[.base e],fun k ↦ .next (hs k) (.refl k z),ht,ha,hc.le,?_⟩
  intro d hd x hx
  obtain rfl := List.mem_singleton.mp hd
  exact hw x hx

private def withFlag (s : Store) (b : Bool) := {s with flag := b}
private def bitSet (s : Store) (j : ℕ) (t : RationalTape.Tape Bool) :=
  {s with bit := Function.update s.bit j t}
private def ratSet (s : Store) (j : ℕ) (t : RationalTape.Tape ℚ) :=
  {s with rat := Function.update s.rat j t}
private def moveBit (s : Store) (j : ℕ) (dir : RationalTape.Dir) := bitSet s j ((s.bit j).move dir)
private def moveRat (s : Store) (j : ℕ) (dir : RationalTape.Dir) := ratSet s j ((s.rat j).move dir)
private def writeBit (s : Store) (j : ℕ) := bitSet s j ((s.bit j).write s.flag)
private def rread (s : Store) (j : ℕ) := (s.rat j).read

private abbrev singleCost : Cost := ⟨1,0,0⟩

private theorem setFlag {f : ValueFunction n} {B} (s : Store) (b) :
    Run f B singleCost (op (.setFlag b)) s (withFlag s b) :=
  one .tick (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem bread {f : ValueFunction n} {B} (s : Store) (j) :
    Run f B singleCost (op (.bitRead j)) s (withFlag s (s.bit j).read) :=
  one .tick (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem bwrite {f : ValueFunction n} {B} (s : Store) (j) :
    Run f B singleCost (op (.bitWrite j)) s (writeBit s j) :=
  one .tick (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem bmove {f : ValueFunction n} {B} (s : Store) (j dir) :
    Run f B singleCost (op (.bitMove j dir)) s (moveBit s j dir) :=
  one .tick (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem rmove {f : ValueFunction n} {B} (s : Store) (j dir) :
    Run f B singleCost (op (.ratMove j dir)) s (moveRat s j dir) :=
  one .tick (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem lit {f : ValueFunction n} {B} (s : Store) (j) (v : RationalTape.Literal)
    (h : RationalTape.ratSize v.value ≤ B) :
    Run f B singleCost (op (.literal j v)) s (s.putRat j v.value) :=
  one (.store _) (fun _ ↦ rfl) le_rfl le_rfl rfl (by simpa [RationalTape.Event.rational] using h)

private theorem copy {f : ValueFunction n} {B} (s : Store) (j k) (h : RationalTape.ratSize (rread s k) ≤ B) :
    Run f B singleCost (op (.copy j k)) s (s.putRat j (rread s k)) :=
  one (.store (rread s k)) (fun _ ↦ rfl) le_rfl le_rfl rfl (by simpa [RationalTape.Event.rational] using h)

private theorem field {f : ValueFunction n} {B} (s : Store) (j k l) (m : RationalTape.FieldOp)
    (h : m = .div → rread s l ≠ 0) (hw : RationalTape.ratSize (m.value (rread s k) (rread s l)) ≤ B) :
    Run f B ⟨1,1,0⟩ (op (.field m j k l)) s (s.putRat j (m.value (rread s k) (rread s l))) :=
  one (.field m (m.value (rread s k) (rread s l))) (fun _ ↦ by
    have hn : ¬ (m = .div ∧ (s.rat l).read = 0) := fun hh ↦ h hh.1 hh.2
    simp [step,op,primitive,RationalTape.primitive,rread,hn])
    le_rfl le_rfl rfl (by simpa [RationalTape.Event.rational] using hw)

private theorem test {f : ValueFunction n} {B} (s : Store) (j k) (c : RationalTape.Test) :
    Run f B ⟨1,1,0⟩ (op (.compare c j k)) s (withFlag s (c.value (rread s j) (rread s k))) :=
  one (.comparison _) (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem tag {f : ValueFunction n} {B} (s : Store) :
    Run f B singleCost (op .emitTag) s {s with tagRev := s.flag::s.tagRev} :=
  one .tick (fun _ ↦ rfl) le_rfl le_rfl rfl (by simp [RationalTape.Event.rational])

private theorem value {f : ValueFunction n} {B} (s : Store) (h : RationalTape.ratSize (f (request n s)) ≤ B) :
    Run f B ⟨n+3,0,1⟩ (.hole 0) s (reply f s) := by
  let inside : Trace := List.replicate n (.base .tick) ++ [.base (.store (f (request n s)))]
  refine ⟨_,fun k ↦ .call rfl (show valueCall f 0 s inside (reply f s) from ⟨rfl,rfl,rfl⟩)
    (.refl k _), ?_,?_,?_,?_⟩
  · simp [inside, Nat.add_assoc]
  · simp [arithmetic,inside,List.countP_replicate]
  · simp [entries,inside,List.countP_replicate]
  · intro e he x hx
    simp [inside] at he
    rcases he with rfl | ⟨_,rfl⟩ | rfl | rfl <;>
      simp [Event.rationals,RationalTape.Event.rational] at hx
    simpa [hx] using h

/-- Straight-line fragments of the caller. Both the clock and the post-state are
functions of the actual input, so a loop invariant can refer to either. -/
private inductive Action where
  | flag (b : Bool)
  | bread (j : ℕ)
  | bwrite (j : ℕ)
  | bmove (j : ℕ) (d : RationalTape.Dir)
  | rmove (j : ℕ) (d : RationalTape.Dir)
  | lit (j : ℕ) (v : RationalTape.Literal)
  | copy (j k : ℕ)
  | field (m : RationalTape.FieldOp) (j k l : ℕ)
  | test (m : RationalTape.Test) (k l : ℕ)
  | value
  | tag

private def Action.code : Action → Cmd
  | .flag b => op (.setFlag b)
  | .bread j => op (.bitRead j)
  | .bwrite j => op (.bitWrite j)
  | .bmove j d => op (.bitMove j d)
  | .rmove j d => op (.ratMove j d)
  | .lit j v => op (.literal j v)
  | .copy j k => op (.copy j k)
  | .field m j k l => op (.field m j k l)
  | .test m k l => op (.compare m k l)
  | .value => .hole 0
  | .tag => op .emitTag

private def Action.out (f : ValueFunction n) (s : Store) : Action → Store
  | .flag b => withFlag s b
  | .bread j => withFlag s (s.bit j).read
  | .bwrite j => writeBit s j
  | .bmove j d => moveBit s j d
  | .rmove j d => moveRat s j d
  | .lit j v => s.putRat j v.value
  | .copy j k => s.putRat j (rread s k)
  | .field m j k l => s.putRat j (m.value (rread s k) (rread s l))
  | .test m k l => withFlag s (m.value (rread s k) (rread s l))
  | .value => reply f s
  | .tag => {s with tagRev := s.flag :: s.tagRev}

private def Action.cost (n : ℕ) : Action → Cost
  | .field .. | .test .. => ⟨1,1,0⟩
  | .value => ⟨n+3,0,1⟩
  | _ => singleCost

private def Action.valid (f : ValueFunction n) (B : ℕ) (s : Store) : Action → Prop
  | .lit _ v => RationalTape.ratSize v.value ≤ B
  | .copy _ k => RationalTape.ratSize (rread s k) ≤ B
  | .field m _ k l => (m = .div → rread s l ≠ 0) ∧
      RationalTape.ratSize (m.value (rread s k) (rread s l)) ≤ B
  | .value => RationalTape.ratSize (f (request n s)) ≤ B
  | _ => True

private theorem Action.run (f : ValueFunction n) (B : ℕ) (s : Store) (a : Action)
    (h : a.valid f B s) : Run f B (a.cost n) a.code s (a.out f s) := by
  cases a with
  | flag => exact setFlag ..
  | bread => exact Tape.bread ..
  | bwrite => exact Tape.bwrite ..
  | bmove => exact Tape.bmove ..
  | rmove => exact Tape.rmove ..
  | lit => exact Tape.lit _ _ _ h
  | copy => exact Tape.copy _ _ _ h
  | field => exact Tape.field _ _ _ _ _ h.1 h.2
  | test => exact Tape.test ..
  | value => exact Tape.value _ h
  | tag => exact Tape.tag _

private def block : List Action → Cmd
  | [] => .skip
  | a :: as => .seq a.code (block as)

private def result (f : ValueFunction n) (s : Store) (as : List Action) :=
  as.foldl (fun z a => a.out f z) s

private def charges (n : ℕ) : List Action → Cost
  | [] => singleCost
  | a :: as => (a.cost n).join (charges n as)

private def ready (f : ValueFunction n) (B : ℕ) (s : Store) : List Action → Prop
  | [] => True
  | a :: as => a.valid f B s ∧ ready f B (a.out f s) as

private theorem block_run (f : ValueFunction n) (B : ℕ) (as : List Action) (s : Store)
    (h : ready f B s as) : Run f B (charges n as) (block as) s (result f s as) := by
  induction as generalizing s with
  | nil => exact ⟨[.base .tick],fun k ↦ .next rfl (.refl k s), le_rfl,le_rfl,le_rfl,
      by simp [WritesFit,Event.rationals,RationalTape.Event.rational]⟩
  | cons a as ih => exact (a.run f B s h.1).seq (ih _ h.2)

private def prefixSet (n i : ℕ) := Finset.univ.filter fun v : Fin n ↦ v.val < i

private def prefixVal (F : IntegralOracle n) (i : ℕ) : ℚ := F (prefixSet n i)

private def scalar (x : ℚ) : RationalTape.Tape ℚ := ⟨0, fun j ↦ if j = 0 then x else 0⟩

/-- Canonical store after the first i prefix evaluations following the empty-set call. -/
private def scanned (F : IntegralOracle n) (i : ℕ) : Store where
  rat j := match j with
    | 0 | 6 => scalar (prefixVal F i)
    | 1 | 2 => scalar 1
    | 3 => ⟨i, fun u ↦ if u < i then (u : ℚ) else 0⟩
    | 4 => ⟨i, fun u ↦ if u < i then prefixVal F (u+1) - prefixVal F u else 0⟩
    | 5 => scalar (i : ℚ)
    | _ => scalar 0
  bit j := match j with
    | 0 => ⟨i, fun u ↦ decide (u < n)⟩
    | 1 => ⟨i, fun u ↦ decide (u < i)⟩
    | _ => ⟨0, fun _ ↦ false⟩
  flag := decide (i < n)
  queryRev := []
  tagRev := []
  outputRev := []

private def initHead : List Action :=
  [.lit 1 .one, .lit 2 .one, .value, .copy 6 0, .bread 0]

private def initRow : List Action :=
  [.flag true, .bwrite 1, .value, .copy 3 5, .field .sub 4 0 6, .copy 6 0,
   .field .add 5 5 1, .rmove 3 .right, .rmove 4 .right, .bmove 1 .right, .bmove 0 .right,
   .bread 0]

private def initializeCode : Cmd := .seq (block initHead) (.loop (block initRow))

private theorem store_ext {s z : Store} (hr : ∀ j, s.rat j = z.rat j)
    (hb : ∀ j, s.bit j = z.bit j) (hf : s.flag = z.flag) (hq : s.queryRev = z.queryRev)
    (ht : s.tagRev = z.tagRev) (ho : s.outputRev = z.outputRev) : s = z := by
  cases s; cases z; simp_all; exact ⟨funext hr, funext hb⟩

private theorem tape_ext {α : Type} {s z : RationalTape.Tape α} (hp : s.pos = z.pos)
    (hc : ∀ j, s.cell j = z.cell j) : s = z := by
  cases s; cases z; simp_all; exact funext hc

private theorem request_of_bits {s : Store} {i : ℕ}
    (hs : ∀ j, (s.bit 1).cell j = decide (j < i)) : request n s = prefixSet n i := by
  ext v
  simp [request,prefixSet,hs]

private theorem input_request : request n (initial [n] []) = prefixSet n 0 := by
  apply request_of_bits
  simp [initial]

private def initWidth (K n : ℕ) := 4 + (2*(K+1)*(n+1)).size

private theorem prefix_size {F : IntegralOracle n} {K : ℕ} (h : LinearlyBounded K F)
    (A : Finset (Fin n)) : RationalTape.ratSize (values F A) ≤ initWidth K n := by
  have hh := Nat.size_le_size ((h A).trans (show K*(n+1) ≤ 2*(K+1)*(n+1) by gcongr <;> omega))
  simpa [RationalTape.ratSize,values,initWidth,Nat.size_one] using (show 1+(F A).natAbs.size+1 ≤ _ by
    change _ ≤ 4+(2*(K+1)*(n+1)).size; omega)

private theorem diff_size {F : IntegralOracle n} {K : ℕ} (h : LinearlyBounded K F)
    (i : ℕ) : RationalTape.ratSize (prefixVal F (i+1) - prefixVal F i) ≤ initWidth K n := by
  have hi := h (prefixSet n i)
  have hj := h (prefixSet n (i+1))
  have hh := Int.natAbs_sub_le (F (prefixSet n (i+1))) (F (prefixSet n i))
  have ha := Nat.size_le_size (show (F (prefixSet n (i+1)) - F (prefixSet n i)).natAbs ≤
        2*(K+1)*(n+1) by nlinarith)
  unfold prefixVal
  rw [← Int.cast_sub]
  simp only [RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast, initWidth, Nat.size_one]
  omega

private theorem index_size {i n : ℕ} (hi : i ≤ n) (K : ℕ) :
    RationalTape.ratSize (i : ℚ) ≤ initWidth K n := by
  have h := Nat.size_le_size (show i ≤ 2*(K+1)*(n+1) by nlinarith)
  simp [RationalTape.ratSize,initWidth,Nat.size_one]; omega

private theorem scanned_request (F : IntegralOracle n) (i : ℕ) :
    request n (writeBit (withFlag (scanned F i) true) 1) = prefixSet n (i+1) := by
  apply request_of_bits
  intro j
  by_cases h : j = i
  · subst j; simp [writeBit,withFlag,scanned,bitSet,RationalTape.Tape.write]
  · simp [writeBit,withFlag,scanned,bitSet,RationalTape.Tape.write,Function.update_of_ne h]
    omega

private theorem initial_mask (F : IntegralOracle n) :
    request n (((initial [n] []).putRat 1 1).putRat 2 1) = prefixSet n 0 :=
  input_request

private theorem head_ok (F : IntegralOracle n) {K : ℕ} (h : LinearlyBounded K F) :
    ready (values F) (initWidth K n) (initial [n] []) initHead := by
  have h1 : RationalTape.ratSize 1 ≤ initWidth K n := by
    change 3 ≤ 4+_; omega
  simpa [initHead,ready,Action.valid,Action.out,RationalTape.Literal.value,initial_mask,reply,rread,
    RationalTape.Store.putRat,RationalTape.Tape.write,RationalTape.Tape.read,h1,request,initial] using
    (And.intro h1 (prefix_size h ∅))

private theorem head_result (F : IntegralOracle n) :
    result (values F) (initial [n] []) initHead = scanned F 0 := by
  let s := initial [n] []
  have hr : request n ((s.putRat 1 1).putRat 2 1) = prefixSet n 0 := initial_mask F
  apply store_ext
  · intro j
    apply tape_ext
    · rcases j with _|_|_|_|_|_|_|j <;> rfl
    · intro a
      rcases j with _|_|_|_|_|_|_|j <;> by_cases ha : a = 0 <;>
        simp [initHead,result,Action.out,scanned,scalar,withFlag,reply,rread,RationalTape.Literal.value,
          RationalTape.Store.putRat,RationalTape.Tape.read,RationalTape.Tape.write,prefixVal,values,request,IntegerTape.initial,
          RationalTape.initial,prefixSet,ha,Function.update_apply]
  · intro j
    rcases j with _|_|j <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem read_put_same (s : Store) (j : ℕ) (q : ℚ) :
    rread (s.putRat j q) j = q := by
  simp [rread,RationalTape.Store.putRat,RationalTape.Tape.write,RationalTape.Tape.read]

private theorem read_put_other (s : Store) {j k : ℕ} (q : ℚ) (h : j ≠ k) :
    rread (s.putRat k q) j = rread s j := by
  simp [rread,RationalTape.Store.putRat,Function.update_of_ne h]

private theorem read_scalar (x : ℚ) : (scalar x).read = x := by
  simp [scalar,RationalTape.Tape.read]

private def firstRow (F : IntegralOracle n) (i : ℕ) :=
  writeBit (withFlag (scanned F i) true) 1

private theorem row_reply (F : IntegralOracle n) (i : ℕ) :
    reply (values F) (firstRow F i) = (firstRow F i).putRat 0 (prefixVal F (i+1)) := by
  rw [reply,firstRow,scanned_request]; rfl

private theorem row_ok (F : IntegralOracle n) {K i : ℕ} (h : LinearlyBounded K F) (hi : i < n) :
    ready (values F) (initWidth K n) (scanned F i) initRow := by
  have hp (k : ℕ) : RationalTape.ratSize (prefixVal F k) ≤ initWidth K n := prefix_size h _
  have hw := index_size (Nat.succ_le_of_lt hi) K
  have hw0 := index_size hi.le K
  have hd := diff_size h i
  have h1 : rread (firstRow F i) 1 = 1 := read_scalar _
  have h5 : rread (firstRow F i) 5 = i := read_scalar _
  have h6 : rread (firstRow F i) 6 = prefixVal F i := read_scalar _
  change True ∧ True ∧ RationalTape.ratSize (values F (request n (firstRow F i))) ≤ _ ∧ _
  refine ⟨trivial,trivial,?_,?_⟩
  · rw [firstRow,scanned_request]; exact hp _
  · change ready _ _ (reply (values F) (firstRow F i)) _
    rw [row_reply]
    simp only [ready,Action.valid,Action.out,read_put_same,read_put_other _ _ (by decide : 5 ≠ 0),
      read_put_other _ _ (by decide : 0 ≠ 3),read_put_other _ _ (by decide : 6 ≠ 3),
      read_put_other _ _ (by decide : 6 ≠ 0),read_put_other _ _ (by decide : 0 ≠ 4),
      read_put_other _ _ (by decide : 5 ≠ 6),read_put_other _ _ (by decide : 5 ≠ 4),
      read_put_other _ _ (by decide : 5 ≠ 3),read_put_other _ _ (by decide : 1 ≠ 6),
      read_put_other _ _ (by decide : 1 ≠ 4),read_put_other _ _ (by decide : 1 ≠ 3),
      read_put_other _ _ (by decide : 1 ≠ 0),h1,h5,h6,RationalTape.FieldOp.value]
    simp only [Nat.cast_succ] at hw
    simp [hd,hw0,hw,hp]

private def rowWrites (F : IntegralOracle n) (i : ℕ) :=
  (((((firstRow F i).putRat 0 (prefixVal F (i+1))).putRat 3 i).putRat 4
    (prefixVal F (i+1)-prefixVal F i)).putRat 6 (prefixVal F (i+1))).putRat 5 (i+1)

private def rowMoves (s : Store) :=
  moveBit (moveBit (moveRat (moveRat s 3 .right) 4 .right) 1 .right) 0 .right

private theorem row_actions (F : IntegralOracle n) (i : ℕ) :
    result (values F) (scanned F i) initRow =
      withFlag (rowMoves (rowWrites F i)) (((rowMoves (rowWrites F i)).bit 0).read) := by
  have h1 : rread (firstRow F i) 1 = 1 := read_scalar _
  have h5 : rread (firstRow F i) 5 = i := read_scalar _
  have h6 : rread (firstRow F i) 6 = prefixVal F i := read_scalar _
  simp (disch := decide) only [result,initRow,List.foldl_cons,List.foldl_nil,Action.out,
    (show writeBit (withFlag (scanned F i) true) 1 = firstRow F i from rfl),row_reply,read_put_same,read_put_other,h1,h5,h6,RationalTape.FieldOp.value,
    rowMoves,rowWrites]

private theorem row_result (F : IntegralOracle n) (i : ℕ) :
    result (values F) (scanned F i) initRow = scanned F (i+1) := by
  rw [row_actions]
  apply store_ext
  · intro j
    apply tape_ext
    · rcases j with _|_|_|_|_|_|_|j <;> rfl
    · intro a
      rcases j with _|_|_|_|_|_|_|j <;>
        simp [rowMoves,rowWrites,withFlag,moveRat,moveBit,ratSet,bitSet,firstRow,writeBit,
          RationalTape.Store.putRat,RationalTape.Tape.write,RationalTape.Tape.move,scanned,scalar,Function.update_apply] <;>
        split_ifs <;> simp_all <;> omega
  · intro j
    apply tape_ext
    · rcases j with _|_|j <;> rfl
    · intro a
      rcases j with _|_|j <;>
        simp [rowMoves,rowWrites,withFlag,moveBit,bitSet,firstRow,writeBit,
          RationalTape.Store.putRat,RationalTape.Tape.write,RationalTape.Tape.move,scanned,Function.update_apply,
          ratSet,moveRat] <;> by_cases a = i <;> simp_all <;> omega
  · rfl
  · rfl
  · rfl
  · rfl

private def loopFee (unit : Cost) (k : ℕ) : Cost :=
  ⟨1 + k * (unit.steps+1), k*unit.arith, k*unit.calls⟩

private theorem countedLoop {f : ValueFunction n} {B : ℕ} {body : Cmd} (c : Cost)
    (N : ℕ) (s : ℕ → Store) (flagEq : ∀ i ≤ N, (s i).flag = decide (i < N))
    (once : ∀ i < N, Run f B c body (s i) (s (i+1))) (i : ℕ) (hi : i ≤ N) :
    Run f B (loopFee c (N-i)) (.loop body) (s i) (s N) := by
  by_cases h : i = N
  · subst i
    simpa [loopFee] using (Run.loop_false (f:=f) (B:=B) (p:=body)
      (by simpa using flagEq N le_rfl))
  · have hlt : i < N := lt_of_le_of_ne hi h
    have ht : (s i).flag = true := by simp [flagEq i hi,hlt]
    have ih := countedLoop c N s flagEq once (i+1) hlt
    have he : N-i = N-(i+1)+1 := by omega
    exact ((Run.loop_true ht (once i hlt) ih).mono (by simp [Cost.join,loopFee,he,add_mul]; omega)
      (by simp [Cost.join,loopFee,he,add_mul]; omega)
      (by simp [Cost.join,loopFee,he,add_mul]; omega))
termination_by N-i

private theorem initialization_run {F : IntegralOracle n} {K : ℕ} (h : LinearlyBounded K F) :
    Run (values F) (initWidth K n) ⟨(n+30)*(n+2), 2*n, n+1⟩ initializeCode
      (initial [n] []) (scanned F n) := by
  have hhead := block_run _ _ _ _ (head_ok F h)
  rw [head_result] at hhead
  have hloop := countedLoop (f:=values F) (B:=initWidth K n) (body:=block initRow)
    (charges n initRow) n (scanned F) (fun _ _ ↦ rfl) (fun i hi ↦ by
      have hr := block_run _ _ _ _ (row_ok F h hi)
      rwa [row_result] at hr) 0 (Nat.zero_le n)
  apply (hhead.seq hloop).mono <;>
    simp [charges,Action.cost,Cost.join,loopFee,initHead,initRow,singleCost] <;> nlinarith

private theorem singleton_point (f : ValueFunction n) (o : Order n) :
    point f (Finsupp.single o 1) = greedy f o := by
  classical
  ext u
  simp [point,Finsupp.support_single_ne_zero _ (one_ne_zero : (1:ℚ) ≠ 0)]

private theorem identity_greedy (F : IntegralOracle n) (v : Fin n) :
    greedy (normalize (values F)) (Equiv.refl _) v =
    prefixVal F (v.val+1) - prefixVal F v.val := by
  have hh : (Finset.univ.filter fun u : Fin n ↦ u ≤ v) = prefixSet n (v.val+1) := by
    ext u; simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Nat.lt_succ_iff]; rfl
  change ((F (Finset.univ.filter fun u ↦ u ≤ v) : ℚ) - _) -
    ((F (prefixSet n v.val) : ℚ) - _) = prefixVal F (v.val+1) - prefixVal F v.val
  rw [hh]
  unfold prefixVal
  ring

private theorem initialization_displays (F : IntegralOracle n) :
    displays (normalize (values F)) (Finsupp.single (Equiv.refl _) 1) (scanned F n) := by
  classical
  let w : Mixture n := Finsupp.single (Equiv.refl _) 1
  have hs : w.support = {Equiv.refl _} := Finsupp.support_single_ne_zero _ one_ne_zero
  have hc : w.support.card = 1 := by simp [hs]
  change (scanned F n |>.rat 1 |>.cell 0) = (w.support.card : ℚ) ∧ _
  refine ⟨by simp [scanned,scalar,hc], ?_, ?_⟩
  · intro v
    rw [singleton_point,identity_greedy]
    simp [scanned,v.isLt]
  · let row := (w.support.equivFin).symm
    refine ⟨row,fun j ↦ ?_⟩
    have hj : j.val = 0 := by have hh : j.val < w.support.card := j.isLt; omega
    have ho : (row j).val = Equiv.refl _ := by simpa [hs] using (row j).property
    simp [ho,hj,scanned,scalar]

end Tape

/-! Denominators and stopping along finite histories. -/

private def shifted (F : IntegralOracle n) : IntegralOracle n := fun A ↦ F A - F ∅

private theorem values_shifted (F : IntegralOracle n) : values (shifted F) = normalize (values F) := by
  funext A; simp [values,shifted,normalize]

private theorem shifted_bound {F : IntegralOracle n} {K : ℕ} (h : LinearlyBounded K F) :
    LinearlyBounded (2*K) (shifted F) := fun A ↦ (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (h A) (h ∅)).trans (by ring_nf; omega))

private theorem shifted_inc (n K : ℕ) : increment 27 (2*K) n ≤ increment 54 K n := by
  have h := Nat.size_le_size (show 2*K+2 ≤ 2*(K+2) by omega)
  have h' := Nat.size_mul_le 2 (K+2)
  have h2 : (2:ℕ).size = 2 := rfl
  have hN : 0 < (n+2).size := Nat.size_pos.mpr (by omega)
  have hK : 0 < (K+2).size := Nat.size_pos.mpr (by omega)
  unfold increment
  have := Nat.mul_le_mul_left (27*(n+1)) (show (n+2).size+(2*K+2).size ≤
      2*((n+2).size+(K+2).size) by omega)
  nlinarith only [this]

private theorem normalized_den {F : IntegralOracle n} {K d : ℕ} (h : LinearlyBounded K F)
    {w z : Mixture n} (hd : CommonDenominator (normalize (values F)) w d)
    (it : Iteration (normalize (values F)) w z) :
    ∃ q : ℕ, 0 < q ∧ q.size ≤ increment 54 K n ∧
      CommonDenominator (normalize (values F)) z (d*q) ∧ (d*q).size ≤ d.size + increment 54 K n := by
  rw [← values_shifted] at hd it ⊢
  obtain ⟨q,hq,hs,hc,hb⟩ := iteration_denominator (shifted_bound h) hd it
  exact ⟨q,hq,hs.trans (shifted_inc ..),hc,hb.trans (Nat.add_le_add_left (shifted_inc ..) _)⟩

private theorem singleton_den (F : IntegralOracle n) (o : Order n) :
    CommonDenominator (normalize (values F)) (Finsupp.single o 1) 1 := by
  classical
  refine ⟨one_pos,?_,?_⟩
  · simp [Finsupp.support_single_ne_zero _ (one_ne_zero : (1:ℚ) ≠ 0)]
  · intro v
    rw [Tape.singleton_point,← values_shifted,← augQ_succ]
    simp [augQ]

theorem denominator_history {F : IntegralOracle n} {K k : ℕ} (h : LinearlyBounded K F)
    (w : Fin (k+1) → Mixture n) (o : Order n) (h0 : w 0 = Finsupp.single o 1)
    (it : ∀ i : Fin k, Iteration (normalize (values F)) (w i.castSucc) (w i.succ)) :
    ∃ D : Fin (k+1) → ℕ, D 0 = 1 ∧ (∀ i, CommonDenominator (normalize (values F)) (w i) (D i) ∧
      (D i).size ≤ 1+i.val*increment 54 K n) ∧
      ∀ i : Fin k, ∃ q : ℕ, 0 < q ∧ D i.succ = D i.castSucc * q ∧ q.size ≤ increment 54 K n ∧
        (D i.succ).size ≤ (D i.castSucc).size + increment 54 K n := by
  classical
  let g := normalize (values F)
  let factor (i : Fin k) (d : ℕ) := if hd : CommonDenominator g (w i.castSucc) d then
    (normalized_den h hd (it i)).choose else 1
  have factor_spec (i : Fin k) (d : ℕ) (hd : CommonDenominator g (w i.castSucc) d) :
      0 < factor i d ∧ (factor i d).size ≤ increment 54 K n ∧
      CommonDenominator g (w i.succ) (d*factor i d) ∧
        (d*factor i d).size ≤ d.size+increment 54 K n := by
    simpa only [factor,dif_pos hd] using (normalized_den h hd (it i)).choose_spec
  let D : Fin (k+1) → ℕ := Fin.induction 1 (fun i d ↦ d * factor i d)
  have dz : D 0 = 1 := Fin.induction_zero ..
  have ds (i : Fin k) : D i.succ = D i.castSucc * factor i (D i.castSucc) := Fin.induction_succ ..
  have inv (i : Fin (k+1)) : CommonDenominator g (w i) (D i) ∧ (D i).size ≤ 1+i.val*increment 54 K n := by
    induction i using Fin.induction with
    | zero => rw [dz,h0]; exact ⟨singleton_den F o,by simp [Nat.size_one]⟩
    | succ i ih =>
      have hh := factor_spec i _ ih.1
      rw [ds]
      refine ⟨hh.2.2.1,hh.2.2.2.trans ?_⟩
      simpa [Nat.add_mul,Nat.add_assoc] using Nat.add_le_add_right ih.2 (increment 54 K n)
  refine ⟨D,dz,inv,fun i ↦ ?_⟩
  have hh := factor_spec i _ (inv i.castSucc).1
  exact ⟨_,hh.1,ds i,hh.2.1,(ds i).symm ▸ hh.2.2.2⟩

/-- Each choice of a legal successor must reach a terminal mixture from a singleton.
The first terminal time is bounded even when ties are resolved externally. -/
theorem first_terminal {f : ValueFunction n} (w : ℕ → Mixture n) {o : Order n}
    (h0 : w 0 = Finsupp.single o 1) (step : ∀ i, ¬ Terminal f (w i) → Iteration f (w i) (w (i+1))) :
    ∃ k ≤ 20*(n+1)^5, Terminal f (w k) ∧ ∀ i < k, ¬ Terminal f (w i) := by
  classical
  let b := 20*(n+1)^5
  have ex : ∃ k, k ≤ b ∧ Terminal f (w k) := by
    by_contra! h
    have hbound := iterationBound20 (f:=f) (b+1) (fun i ↦ w i.val) o h0
      (fun i ↦ step i.val (h i.val (Nat.le_of_lt_succ i.isLt)))
    change b+1 ≤ b at hbound
    omega
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun i hi ht ↦ Nat.find_min ex hi ⟨hi.le.trans (Nat.find_spec ex).1,ht⟩⟩

namespace Tape
open IntegerTape

/-! Computed addresses may require polynomially many head moves. Address walks
read unary bit tapes and contribute zero arithmetic operations and zero calls. -/

private inductive Head where
  | rat (j : ℕ)
  | bit (j : ℕ)
  deriving DecidableEq

private def Head.pos (t : Head) (s : Store) : ℕ := match t with
  | .rat j => (s.rat j).pos
  | .bit j => (s.bit j).pos

private def Head.atPos (t : Head) (s : Store) (p : ℕ) : Store := match t with
  | .rat j => ratSet s j {s.rat j with pos := p}
  | .bit j => bitSet s j {s.bit j with pos := p}

private def Head.motion (t : Head) (d : RationalTape.Dir) : Action := match t with
  | .rat j => .rmove j d
  | .bit j => .bmove j d

private def shift : RationalTape.Dir → ℕ → ℕ → ℕ
  | .left, pos, k => pos - k
  | .right, pos, k => pos + k

private theorem shift_add (dir : RationalTape.Dir) (p a b : ℕ) :
    shift dir (shift dir p a) b = shift dir p (a+b) := by cases dir <;> simp [shift,Nat.sub_sub,Nat.add_assoc]

private theorem atPos_self (t : Head) (s : Store) : t.atPos s (t.pos s) = s := by
  cases t <;> simp [Head.atPos,Head.pos,ratSet,bitSet,Function.update_eq_self]

private theorem atPos_twice (t : Head) (s : Store) (a b : ℕ) :
    t.atPos (t.atPos s a) b = t.atPos s b := by
  cases t <;> simp [Head.atPos,ratSet,bitSet,Function.update_self]

private theorem pos_set (t : Head) (s : Store) (p : ℕ) : t.pos (t.atPos s p) = p := by
  cases t <;> simp [Head.atPos,Head.pos,ratSet,bitSet]

private theorem pos_other {u v : Head} (h : u ≠ v) (s : Store) (p : ℕ) :
    u.pos (v.atPos s p) = u.pos s := by
  cases u <;> cases v <;> simp_all [Head.atPos,Head.pos,ratSet,bitSet]

private theorem atPos_swap {u v : Head} (h : u ≠ v) (s : Store) (i j : ℕ) :
    u.atPos (v.atPos s j) i = v.atPos (u.atPos s i) j := by
  cases u <;> cases v <;> simp_all [Head.atPos,ratSet,bitSet] <;>
    simp [Ne.symm h] <;> apply Function.update_comm <;> exact Ne.symm h

private theorem cell_atPos (t : Head) (s : Store) (p j : ℕ) :
    ((t.atPos s p).bit j).cell = (s.bit j).cell := by
  cases t with
  | rat _ => rfl
  | bit k =>
    by_cases h : j = k <;> simp [Head.atPos,bitSet,h]

private theorem atPos_flag (t : Head) (s : Store) (p : ℕ) (b : Bool) :
    t.atPos (withFlag s b) p = withFlag (t.atPos s p) b := by cases t <;> rfl

private theorem pos_flag (t : Head) (s : Store) (b : Bool) : t.pos (withFlag s b) = t.pos s := by
  cases t <;> rfl

private theorem flag_twice (s : Store) (b d : Bool) : withFlag (withFlag s b) d = withFlag s d := rfl

private theorem motion_out (f : ValueFunction n) (s : Store) (t : Head) (d : RationalTape.Dir) :
    (t.motion d).out f s = t.atPos s (shift d (t.pos s) 1) := by cases t <;> cases d <;> rfl

private def ncell (k j : ℕ) : Bool := decide (0 < j ∧ j ≤ k)

/-- The left delimiter is at zero. The register rests on its rightmost one or at zero. -/
private def Unary (s : Store) (j k : ℕ) := (s.bit j).cell = ncell k ∧ (s.bit j).pos = k

private def moveRead (j : ℕ) (d : RationalTape.Dir) : Cmd := .seq (op (.bitMove j d)) (op (.bitRead j))

private theorem moveRead_run (f : ValueFunction n) (B : ℕ) (s : Store) (j : ℕ) (d : RationalTape.Dir) :
    let t := Head.bit j
    let p := shift d (t.pos s) 1
    Run f B ⟨3,0,0⟩ (moveRead j d) s (withFlag (t.atPos s p) ((s.bit j).cell p)) := by
  have h := (bmove (f:=f) (B:=B) s j d).seq (bread (moveBit s j d) j)
  have he := motion_out f s (.bit j) d
  change moveBit s j d = _ at he
  rw [he] at h
  simpa [moveRead,Cost.join,singleCost,RationalTape.Tape.read,Head.atPos,Head.pos,bitSet] using h

private def restore (j : ℕ) : Cmd := .seq (moveRead j .right)
  (.seq (.loop (moveRead j .right)) (op (.bitMove j .left)))

private theorem restore_run (f : ValueFunction n) (B : ℕ) (s : Store) {j k : ℕ}
    (hc : (s.bit j).cell = ncell k) (hp : (s.bit j).pos = 0) :
    Run f B ⟨4*k+7,0,0⟩ (restore j) s (withFlag ((Head.bit j).atPos s k) false) := by
  let t := Head.bit j
  let st (i : ℕ) := withFlag (t.atPos s (i+1)) (decide (i<k))
  have h0 : Run f B ⟨3,0,0⟩ (moveRead j .right) s (st 0) := by
    simpa [st,t,Head.pos,shift,hp,hc,ncell,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using moveRead_run f B s j .right
  have body (i : ℕ) (_hi : i < k) : Run f B ⟨3,0,0⟩ (moveRead j .right) (st i) (st (i+1)) := by
    have hc' : ((st i).bit j).cell = ncell k := (cell_atPos t s _ j).trans hc
    have hp' : t.pos (st i) = i+1 := by simp [st,pos_flag,pos_set]
    simpa only [show Head.bit j = t by rfl,hp',hc',shift,st,atPos_flag,atPos_twice,flag_twice,
      ncell, Nat.zero_lt_succ, true_and, Nat.succ_le_iff] using moveRead_run f B (st i) j .right
  have hbody := countedLoop (f:=f) (B:=B) (body:=moveRead j .right) ⟨3,0,0⟩ k st
    (fun _ _ ↦ rfl) body 0 (Nat.zero_le _)
  have he := motion_out f (st k) t .left
  change moveBit (st k) j .left = _ at he
  have hp' : t.pos (st k) = k+1 := by simp [st,pos_flag,pos_set]
  rw [hp'] at he
  have hh := bmove (f:=f) (B:=B) (st k) j .left
  rw [he] at hh
  have hend : t.atPos (st k) (shift .left (k+1) 1) = withFlag (t.atPos s k) false := by
    simp [st,shift,atPos_twice,atPos_flag]
  rw [hend] at hh
  exact (h0.seq (hbody.seq hh)).mono (by simp [loopFee,Cost.join,singleCost]; omega) le_rfl le_rfl

private inductive Address where
  | zero
  | one
  | plus (a b : Address)
  | times (reg : ℕ) (a : Address)

private def Address.val (regs : ℕ → ℕ) : Address → ℕ
  | .zero => 0
  | .one => 1
  | .plus a b => a.val regs + b.val regs
  | .times j a => regs j * a.val regs

private def Address.uses : Address → Finset ℕ
  | .zero | .one => ∅
  | .plus a b => a.uses ∪ b.uses
  | .times j a => insert j a.uses

/-- An inner walk never traverses the same control tape as an enclosing walk. -/
private def Address.regular : Address → Prop
  | .zero | .one => True
  | .plus a b => a.regular ∧ b.regular
  | .times j a => j ∉ a.uses ∧ a.regular

private def Address.walk (t : Head) (d : RationalTape.Dir) : Address → Cmd
  | .zero => op (.setFlag false)
  | .one => .seq (t.motion d).code (op (.setFlag false))
  | .plus a b => .seq (a.walk t d) (b.walk t d)
  | .times j a => .seq (op (.bitRead j))
      (.seq (.loop (.seq (a.walk t d) (moveRead j .left))) (restore j))

private def Address.ticks (regs : ℕ → ℕ) : Address → ℕ
  | .zero => 1
  | .one => 3
  | .plus a b => 1+a.ticks regs+b.ticks regs
  | .times j a => 15 + regs j * (a.ticks regs + 10)

private theorem unary_atPos (s : Store) {r k : ℕ} (h : Unary s r k) {t : Head}
    (ht : Head.bit r ≠ t) (p : ℕ) : Unary (t.atPos s p) r k :=
  ⟨(cell_atPos t s p r).trans h.1, (pos_other ht s p).trans h.2⟩

private theorem addr_run (f : ValueFunction n) (B : ℕ) (r : ℕ → ℕ) (t : Head)
    (d : RationalTape.Dir) (a : Address) (ha : a.regular) (sep : ∀ j ∈ a.uses, Head.bit j ≠ t)
    (s : Store) (hs : ∀ j ∈ a.uses, Unary s j (r j)) :
    Run f B ⟨a.ticks r,0,0⟩ (a.walk t d) s
      (withFlag (t.atPos s (shift d (t.pos s) (a.val r))) false) := by
  induction a generalizing s with
  | zero =>
    have h := setFlag (f:=f) (B:=B) s false
    cases d <;> simpa [Address.ticks,Address.walk,Address.val,shift,atPos_self] using h
  | one =>
    have h := (t.motion d).run f B s (by cases t <;> trivial)
    rw [motion_out] at h
    have hc : (t.motion d).cost n = singleCost := by cases t <;> rfl
    rw [hc] at h
    exact h.seq (setFlag _ false)
  | plus a b ia ib =>
    have suba (j) (h : j ∈ a.uses) : j ∈ (a.plus b).uses := Finset.mem_union_left _ h
    have subb (j) (h : j ∈ b.uses) : j ∈ (a.plus b).uses := Finset.mem_union_right _ h
    have ra := ia ha.1 (fun j h ↦ sep j (suba _ h)) s (fun j h ↦ hs j (suba _ h))
    let p := shift d (t.pos s) (a.val r)
    have rb := ib ha.2 (fun j h ↦ sep j (subb _ h)) (withFlag (t.atPos s p) false) (fun j h ↦
      unary_atPos s (hs j (subb _ h)) (sep j (subb _ h)) p)
    simpa only [p,pos_flag,pos_set,atPos_flag,atPos_twice,flag_twice,shift_add,Address.val,Address.walk,Address.ticks,Cost.join,Nat.zero_add]
      using ra.seq rb
  | times j a ih =>
    let b := Head.bit j
    have hj : j ∈ (Address.times j a).uses := Finset.mem_insert_self ..
    have suba (i) (h : i ∈ a.uses) : i ∈ (Address.times j a).uses := Finset.mem_insert_of_mem h
    have sep' (i) (h : i ∈ a.uses) := sep i (suba i h)
    have hjt : b ≠ t := sep j hj
    let k := r j
    let v := a.val r
    let data (i : ℕ) := t.atPos s (shift d (t.pos s) (i*v))
    let st (i : ℕ) := withFlag (b.atPos (data i) (k-i)) (decide (i<k))
    have hg := hs j hj
    have data0 : data 0 = s := by cases d <;> simp [data,shift,atPos_self]
    have st0 : st 0 = withFlag s (s.bit j).read := by
      simp only [st,data0,Nat.sub_zero]
      rw [show k = b.pos s from hg.2.symm,atPos_self]
      congr 1
      simp [RationalTape.Tape.read,hg.1,hg.2,ncell,b,Head.pos]
    have body (i : ℕ) (hi : i < k) : Run f B ⟨a.ticks r+4,0,0⟩
        (.seq (a.walk t d) (moveRead j .left)) (st i) (st (i+1)) := by
      have pre (l) (hl : l ∈ a.uses) : Unary (st i) l (r l) := by
        have neq : Head.bit l ≠ b := by
          intro he; have hl' : l=j := Head.bit.inj he; exact ha.1 (hl' ▸ hl)
        exact unary_atPos _ (unary_atPos _ (hs l (suba l hl)) (sep' l hl) _) neq _
      have hwalk := ih ha.2 sep' _ pre
      have hd : t.pos (st i) = shift d (t.pos s) (i*v) := by
        simp only [st,pos_flag,pos_other (Ne.symm hjt),data,pos_set]
      have post : withFlag (t.atPos (st i) (shift d (t.pos (st i)) v)) false =
          withFlag (b.atPos (data (i+1)) (k-i)) false := by
        rw [hd,shift_add]
        simp only [st,atPos_flag,atPos_swap (Ne.symm hjt),data,atPos_twice,flag_twice,
          Nat.add_mul,one_mul]
      rw [show a.val r = v by rfl,post] at hwalk
      let p := withFlag (b.atPos (data (i+1)) (k-i)) false
      have hh := moveRead_run f B p j .left
      have hp : b.pos p = k-i := by simp [p,pos_flag,pos_set]
      have hcell : (p.bit j).cell = ncell k := (cell_atPos b _ _ _).trans
        ((cell_atPos t _ _ _).trans hg.1)
      have e : shift RationalTape.Dir.left (k-i) 1 = k-(i+1) := by simp [shift,Nat.sub_sub]
      have hb : ncell k (k-(i+1)) = decide (i+1<k) := by
        simp [ncell,Nat.sub_le]
      simp only [show Head.bit j = b by rfl,hp,e,hcell,hb,p,atPos_flag,atPos_twice,flag_twice] at hh
      exact (hwalk.seq hh).mono (by simp [Cost.join]; omega) le_rfl le_rfl
    have hloop := countedLoop (f:=f) (B:=B) (body:=.seq (a.walk t d) (moveRead j .left))
      ⟨a.ticks r+4,0,0⟩ k st (fun _ _ ↦ rfl) body 0 (Nat.zero_le _)
    have hc : ((st k).bit j).cell = ncell k := (cell_atPos b _ _ _).trans
      ((cell_atPos t _ _ _).trans hg.1)
    have hp : ((st k).bit j).pos = 0 := by
      change b.pos _ = 0; simp [st,pos_flag,pos_set]
    have rr := restore_run f B (st k) hc hp
    have hpos : b.pos (data k) = k := (pos_other hjt ..).trans hg.2
    have hend : withFlag (b.atPos (st k) k) false = withFlag (data k) false := by
      simp only [st,atPos_flag,atPos_twice,flag_twice]
      have he := atPos_self b (data k)
      rw [hpos] at he
      rw [he]
    rw [show Head.bit j = b by rfl,hend] at rr
    have start := bread (f:=f) (B:=B) s j
    rw [← st0] at start
    exact (start.seq (hloop.seq rr)).mono (by
      simp [Cost.join,singleCost,loopFee,Address.ticks,k]; nlinarith) le_rfl le_rfl

/-- Rat files have arbitrary rows indexed by a computed address. Bit files 0
and 1 are the public dimension and request mask. The remaining bit files hold
unary address registers. -/
private structure Files where
  rat : ℕ → ℕ → ℚ
  mask : ℕ → Bool
  index : ℕ → ℕ
  flag : Bool := false
  tags : List Bool := []

private def Files.pack (m : Files) (n : ℕ) : Store where
  rat j := ⟨0,m.rat j⟩
  bit j := match j with
    | 0 => ⟨0,fun x ↦ decide (x<n)⟩
    | 1 => ⟨0,m.mask⟩
    | k+2 => ⟨m.index k,ncell (m.index k)⟩
  flag := m.flag
  queryRev := []
  tagRev := m.tags
  outputRev := []

private def Files.put (m : Files) (j a : ℕ) (q : ℚ) :=
  {m with rat := Function.update m.rat j (Function.update (m.rat j) a q)}

private def Files.ctrl (m : Files) (j : ℕ) := m.index (j-2)

private theorem pack_unary (m : Files) (n : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    Unary (m.pack n) j (m.ctrl j) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]; exact ⟨by simp [Files.ctrl,Files.pack],by simp [Files.ctrl,Files.pack]⟩

private def packFlag (m : Files) (b : Bool) := {m with flag := b}

private theorem packed_flag (m : Files) (b : Bool) :
    withFlag (m.pack n) b = (packFlag m b).pack n := rfl

private def Address.valid (a : Address) := a.regular ∧ ∀ j ∈ a.uses, 2 ≤ j

private def transfer (load : Bool) (file reg : ℕ) (a : Address) : Cmd :=
  .seq (a.walk (.rat file) .right)
    (.seq (op (if load then .copy reg file else .copy file reg)) (a.walk (.rat file) .left))

private theorem read_pos_rat (s : Store) (j p : ℕ) :
    rread ((Head.rat j).atPos s p) j = (s.rat j).cell p := by
  simp [rread,Head.atPos,ratSet,RationalTape.Tape.read]

private theorem read_pos_other (s : Store) {j k : ℕ} (h : k ≠ j) (p : ℕ) :
    rread ((Head.rat j).atPos s p) k = rread s k := by
  simp [rread,Head.atPos,ratSet,h]

private theorem put_at_other (s : Store) {j k : ℕ} (h : k ≠ j) (p : ℕ) (q : ℚ) :
    ((Head.rat j).atPos s p).putRat k q = (Head.rat j).atPos (s.putRat k q) p := by
  simp [Head.atPos,ratSet,RationalTape.Store.putRat,h,Ne.symm h]
  exact Function.update_comm (Ne.symm h) ..

private def putCell (s : Store) (j p : ℕ) (q : ℚ) :=
  ratSet s j {s.rat j with cell := Function.update (s.rat j).cell p q}

private theorem put_at_same (s : Store) (j p : ℕ) (q : ℚ) :
    ((Head.rat j).atPos s p).putRat j q = (Head.rat j).atPos (putCell s j p q) p := by
  simp [Head.atPos,ratSet,RationalTape.Store.putRat,RationalTape.Tape.write,putCell]

private theorem pack_put (m : Files) (j p : ℕ) (q : ℚ) :
    putCell (m.pack n) j p q = (m.put j p q).pack n := by
  refine store_ext (fun k ↦ ?_) (fun _ ↦ rfl) rfl rfl rfl rfl
  by_cases h : k=j <;> simp [Files.pack,Files.put,putCell,ratSet,h]

private theorem pack_reg (m : Files) (j : ℕ) (q : ℚ) :
    (m.pack n).putRat j q = (m.put j 0 q).pack n := pack_put ..

private def Files.afterTransfer (m : Files) (load : Bool) (file reg addr : ℕ) :=
  packFlag (if load then m.put reg 0 (m.rat file addr) else m.put file addr (m.rat reg 0)) false

private theorem transfer_run (f : ValueFunction n) (B : ℕ) {a : Address} (ha : a.valid)
    (m : Files) (load : Bool) {file reg : ℕ} (hne : reg ≠ file)
    (hfit : RationalTape.ratSize (if load then m.rat file (a.val m.ctrl) else m.rat reg 0) ≤ B) :
    Run f B ⟨2*a.ticks m.ctrl+3,0,0⟩ (transfer load file reg a) (m.pack n)
      ((m.afterTransfer load file reg (a.val m.ctrl)).pack n) := by
  let T := Head.rat file
  let v := a.val m.ctrl
  have sep (j) (_ : j ∈ a.uses) : Head.bit j ≠ T := by intro e; contradiction
  have pre (j) (hj : j ∈ a.uses) := pack_unary m n (ha.2 j hj)
  have right := addr_run f B m.ctrl T .right a ha.1 sep _ pre
  let front := withFlag (T.atPos (m.pack n) v) false
  rw [show T.pos (m.pack n) = 0 by rfl,show shift .right 0 (a.val m.ctrl) = v by simp [shift,v]] at right
  change Run _ _ _ _ _ front at right
  let m' := if load then m.put reg 0 (m.rat file v) else m.put file v (m.rat reg 0)
  let back := withFlag (T.atPos (m'.pack n) v) false
  have cp : Run f B singleCost (op (if load then .copy reg file else .copy file reg)) front back := by
    cases load with
    | true =>
      have hh : rread front file = m.rat file v := read_pos_rat ..
      have hc := copy (f:=f) (B:=B) front reg file (hh ▸ hfit)
      rw [hh] at hc
      change Run _ _ _ _ _ (withFlag (((T.atPos (m.pack n) v)).putRat reg _) false) at hc
      simpa [T,back,m',put_at_other _ hne,pack_reg] using hc
    | false =>
      have hh : rread front reg = m.rat reg 0 := read_pos_other _ hne _
      have hc := copy (f:=f) (B:=B) front file reg (hh ▸ hfit)
      rw [hh] at hc
      change Run _ _ _ _ _ (withFlag (((T.atPos (m.pack n) v)).putRat file _) false) at hc
      simpa [T,back,m',put_at_same,pack_put] using hc
  have after (j) (hj : j ∈ a.uses) : Unary back j (m.ctrl j) := by
    cases load <;> exact unary_atPos _ (pack_unary _ n (ha.2 j hj)) (sep j hj) v
  have endwalk := addr_run f B m.ctrl T .left a ha.1 sep back after
  have hp : T.pos back = v := by simp [back,pos_flag,pos_set]
  have hback : T.atPos back 0 = withFlag (m'.pack n) false := by
    simp only [back,atPos_flag,atPos_twice]
    exact congrArg (fun z ↦ withFlag z false) (atPos_self T (m'.pack n))
  rw [show a.val m.ctrl = v by rfl,hp,show shift .left v v = 0 by simp [shift],hback,
    flag_twice,packed_flag] at endwalk
  exact (right.seq (cp.seq endwalk)).mono (by simp [Cost.join,singleCost]; omega) le_rfl le_rfl

private def maskCode (a : Address) (b : Bool) : Cmd :=
  .seq (a.walk (.bit 1) .right)
    (.seq (block [.flag b,.bwrite 1]) (a.walk (.bit 1) .left))

private def Files.setMask (m : Files) (p : ℕ) (b : Bool) :=
  {m with mask := Function.update m.mask p b, flag := false}

private theorem mask_run (f : ValueFunction n) (B : ℕ) (m : Files) {a : Address} (ha : a.valid)
    (b : Bool) : Run f B ⟨2*a.ticks m.ctrl+7,0,0⟩ (maskCode a b) (m.pack n)
      ((m.setMask (a.val m.ctrl) b).pack n) := by
  let t := Head.bit 1
  let v := a.val m.ctrl
  let m' := m.setMask v b
  have sep (j) (hj : j ∈ a.uses) : Head.bit j ≠ t := by
    have := ha.2 j hj; intro e; have := Head.bit.inj e; omega
  have r := addr_run f B m.ctrl t .right a ha.1 sep (m.pack n) (fun j hj ↦ pack_unary m n (ha.2 j hj))
  rw [show t.pos (m.pack n) = 0 by rfl,show shift .right 0 (a.val m.ctrl) = v by simp [shift,v]] at r
  let s := withFlag (t.atPos (m.pack n) v) false
  have mid := block_run f B [.flag b,.bwrite 1] s (by trivial)
  have he : result f s [.flag b,.bwrite 1] = withFlag (t.atPos (m'.pack n) v) b := by
    refine store_ext (fun _ ↦ rfl) (fun j ↦ ?_) rfl rfl rfl rfl
    rcases j with _|_|j <;> simp [s,t,m',result,Action.out,Head.atPos,writeBit,withFlag,
      bitSet,Files.pack,Files.setMask,RationalTape.Tape.write]
  rw [he] at mid
  have l := addr_run f B m.ctrl t .left a ha.1 sep (withFlag (t.atPos (m'.pack n) v) b)
    (fun j hj ↦ unary_atPos _ (pack_unary m' n (ha.2 j hj)) (sep _ hj) v)
  have hp : t.atPos (m'.pack n) 0 = m'.pack n := atPos_self t (m'.pack n)
  simp only [pos_flag,pos_set,show a.val m.ctrl = v from rfl,shift,Nat.sub_self,
    atPos_flag,atPos_twice,flag_twice,hp] at l
  exact (r.seq (mid.seq l)).mono (by simp [Cost.join,charges,Action.cost,singleCost]; omega) le_rfl le_rfl

private def unaryStore (s : Store) (j k : ℕ) := bitSet s j ⟨k,ncell k⟩

private theorem unaryStore_twice (s : Store) (j k l : ℕ) :
    unaryStore (unaryStore s j k) j l = unaryStore s j l := by
  simp [unaryStore,bitSet,Function.update_self]

private theorem store_unary_self {s : Store} {j k : ℕ} (h : Unary s j k) :
    unaryStore s j k = s := by
  have h' : (⟨k,ncell k⟩ : RationalTape.Tape Bool) = s.bit j := tape_ext h.2.symm (congrFun h.1.symm)
  simp [unaryStore,bitSet,h']

private def indexUp (j : ℕ) : List Action := [.bmove j .right, .flag true, .bwrite j]

private theorem up_run (f : ValueFunction n) (B : ℕ) (s : Store) {j k : ℕ} (h : Unary s j k) :
    Run f B ⟨7,0,0⟩ (block (indexUp j)) s (withFlag (unaryStore s j (k+1)) true) := by
  have run := block_run f B (indexUp j) s (by trivial)
  have he : result f s (indexUp j) = withFlag (unaryStore s j (k+1)) true := by
    refine store_ext (fun _ ↦ rfl) (fun l ↦ ?_) rfl rfl rfl rfl
    by_cases hl : l=j
    · subst l
      apply tape_ext
      · simp [indexUp,result,Action.out,withFlag,writeBit,moveBit,unaryStore,bitSet,RationalTape.Tape.write,
          RationalTape.Tape.move,h.2]
      · intro q
        by_cases he : q=k+1 <;>
          simp [indexUp,result,Action.out,withFlag,writeBit,moveBit,unaryStore,bitSet,RationalTape.Tape.write,
            RationalTape.Tape.move,h.1,h.2,ncell,he] <;>
              simp [show q ≤ k+1 ↔ q ≤ k by omega]
    · simp [indexUp,result,Action.out,withFlag,writeBit,moveBit,unaryStore,bitSet,hl]
  rwa [he] at run

private def indexDown (j : ℕ) : List Action := [.flag false,.bwrite j,.bmove j .left,.bread j]

private theorem down_run (f : ValueFunction n) (B : ℕ) (s : Store) {j k : ℕ} (h : Unary s j (k+1)) :
    Run f B ⟨9,0,0⟩ (block (indexDown j)) s (withFlag (unaryStore s j k) (decide (0<k))) := by
  have run := block_run f B (indexDown j) s (by trivial)
  have he : result f s (indexDown j) = withFlag (unaryStore s j k) (decide (0<k)) := by
    refine store_ext (fun _ ↦ rfl) (fun l ↦ ?_) ?_ rfl rfl rfl
    · by_cases hl : l=j
      · subst l
        apply tape_ext
        · simp [indexDown,result,Action.out,withFlag,writeBit,moveBit,unaryStore,bitSet,RationalTape.Tape.write,
            RationalTape.Tape.move,h.2]
        · intro q
          by_cases he : q=k+1 <;>
            simp [indexDown,result,Action.out,withFlag,writeBit,moveBit,unaryStore,bitSet,RationalTape.Tape.write,
              RationalTape.Tape.move,h.1,h.2,ncell,he] <;>
              simp [show q ≤ k+1 ↔ q ≤ k by omega]
      · simp [indexDown,result,Action.out,withFlag,writeBit,moveBit,unaryStore,bitSet,hl]
    · simp [indexDown,result,Action.out,withFlag,writeBit,moveBit,bitSet,RationalTape.Tape.write,RationalTape.Tape.read,
        RationalTape.Tape.move,h.1,h.2,ncell]
  rwa [he] at run

private def indexClear (j : ℕ) : Cmd := .seq (op (.bitRead j)) (.loop (block (indexDown j)))

private theorem clear_run (f : ValueFunction n) (B : ℕ) (s : Store) {j k : ℕ} (h : Unary s j k) :
    Run f B ⟨10*k+3,0,0⟩ (indexClear j) s (withFlag (unaryStore s j 0) false) := by
  let st (i : ℕ) := withFlag (unaryStore s j (k-i)) (decide (i<k))
  have h0 : st 0 = withFlag s (s.bit j).read := by
    simp [st,store_unary_self h,RationalTape.Tape.read,h.1,h.2,ncell]
  have hd (i : ℕ) (hi : i < k) : Run f B ⟨9,0,0⟩ (block (indexDown j)) (st i) (st (i+1)) := by
    have he : k-i = k-(i+1)+1 := by omega
    have hs : Unary (st i) j (k-(i+1)+1) := by simp [st,Unary,withFlag,unaryStore,bitSet,he]
    have hh := down_run f B (st i) hs
    have hb : (0<k-(i+1)) = (i+1<k) := propext (by omega)
    simpa only [st,show ∀ s k b, unaryStore (withFlag s b) j k = withFlag (unaryStore s j k) b
      from fun _ _ _ ↦ rfl,unaryStore_twice,flag_twice,hb] using hh
  have l := countedLoop (f:=f) (B:=B) (body:=block (indexDown j)) ⟨9,0,0⟩ k st
    (fun _ _ ↦ rfl) hd 0 (Nat.zero_le _)
  have rb := bread (f:=f) (B:=B) s j
  rw [← h0] at rb
  have hz : st k = withFlag (unaryStore s j 0) false := by simp [st]
  rw [hz] at l
  exact (rb.seq l).mono (by simp [singleCost,Cost.join,loopFee]; omega) le_rfl le_rfl

private def Files.setIdx (m : Files) (j k : ℕ) (b : Bool) :=
  {m with index := Function.update m.index j k, flag := b}

private theorem pack_setIdx (m : Files) (j k : ℕ) (b : Bool) :
    withFlag (unaryStore (m.pack n) (j+2) k) b = (m.setIdx j k b).pack n := by
  refine store_ext (fun _ ↦ rfl) (fun u ↦ ?_) rfl rfl rfl rfl
  rcases u with _|_|u
  · rfl
  · rfl
  · by_cases h : u=j <;> simp [Files.setIdx,Files.pack,unaryStore,withFlag,bitSet,h]

private theorem increment_index (f : ValueFunction n) (B : ℕ) (m : Files) (j) :
    Run f B ⟨7,0,0⟩ (block (indexUp (j+2))) (m.pack n) ((m.setIdx j (m.index j+1) true).pack n) := by
  have h : Unary (m.pack n) (j+2) (m.index j) := ⟨rfl,rfl⟩
  simpa only [pack_setIdx] using up_run f B (m.pack n) h

private theorem clear_index (f : ValueFunction n) (B : ℕ) (m : Files) (j) :
    Run f B ⟨10*m.index j+3,0,0⟩ (indexClear (j+2)) (m.pack n) ((m.setIdx j 0 false).pack n) := by
  have h : Unary (m.pack n) (j+2) (m.index j) := ⟨rfl,rfl⟩
  simpa only [pack_setIdx] using clear_run f B (m.pack n) h

/-- Indexed instructions run between stores with all data heads at zero. The
separate guards expose exactly the written rational and any divisor obligation. -/
private inductive Inst where
  | lit (dst : ℕ) (v : RationalTape.Literal)
  | copy (dst src : ℕ)
  | field (m : RationalTape.FieldOp) (dst x y : ℕ)
  | test (c : RationalTape.Test) (x y : ℕ)
  | transfer (load : Bool) (file reg : ℕ) (addr : Address)
  | mask (addr : Address) (b : Bool)
  | indexUp (j : ℕ)
  | indexClear (j : ℕ)
  | flag (b : Bool)
  | tag
  | value

private def Inst.code : Inst → Cmd
  | .lit j v => op (.literal j v)
  | .copy j k => op (.copy j k)
  | .field m j k l => op (.field m j k l)
  | .test c x y => op (.compare c x y)
  | .transfer b j k a => Tape.transfer b j k a
  | .mask a b => maskCode a b
  | .indexUp j => block (Tape.indexUp (j+2))
  | .indexClear j => Tape.indexClear (j+2)
  | .flag b => op (.setFlag b)
  | .tag => op .emitTag
  | .value => .hole 0

private def Files.query (m : Files) (n : ℕ) := Finset.univ.filter fun v : Fin n ↦ m.mask v.val

private def Inst.eval (f : ValueFunction n) (m : Files) : Inst → Files
  | .lit j v => m.put j 0 v.value
  | .copy j k => m.put j 0 (m.rat k 0)
  | .field h j k l => m.put j 0 (h.value (m.rat k 0) (m.rat l 0))
  | .test c x y => packFlag m (c.value (m.rat x 0) (m.rat y 0))
  | .transfer b j k a => m.afterTransfer b j k (a.val m.ctrl)
  | .mask a b => m.setMask (a.val m.ctrl) b
  | .indexUp j => m.setIdx j (m.index j+1) true
  | .indexClear j => m.setIdx j 0 false
  | .flag b => packFlag m b
  | .tag => {m with tags := m.flag::m.tags}
  | .value => m.put 0 0 (f (m.query n))

private def Inst.safe (f : ValueFunction n) (B : ℕ) (m : Files) : Inst → Prop
  | .lit _ v => RationalTape.ratSize v.value ≤ B
  | .copy _ k => RationalTape.ratSize (m.rat k 0) ≤ B
  | .field h _ k l => (h = .div → m.rat l 0 ≠ 0) ∧ RationalTape.ratSize (h.value (m.rat k 0) (m.rat l 0)) ≤ B
  | .transfer b j k a => a.valid ∧ k ≠ j ∧
      RationalTape.ratSize (if b then m.rat j (a.val m.ctrl) else m.rat k 0) ≤ B
  | .mask a _ => a.valid
  | .value => RationalTape.ratSize (f (m.query n)) ≤ B
  | _ => True

private def Inst.cost (m : Files) (n : ℕ) : Inst → Cost
  | .field .. | .test .. => ⟨1,1,0⟩
  | .value => ⟨n+3,0,1⟩
  | .transfer _ _ _ a => ⟨2*a.ticks m.ctrl+3,0,0⟩
  | .mask a _ => ⟨2*a.ticks m.ctrl+7,0,0⟩
  | .indexUp _ => ⟨7,0,0⟩
  | .indexClear j => ⟨10*m.index j+3,0,0⟩
  | _ => singleCost

private theorem Inst.run (f : ValueFunction n) (B : ℕ) (m : Files) (a : Inst) (h : a.safe f B m) :
    Run f B (a.cost m n) a.code (m.pack n) ((a.eval f m).pack n) := by
  cases a with
  | lit j v => simpa only [Inst.eval,Inst.cost,Inst.code,pack_reg] using Tape.lit (f:=f) (B:=B) (m.pack n) j v h
  | copy j k =>
    have hc := Tape.copy (f:=f) (B:=B) (m.pack n) j k h
    rwa [pack_reg] at hc
  | field x j k l =>
    have hc := Tape.field (f:=f) (B:=B) (m.pack n) j k l x h.1 h.2
    rwa [pack_reg] at hc
  | test c x y => exact Tape.test ..
  | transfer b j k a => exact transfer_run f B h.1 m b h.2.1 h.2.2
  | mask a b => exact mask_run f B m h b
  | indexUp j => exact increment_index f B m j
  | indexClear j => exact clear_index f B m j
  | flag b => exact setFlag ..
  | tag => exact Tape.tag ..
  | value =>
    have hv := Tape.value (f:=f) (B:=B) (m.pack n) h
    unfold reply at hv
    rwa [pack_reg] at hv

/-- Sequencing and tests retain their primitive clocks. Loop specifications
can be discharged by an invariant over loop index and logical files. -/
private inductive Script where
  | skip
  | atom (a : Inst)
  | seq (p q : Script)
  | branch (yes no : Script)
  | loop (body : Script)

private def Script.code : Script → Cmd
  | .skip => .skip
  | .atom a => a.code
  | .seq p q => .seq p.code q.code
  | .branch p q => .branch p.code q.code
  | .loop p => .loop p.code

private def Model (f : ValueFunction n) (B : ℕ) (c : Cost) (p : Script) (m z : Files) :=
  Run f B c p.code (m.pack n) (z.pack n)

private theorem Model.skip (f : ValueFunction n) (B : ℕ) (m : Files) :
    Model f B singleCost .skip m m := block_run _ _ [] _ trivial

private theorem Model.atom {f : ValueFunction n} {B : ℕ} (m : Files) (a : Inst)
    (h : a.safe f B m) : Model f B (a.cost m n) (.atom a) m (a.eval f m) := a.run f B m h

private theorem Model.seq {f : ValueFunction n} {B c d p q m u z}
    (h : Model f B c p m u) (g : Model f B d q u z) : Model f B (c.join d) (.seq p q) m z :=
  Run.seq h g

private theorem Model.branch {f : ValueFunction n} {B c p q m z}
    (h : Model f B c (if m.flag then p else q) m z) : Model f B c.tick (.branch p q) m z := by
  apply Run.branch
  change Run _ _ _ (if m.flag then p.code else q.code) _ _
  cases b : m.flag <;> simpa only [Model,b,Bool.false_eq_true,↓reduceIte] using h

private theorem Model.loop {f : ValueFunction n} {B c p} (N : ℕ) (s : ℕ → Files)
    (flag : ∀ i ≤ N, (s i).flag = decide (i<N))
    (body : ∀ i < N, Model f B c p (s i) (s (i+1))) :
    Model f B (loopFee c N) (.loop p) (s 0) (s N) := by
  simpa only [Model,Script.code,Nat.sub_zero] using countedLoop c N (fun i ↦ (s i).pack n) flag body 0 (Nat.zero_le _)

private theorem Model.mono {f : ValueFunction n} {B c d p m z} (h : Model f B c p m z)
    (ht : c.steps ≤ d.steps) (ha : c.arith ≤ d.arith) (he : c.calls ≤ d.calls) :
    Model f B d p m z := Run.mono h ht ha he

private def batch : List Inst → Script
  | [] => .skip
  | a::as => .seq (.atom a) (batch as)

private def batchEval (f : ValueFunction n) (m : Files) (as : List Inst) :=
  as.foldl (fun z a ↦ a.eval f z) m

private def batchCost (f : ValueFunction n) (m : Files) : List Inst → Cost
  | [] => singleCost
  | a::as => (a.cost m n).join (batchCost f (a.eval f m) as)

private def batchSafe (f : ValueFunction n) (B : ℕ) (m : Files) : List Inst → Prop
  | [] => True
  | a::as => a.safe f B m ∧ batchSafe f B (a.eval f m) as

private theorem batch_run (f : ValueFunction n) (B : ℕ) (as : List Inst) (m : Files)
    (h : batchSafe f B m as) : Model f B (batchCost f m as) (batch as) m (batchEval f m as) := by
  induction as generalizing m with
  | nil => exact Model.skip ..
  | cons a as ih => exact (Model.atom m a h.1).seq (ih _ h.2)

/-! Scalar expressions compile to fresh registers above the algorithm's files.
Every temporary register is cleared before control returns to the caller. -/

@[simp] private theorem put_here (m : Files) (j i : ℕ) (q : ℚ) : (m.put j i q).rat j i = q := by
  simp [Files.put]

private theorem put_other (m : Files) {k j : ℕ} (h : k ≠ j) (i : ℕ) (q : ℚ) :
    (m.put j i q).rat k = m.rat k := by simp [Files.put,h]

private theorem put_swap (m : Files) {i j : ℕ} (h : i ≠ j) (a b : ℕ) (x y : ℚ) :
    (m.put i a x).put j b y = (m.put j b y).put i a x := by
  simp [Files.put,h,Ne.symm h]
  exact Function.update_comm h ..

private theorem put_twice (m : Files) (j i : ℕ) (q r : ℚ) :
    (m.put j i q).put j i r = m.put j i r := by simp [Files.put]

private theorem put_ident (m : Files) (j i : ℕ) : m.put j i (m.rat j i) = m := by
  simp [Files.put,Function.update_eq_self]

private theorem flag_put (m : Files) (j i : ℕ) (v : ℚ) (b : Bool) :
    (packFlag m b).put j i v = packFlag (m.put j i v) b := rfl

private theorem flag_flag (m : Files) (a b : Bool) : packFlag (packFlag m a) b = packFlag m b := rfl

private def Free (m : Files) (lo : ℕ) := ∀ j ≥ lo, m.rat j 0 = 0

private theorem Free.write {m : Files} {lo : ℕ} (h : Free m lo) (q) :
    Free (packFlag (m.put lo 0 q) false) (lo+1) := by
  intro j hj
  change (m.put lo 0 q).rat j 0 = 0
  rw [put_other _ (by omega : j ≠ lo)]
  exact h _ (by omega)

private inductive Expr where
  | lit (v : RationalTape.Literal)
  | read (file : ℕ) (addr : Address)
  | field (op : RationalTape.FieldOp) (a b : Expr)

private def Expr.value (m : Files) : Expr → ℚ
  | .lit v => v.value
  | .read j a => m.rat j (a.val m.ctrl)
  | .field op a b => op.value (a.value m) (b.value m)

private def Expr.valid (lo : ℕ) : Expr → Prop
  | .lit _ => True
  | .read j a => j < lo ∧ a.valid
  | .field _ a b => a.valid lo ∧ b.valid lo

private def Expr.safe (B : ℕ) (m : Files) : Expr → Prop
  | .lit v => RationalTape.ratSize v.value ≤ B
  | .read j a => RationalTape.ratSize (m.rat j (a.val m.ctrl)) ≤ B
  | .field op a b => a.safe B m ∧ b.safe B m ∧ (op = .div → b.value m ≠ 0) ∧
      RationalTape.ratSize (op.value (a.value m) (b.value m)) ≤ B

private theorem Expr.valid_mono {lo hi : ℕ} (lh : lo ≤ hi) (e : Expr) (hv : e.valid lo) : e.valid hi := by
  induction e with
  | lit => trivial
  | read => exact ⟨hv.1.trans_le lh,hv.2⟩
  | field _ _ _ ia ib => exact ⟨ia hv.1,ib hv.2⟩

private theorem Expr.insensitive {m z : Files} {lo : ℕ} (hi : m.index = z.index)
    (hm : ∀ j < lo, m.rat j = z.rat j) (B : ℕ) (e : Expr) (he : e.valid lo) :
    e.value m = e.value z ∧ (e.safe B m ↔ e.safe B z) := by
  induction e with
  | lit => exact ⟨rfl,Iff.rfl⟩
  | read j a => simp only [Expr.value,Expr.safe,hm j he.1,show m.ctrl = z.ctrl by funext j; exact congrFun hi _,
      and_self]
  | field o a b ia ib =>
    obtain ⟨va,sa⟩ := ia he.1
    obtain ⟨vb,sb⟩ := ib he.2
    simp only [Expr.value,Expr.safe,va,vb,sa,sb,and_self]

private def Expr.compile (lo : ℕ) : Expr → Script
  | .lit v => .seq (.atom (.lit lo v)) (.atom (.flag false))
  | .read j a => .atom (.transfer true j lo a)
  | .field op a b => .seq (a.compile lo) (.seq (b.compile (lo+1))
      (.seq (.atom (.field op lo lo (lo+1))) (.atom (.lit (lo+1) .zero))))

private def Expr.cost (r : ℕ→ℕ) : Expr → Cost
  | .lit _ => ⟨3,0,0⟩
  | .read _ a => ⟨2*a.ticks r+3,0,0⟩
  | .field _ a b => (a.cost r).join ((b.cost r).join ⟨3,1,0⟩)

private theorem Expr.run (f : ValueFunction n) {B : ℕ} (hzero : 2 ≤ B) (e : Expr) (m : Files) (lo : ℕ)
    (he : e.valid lo) (hs : e.safe B m) (fr : Free m lo) :
    Model f B (e.cost m.ctrl) (e.compile lo) m (packFlag (m.put lo 0 (e.value m)) false) := by
  induction e generalizing m lo with
  | lit v => exact (Model.atom m (.lit lo v) hs).seq (Model.atom _ (.flag false) trivial)
  | read j a =>
    exact Model.atom m (.transfer true j lo a) ⟨he.2,Ne.symm he.1.ne,hs⟩
  | field op a b ia ib =>
    let x := a.value m
    let y := b.value m
    let m₁ := packFlag (m.put lo 0 x) false
    have ra := ia m lo he.1 hs.1 fr
    have front (j) (h : j < lo) : m₁.rat j = m.rat j := put_other _ h.ne ..
    obtain ⟨vy,sy⟩ := b.insensitive (m:=m₁) (z:=m) rfl front B he.2
    have rb := ib m₁ (lo+1) (b.valid_mono (Nat.le_succ _) he.2) (sy.mpr hs.2.1) (fr.write x)
    rw [vy] at rb
    let m₂ := packFlag (m₁.put (lo+1) 0 y) false
    have r₁ : m₂.rat lo 0 = x := by
      change (m₁.put (lo+1) 0 y).rat lo 0 = _
      rw [put_other _ (by omega : lo ≠ lo+1)]
      exact put_here ..
    have r₂ : m₂.rat (lo+1) 0 = y := put_here ..
    have safe : (Inst.field op lo lo (lo+1)).safe f B m₂ := by
      simpa only [Inst.safe,r₁,r₂] using hs.2.2
    have rf := Model.atom m₂ (.field op lo lo (lo+1)) safe
    let v := op.value x y
    change Model _ _ ⟨1,1,0⟩ _ _ (m₂.put lo 0 (op.value (m₂.rat lo 0) (m₂.rat (lo+1) 0))) at rf
    rw [r₁,r₂] at rf
    have rz := Model.atom (f:=f) (m₂.put lo 0 v) (.lit (lo+1) .zero) (by exact hzero)
    have finish : ((m₂.put lo 0 v).put (lo+1) 0 0) = packFlag (m.put lo 0 v) false := by
      simp only [m₂,m₁,flag_put,flag_flag]
      rw [put_swap _ (by omega : lo+1 ≠ lo) 0 0 y v,put_twice,put_twice]
      have c : (m.put lo 0 v).rat (lo+1) 0 = 0 := by
        rw [put_other _ (by omega : lo+1 ≠ lo)]; exact fr _ (by omega)
      have same := put_ident (m.put lo 0 v) (lo+1) 0
      rw [c] at same
      rw [same]
    change Model _ _ singleCost _ _ ((m₂.put lo 0 v).put (lo+1) 0 0) at rz
    rw [finish] at rz
    exact ra.seq (rb.seq (rf.seq rz))

private def assign (tmp dst : ℕ) (a : Address) (e : Expr) : Script :=
  .seq (e.compile tmp) (.seq (.atom (.transfer false dst tmp a)) (.atom (.lit tmp .zero)))

private theorem assign_run (f : ValueFunction n) {B : ℕ} (h0 : 2 ≤ B) (m : Files) {tmp dst : ℕ}
    (hd : dst < tmp) (a : Address) (ha : a.valid) (e : Expr) (he : e.valid tmp)
    (hs : e.safe B m) (hb : RationalTape.ratSize (e.value m) ≤ B) (fr : Free m tmp) :
    Model f B ((e.cost m.ctrl).join ((⟨2*a.ticks m.ctrl+3,0,0⟩ : Cost).join singleCost))
      (assign tmp dst a e) m (packFlag (m.put dst (a.val m.ctrl) (e.value m)) false) := by
  let x := e.value m
  let m₁ := packFlag (m.put tmp 0 x) false
  have r := e.run f h0 m tmp he hs fr
  have hv : m₁.rat tmp 0 = x := put_here ..
  have save := Model.atom (f:=f) (B:=B) m₁ (.transfer false dst tmp a)
    ⟨ha,Ne.symm hd.ne,by simpa only [Bool.false_eq_true,↓reduceIte,hv] using hb⟩
  let v := a.val m.ctrl
  change Model _ _ _ _ _ (packFlag (m₁.put dst v (m₁.rat tmp 0)) false) at save
  rw [hv] at save
  have clear := Model.atom (f:=f) (B:=B) (packFlag (m₁.put dst v x) false) (.lit tmp .zero) h0
  change Model _ _ _ _ _ ((packFlag (m₁.put dst v x) false).put tmp 0 0) at clear
  have clean := put_ident m tmp 0
  rw [fr tmp le_rfl] at clean
  simp only [m₁,flag_put,flag_flag,put_swap _ hd.ne v 0 x 0,put_twice,clean] at clear
  exact r.seq (save.seq clear)

end Tape

namespace Reduction
open Matrix
open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- Unused slots carry identity columns. Real slots carry a column from the
input array, so even after an exchange their bit sizes depend only on that array. -/
private def basisMat (col : J → I → ℚ) (slot : I → Option J) : Matrix I I ℚ :=
  fun u i ↦ match slot i with
    | none => if u=i then 1 else 0
    | some j => col j u

private theorem basis_insert (A : J → I → ℚ) (slot : I → Option J) (p : I) (j : J) :
    basisMat A (Function.update slot p (some j)) = (basisMat A slot).updateCol p (A j) := by
  ext u i
  by_cases he : i=p <;> simp [he,basisMat,Matrix.updateCol_apply]

/-- Apply the elementary row operations for replacing column p by a vector
whose coordinates in the old basis are c. -/
private def inversePivot (T : Matrix I I ℚ) (c : I → ℚ) (p : I) : Matrix I I ℚ :=
  fun i j ↦ if i=p then T p j / c p else T i j - c i * (T p j / c p)

private def transform (c : I → ℚ) (p : I) (x : I → ℚ) (i : I) :=
  if i=p then x p / c p else x i - c i * (x p / c p)

private theorem pivot_times (T : Matrix I I ℚ) (c z : I → ℚ) (p : I) :
    (inversePivot T c p) *ᵥ z = transform c p (T *ᵥ z) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,inversePivot,transform]
  by_cases he : i=p
  · simp only [he,↓reduceIte,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _; ring
  · simp only [he,↓reduceIte,sub_mul,Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; ring

private theorem pivot_inverse {T B : Matrix I I ℚ} (hi : T*B=1) (a : I → ℚ) (p : I)
    (hn : (T *ᵥ a) p ≠ 0) :
    inversePivot T (T *ᵥ a) p * B.updateCol p a = 1 := by
  let c := T *ᵥ a
  ext i j
  let v := fun u ↦ B.updateCol p a u j
  change ((inversePivot T c p) *ᵥ v) i = _
  rw [pivot_times]
  by_cases hj : j=p
  · subst j
    have hv : v = a := by funext u; exact Matrix.updateCol_self
    rw [hv]
    by_cases h : i=p <;> simp [transform,h,Matrix.one_apply,c,hn]
  · have hv : T *ᵥ v = fun u ↦ (1 : Matrix I I ℚ) u j := by
      funext u
      change (∑ k, T u k * B.updateCol p a k j) = _
      simpa only [Matrix.updateCol_ne hj,Matrix.mul_apply] using congrFun (congrFun hi u) j
    rw [hv]
    have hp : p ≠ j := Ne.symm hj
    by_cases h : i=p <;> simp [transform,h,Matrix.one_apply,hp]

private structure Basis (I J : Type*) where
  slot : I → Option J
  inv : Matrix I I ℚ
  weight : I → ℚ

private def Represents (A : J → I → ℚ) (z : I → ℚ) (b : Basis I J) : Prop :=
  b.inv*basisMat A b.slot = 1 ∧ b.weight = b.inv *ᵥ z ∧
    (∀ i, 0 ≤ b.weight i) ∧ ∀ i, b.slot i = none → b.weight i = 0

private def emptyBasis : Basis I J := ⟨fun _ ↦ none,1,0⟩

private theorem empty_rep (A : J → I → ℚ) : Represents A 0 emptyBasis := by
  have e : basisMat A (fun _ ↦ none) = 1 := by ext u i; simp [basisMat,Matrix.one_apply]
  simp [Represents,emptyBasis,e]

private def adjusted (x c : I → ℚ) (τ : ℚ) := fun i ↦ x i + τ*c i

private def absorb (b : Basis I J) (c : I → ℚ) (γ : ℚ) : Basis I J :=
  {b with weight := adjusted b.weight c γ}

private def insertCol (b : Basis I J) (j : J) (c : I → ℚ) (p : I) (τ γ : ℚ) : Basis I J :=
  ⟨Function.update b.slot p (some j), inversePivot b.inv c p,
    Function.update (adjusted b.weight c τ) p (γ-τ)⟩

private theorem coords_add (T : Matrix I I ℚ) (z a : I → ℚ) (γ : ℚ) :
    T *ᵥ (z+γ • a) = adjusted (T *ᵥ z) (T *ᵥ a) γ := by
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]; rfl

private theorem absorb_rep {A : J → I → ℚ} {z : I → ℚ} {b : Basis I J}
    (h : Represents A z b) (j : J) (γ : ℚ)
    (nonneg : ∀ i, 0 ≤ adjusted b.weight (b.inv *ᵥ A j) γ i)
    (noDummy : ∀ i, b.slot i = none → (b.inv *ᵥ A j) i = 0) :
    Represents A (z+γ • A j) (absorb b (b.inv *ᵥ A j) γ) := by
  refine ⟨h.1,?_,nonneg,?_⟩
  · simp [absorb,coords_add,h.2.1]
  · intro i hi
    simp [absorb,adjusted,h.2.2.2 i hi,noDummy i hi]

private theorem insert_rep {A : J → I → ℚ} {z : I → ℚ} {b : Basis I J}
    (h : Represents A z b) (j : J) (p : I) (τ γ : ℚ) (hle : τ ≤ γ)
    (hn : (b.inv *ᵥ A j) p ≠ 0) (hz : adjusted b.weight (b.inv *ᵥ A j) τ p = 0)
    (nonneg : ∀ i, 0 ≤ adjusted b.weight (b.inv *ᵥ A j) τ i)
    (dummy : ∀ i, b.slot i = none → adjusted b.weight (b.inv *ᵥ A j) τ i = 0) :
    Represents A (z+γ • A j) (insertCol b j (b.inv *ᵥ A j) p τ γ) := by
  let c := b.inv *ᵥ A j
  have hz' : b.weight p + τ*c p = 0 := hz
  have hp : (b.weight p + γ*c p)/c p = γ-τ := (div_eq_iff hn).mpr (by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · change _ * basisMat A (Function.update b.slot p (some j)) = _
    rw [basis_insert]; exact pivot_inverse h.1 _ _ hn
  · change Function.update (adjusted b.weight c τ) p (γ-τ) =
      inversePivot b.inv c p *ᵥ (z+γ • A j)
    rw [pivot_times,coords_add,← h.2.1]
    funext i
    by_cases he : i=p
    · subst i; simp [transform,adjusted,hp,c] at hp ⊢
    · simp only [transform,he,↓reduceIte,Function.update_of_ne he,adjusted,show b.inv *ᵥ A j = c from rfl,hp]
      ring
  · intro i
    by_cases he : i=p <;> simp [insertCol,he,hle,nonneg]
  · intro i hi
    by_cases he : i=p
    · subst i; simp [insertCol] at hi
    · simpa [insertCol,he] using dummy i (by simpa [insertCol,he] using hi)

private def stepCap (x c : I → ℚ) (γ : ℚ) (i : I) :=
  if c i < 0 then min γ (x i / -c i) else γ

private theorem cap_nonneg {x c : I → ℚ} {γ : ℚ} (hx : ∀ i, 0 ≤ x i) (hγ : 0 ≤ γ) (i : I) :
    0 ≤ stepCap x c γ i := by
  unfold stepCap
  split_ifs with h <;> [exact le_min hγ (div_nonneg (hx _) (neg_nonneg.mpr h.le)); exact hγ]

private theorem cap_safe {x c : I → ℚ} {τ γ : ℚ} (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ τ)
    (hcap : ∀ i, τ ≤ stepCap x c γ i) (i : I) : 0 ≤ adjusted x c τ i := by
  by_cases h : c i < 0
  · have hr := (hcap i).trans (show stepCap x c γ i ≤ x i / -c i by simp [stepCap,h])
    have hh := (le_div_iff₀ (neg_pos.mpr h)).mp hr
    unfold adjusted; linarith
  · exact add_nonneg (hx _) (mul_nonneg ht (le_of_not_gt h))

private theorem cap_hits {x c : I → ℚ} {τ γ : ℚ} {i : I} (hs : τ = stepCap x c γ i) (h : τ < γ) :
    c i < 0 ∧ adjusted x c τ i = 0 := by
  by_cases hc : c i < 0
  · have he : τ = x i / -c i := by
      rw [stepCap,if_pos hc] at hs
      rcases min_cases γ (x i / -c i) with h'|h' <;> rw [h'.1] at hs <;> linarith
    have hh := (div_eq_iff (neg_ne_zero.mpr hc.ne)).mp he.symm
    exact ⟨hc,by unfold adjusted; linarith⟩
  · simp [stepCap,hc] at hs; linarith

/-- Checkable conditions for the two outcomes of the scan over basis rows. A
nonzero dummy coordinate permits immediate insertion with τ = 0. -/
private inductive Update (A : J → I → ℚ) (b : Basis I J) (j : J) (γ : ℚ) : Basis I J → Prop where
  | dummy (p : I) (hd : b.slot p = none) (hn : (b.inv *ᵥ A j) p ≠ 0) :
      Update A b j γ (insertCol b j (b.inv *ᵥ A j) p 0 γ)
  | full (hd : ∀ i, b.slot i = none → (b.inv *ᵥ A j) i = 0)
      (hcap : ∀ i, γ ≤ stepCap b.weight (b.inv *ᵥ A j) γ i) :
      Update A b j γ (absorb b (b.inv *ᵥ A j) γ)
  | blocked (p : I) (τ : ℚ) (hd : ∀ i, b.slot i = none → (b.inv *ᵥ A j) i = 0)
      (hit : τ = stepCap b.weight (b.inv *ᵥ A j) γ p) (lt : τ < γ)
      (low : ∀ i, τ ≤ stepCap b.weight (b.inv *ᵥ A j) γ i) :
      Update A b j γ (insertCol b j (b.inv *ᵥ A j) p τ γ)

private theorem update_rep {A : J → I → ℚ} {b d : Basis I J} {z : I → ℚ} (hr : Represents A z b)
    {j : J} {γ : ℚ} (hg : 0 ≤ γ) (h : Update A b j γ d) : Represents A (z+γ • A j) d := by
  cases h with
  | dummy p hd hn =>
    exact insert_rep hr j p 0 γ hg hn (by simpa [adjusted] using hr.2.2.2 p hd)
      (by simpa [adjusted] using hr.2.2.1) (by simpa [adjusted] using hr.2.2.2)
  | full hd cap => exact absorb_rep hr j γ (cap_safe hr.2.2.1 hg cap) hd
  | blocked p τ hd hit lt low =>
    have hh := cap_hits hit lt
    have ht : 0 ≤ τ := hit ▸ cap_nonneg hr.2.2.1 hg p
    exact insert_rep hr j p τ γ lt.le hh.1.ne hh.2 (cap_safe hr.2.2.1 ht low)
      (fun i hi ↦ by simp [adjusted,hr.2.2.2 i hi,hd i hi])

private theorem update_old_or_new {A : J → I → ℚ} {b d : Basis I J} {j : J} {γ : ℚ}
    (h : Update A b j γ d) {i : I} {l : J} (hs : d.slot i = some l) :
    l=j ∨ b.slot i = some l := by
  cases h with
  | full => exact Or.inr hs
  | dummy p _ _ | blocked p _ _ _ _ _ =>
    by_cases hp : i=p
    · subst i; exact Or.inl (by simpa [insertCol,eq_comm] using hs)
    · exact Or.inr (by simpa [insertCol,hp] using hs)

private theorem basis_coordinates {A : J → I → ℚ} {b : Basis I J} {z : I → ℚ} (hr : Represents A z b) :
    basisMat A b.slot *ᵥ b.weight = z := by
  rw [hr.2.1,Matrix.mulVec_mulVec,mul_eq_one_comm.mp hr.1,Matrix.one_mulVec]

private theorem basis_li {A : J → I → ℚ} {b : Basis I J} {z : I → ℚ} (hr : Represents A z b) :
    LinearIndependent ℚ (fun j i ↦ basisMat A b.slot i j) := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  have h := congrArg Matrix.det hr.1
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact right_ne_zero_of_mul_eq_one h

private def sumRows (o : J → Order n) (b : Basis I J) : Mixture n :=
  ∑ i, (b.slot i).elim 0 (fun j ↦ Finsupp.single (o j) (b.weight i))

private theorem sumRows_apply (o : J → Order n) (b : Basis I J) (p : Order n) :
    sumRows o b p = ∑ i, (b.slot i).elim 0 (fun j ↦ if o j = p then b.weight i else 0) := by
  classical
  simp only [sumRows,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases he : b.slot i <;> simp [Finsupp.single_apply]

private theorem sumRows_nonneg (o : J → Order n) (b : Basis I J) (hw : ∀ i, 0 ≤ b.weight i)
    (p : Order n) : 0 ≤ sumRows o b p := by
  rw [sumRows_apply]
  apply Finset.sum_nonneg
  intro i _
  cases b.slot i <;> simp [hw] <;> split <;> simp [hw]

private theorem row_of_mem (o : J → Order n) (b : Basis I J) {p : Order n}
    (hp : p ∈ (sumRows o b).support) : ∃ i j, b.slot i = some j ∧ o j = p ∧ b.weight i ≠ 0 := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hp
  rw [sumRows_apply]
  apply Finset.sum_eq_zero
  intro i _
  cases eq : b.slot i with
  | none => rfl
  | some j => by_cases e : o j = p <;> simp [e,h i j eq]

private theorem sumRows_eval (o : J → Order n) (b : Basis I J) (v : Order n → ℚ) :
    (∑ p, (sumRows o b) p * v p) =
      ∑ i, (b.slot i).elim 0 (fun j ↦ b.weight i * v (o j)) := by
  classical
  simp only [sumRows_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases b.slot i <;> simp [ite_mul]

private theorem augmented_of_linear {F : IntegralOracle n} {S : Finset (Order n)}
    (hl : LinearIndependent ℚ (fun o : S ↦ augQ F o.val)) :
    AffineIndepOn ℚ (greedy (values F)) (S : Set _) := by
  classical
  apply (affineIndependent_iff_of_fintype ..).mpr
  intro c hs hv
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hv
  apply (Fintype.linearIndependent_iff.mp hl) c
  funext i
  cases i using Fin.cases with
  | zero => simpa [Finset.sum_apply] using hs
  | succ i => simpa [Finset.sum_apply] using congrFun hv i

private theorem output_reduces {F : IntegralOracle n} (o : J → Order n) (b : Basis (Fin (n+1)) J)
    {raw : Mixture n} (hr : Represents (fun j ↦ augQ F (o j)) (Fin.cons 1 (point (values F) raw)) b)
    (hsub : ∀ i j, b.slot i = some j → o j ∈ raw.support) :
    Reduces (values F) raw (sumRows o b) := by
  classical
  let w := sumRows o b
  have coord (i : Fin (n+1)) :
      ∑ p, w p * augQ F p i = (Fin.cons (α:=fun _ ↦ ℚ) 1 (point (values F) raw)) i := by
    dsimp only [w]; rw [sumRows_eval]
    have hh := congrFun (basis_coordinates hr) i
    change (∑ k, _ * b.weight k) = _ at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro k _
    cases hb : b.slot k with
    | none => simp [basisMat,hb,hr.2.2.2 k hb]
    | some j => simp [basisMat,hb,mul_comm]
  have hw : ConvexWeights w := by
    refine ⟨fun p hp ↦ lt_of_le_of_ne (sumRows_nonneg o b hr.2.2.1 p) (Ne.symm (Finsupp.mem_support_iff.mp hp)),?_⟩
    have h := coord 0
    rw [sum_on_support (S:=Finset.univ) (Finset.subset_univ _) (fun _ x ↦ x) (by simp)]
    simpa using h
  have sub (p : Order n) (hp : p ∈ w.support) : p ∈ raw.support := by
    obtain ⟨i,j,hs,rfl,_⟩ := row_of_mem o b hp
    exact hsub i j hs
  have ind : AffineIndepOn ℚ (greedy (values F)) (w.support : Set _) := by
    apply augmented_of_linear
    choose ix label he ho _ using fun p : w.support ↦ row_of_mem o b p.property
    have inj : Function.Injective ix := by
      intro p q h
      have e := he p
      rw [h,he q] at e
      exact Subtype.ext ((ho p).symm.trans ((congrArg o (Option.some.inj e).symm).trans (ho q)))
    have hi := (basis_li hr).comp ix inj
    convert hi using 1
    funext p i
    simp [Function.comp_def,basisMat,he,ho]
  exact ⟨hw,fun _ hp ↦ sub _ hp,funext (fun v ↦ by
    change (∑ p ∈ w.support, w p * _) = _
    rw [sum_on_support (S:=Finset.univ) (Finset.subset_univ _) (fun p x ↦ x * greedy (values F) p v) (by simp)]
    simpa using coord v.succ),ind,
    independent_card ind⟩

private def basisZ (A : J → I → ℤ) (slot : I → Option J) : Matrix I I ℤ :=
  fun u i ↦ (slot i).elim (if u=i then 1 else 0) (fun j ↦ A j u)

private theorem cast_basis (A : J → I → ℤ) (slot : I → Option J) :
    (basisZ A slot).map (fun z ↦ (z : ℚ)) = basisMat (fun j i ↦ (A j i : ℚ)) slot := by
  ext u i
  cases h : slot i <;> simp [basisMat,basisZ,h,apply_ite Int.cast]

private theorem inv_size {k K : ℕ} {A : J → I → ℤ} (hcard : Fintype.card I ≤ k+1)
    (hA : ∀ j i, (A j i).natAbs ≤ (k+1)*(2*(K+1)*(k+1))^2) {b : Basis I J}
    {z : I → ℚ} (hr : Represents (fun j i ↦ (A j i : ℚ)) z b) (u v : I) :
    RationalTape.ratSize (b.inv u v) ≤ 2*increment 12 K k+4 := by
  let Z := basisZ A b.slot
  let Q := basisMat (fun j i ↦ (A j i : ℚ)) b.slot
  let e (i : I) : ℤ := if i=v then 1 else 0
  let x (i : I) := b.inv i v
  let h := (k+1)*(2*(K+1)*(k+1))^2
  have h1 : 1 ≤ h := Nat.succ_le_of_lt (by dsimp [h]; positivity)
  have hZ (i j) : (Z i j).natAbs ≤ h := by
    cases he : b.slot j with
    | none => by_cases hj : i=j <;> simp [Z,basisZ,he,hj,h1]
    | some w => simpa [Z,basisZ,he] using hA w i
  have hdet := gram_minor_size hcard Z hZ
  let P := Z.updateCol u e
  have hnum := gram_minor_size (K:=K) hcard P (fun i j ↦ by
    by_cases hj : j=u
    · by_cases hv : i=v <;> simp [P,hj,e,hv] <;> exact h1
    · simpa [P,hj] using hZ i j)
  have hleft : b.inv * Q = 1 := hr.1
  have hQ : (Z.det : ℚ) = Q.det := (Int.cast_det Z).trans (congrArg Matrix.det (cast_basis ..))
  have hd : (Z.det : ℚ) ≠ 0 := by
    have hh := congrArg Matrix.det hleft
    rw [Matrix.det_mul,Matrix.det_one] at hh
    rw [hQ]; exact right_ne_zero_of_mul_eq_one hh
  have hx : (fun i ↦ (e i : ℚ)) = fun i ↦ ∑ l, x l • Q i l := by
    funext i
    have right : Q*b.inv = 1 := mul_eq_one_comm.mp hleft
    have hcol := congrFun (congrFun right i) v
    simpa [Matrix.mul_apply,Matrix.one_apply,x,e,apply_ite Int.cast,mul_comm] using hcol.symm
  have hP : (P.det : ℚ) = x u * (Z.det : ℚ) := by
    rw [Int.cast_det,hQ]
    change ((Z.updateCol u e).map _).det = _
    rw [Matrix.map_updateCol,cast_basis]
    change (Q.updateCol u (fun i ↦ (e i : ℚ))).det = _
    rw [hx,Q.det_updateCol_sum]
    rfl
  have eq : b.inv u v = (P.det : ℚ)/(Z.det : ℚ) := (eq_div_iff hd).mpr hP.symm
  rw [eq]
  have width := RationalTape.ratSize_div (P.det : ℚ) (Z.det : ℚ) hd
  simp [RationalTape.ratSize,Nat.size_one] at width
  unfold RationalTape.ratSize
  omega

end Reduction

namespace Tape
open IntegerTape

/-- Rewind the four scanned data heads while copying the dimension to unary
address register zero. This makes all data heads ready for indexed operations. -/
private def rewound (F : IntegralOracle n) (i : ℕ) : Store where
  rat j := match j with
    | 3 | 4 => ⟨n-i,((scanned F n).rat j).cell⟩
    | 7 => scalar i
    | _ => (scanned F n).rat j
  bit j := match j with
    | 0 | 1 => ⟨n-i,((scanned F n).bit j).cell⟩
    | 2 => ⟨i,ncell i⟩
    | _ => (scanned F n).bit j
  flag := decide (i<n)
  queryRev := []
  tagRev := []
  outputRev := []

private def rewindStep : List Action :=
  [.bmove 0 .left,.bmove 1 .left,.rmove 3 .left,.rmove 4 .left,.bmove 2 .right,
    .flag true,.bwrite 2,.field .add 7 7 1,.test .lt 7 5]

private def rewindCode : Cmd := .seq (op (.compare .lt 7 5)) (.loop (block rewindStep))

private theorem rewind_start (F : IntegralOracle n) :
    withFlag (scanned F n) (RationalTape.Test.lt.value (rread (scanned F n) 7) (rread (scanned F n) 5)) =
    rewound F 0 := by
  refine store_ext (fun j ↦ ?_) (fun j ↦ ?_) ?_ rfl rfl rfl
  · rcases j with _|_|_|_|_|_|_|_|j <;> simp [scanned,rewound,withFlag,scalar]
  · rcases j with _|_|_|j <;> simp [scanned,rewound,withFlag,ncell]
    funext u; simp [ncell]; omega
  · simp [RationalTape.Test.value,withFlag,rewound,rread,scanned,read_scalar]

private theorem rewind_ok (F : IntegralOracle n) (K : ℕ) {i : ℕ} (hi : i<n) :
    ready (values F) (initWidth K n) (rewound F i) rewindStep := by
  have h := index_size hi K
  simp only [Nat.cast_succ] at h
  simpa [rewindStep,ready,Action.valid,Action.out,rewound,scanned,scalar,rread,RationalTape.FieldOp.value,
    withFlag,writeBit,moveBit,moveRat,bitSet,ratSet,RationalTape.Tape.read,RationalTape.Tape.move] using h

private theorem rewind_result (F : IntegralOracle n) (i : ℕ) :
    result (values F) (rewound F i) rewindStep = rewound F (i+1) := by
  refine store_ext (fun j ↦ ?_) (fun j ↦ ?_) ?_ rfl rfl rfl
  · rcases j with _|_|_|_|_|_|_|_|j <;> apply tape_ext <;>
      simp [rewindStep,result,Action.out,rewound,scanned,withFlag,writeBit,moveBit,moveRat,
        bitSet,ratSet,RationalTape.Tape.move,RationalTape.Tape.write,RationalTape.Tape.read,RationalTape.Store.putRat,
        rread,RationalTape.FieldOp.value,scalar,Nat.sub_sub,Function.update_apply]
    intro u; by_cases hu : u=0 <;> simp [hu]
  · rcases j with _|_|_|j <;> apply tape_ext <;>
      simp [rewindStep,result,Action.out,rewound,scanned,withFlag,writeBit,moveBit,moveRat,
        bitSet,ratSet,RationalTape.Tape.move,RationalTape.Tape.write,RationalTape.Store.putRat,Nat.sub_sub,Function.update_apply]
    intro u
    by_cases h : u=i+1
    · simp [h,ncell]
    · simp [h,ncell,show u ≤ i+1 ↔ u ≤ i by omega]
  · simp [rewindStep,result,Action.out,rewound,scanned,withFlag,writeBit,moveBit,moveRat,
      bitSet,ratSet,RationalTape.Tape.move,RationalTape.Tape.write,RationalTape.Tape.read,RationalTape.Store.putRat,
      rread,RationalTape.FieldOp.value,RationalTape.Test.value,scalar]
    norm_cast

private def initialFiles (F : IntegralOracle n) : Files where
  rat j := ((rewound F n).rat j).cell
  mask := ((scanned F n).bit 1).cell
  index j := if j=0 then n else 0

private theorem rewind_end (F : IntegralOracle n) : rewound F n = (initialFiles F).pack n := by
  refine store_ext (fun j ↦ ?_) (fun j ↦ ?_) (by simp [rewound,initialFiles,Files.pack]) rfl rfl rfl
  · refine tape_ext ?_ (fun _ ↦ rfl)
    rcases j with _|_|_|_|_|_|_|_|j <;> simp [rewound,scanned,Files.pack,scalar]
  · rcases j with _|_|_|j <;> simp [initialFiles,Files.pack,rewound,scanned,ncell]
    funext u; simp [ncell]; omega

private theorem rewind_run (F : IntegralOracle n) (K : ℕ) :
    Run (values F) (initWidth K n) ⟨20*n+3,2*n+1,0⟩ rewindCode (scanned F n) ((initialFiles F).pack n) := by
  have h := test (f:=values F) (B:=initWidth K n) (scanned F n) 7 5 .lt
  rw [rewind_start] at h
  have l := countedLoop (f:=values F) (B:=initWidth K n) (body:=block rewindStep)
    (charges n rewindStep) n (rewound F) (fun _ _ ↦ rfl) (fun i hi ↦ by
      have hr := block_run _ _ _ _ (rewind_ok F K hi)
      rwa [rewind_result] at hr) 0 (Nat.zero_le _)
  rw [rewind_end] at l
  apply (h.seq l).mono <;> simp [Cost.join,loopFee,charges,Action.cost,singleCost,rewindStep] <;> omega

private theorem initialFiles_display (F : IntegralOracle n) :
    displays (normalize (values F)) (Finsupp.single (Equiv.refl _) 1) ((initialFiles F).pack n) := by
  have h := initialization_displays F
  exact h

private theorem Expr.size_of_safe {B : ℕ} {m : Files} (e : Expr) (h : e.safe B m) :
    RationalTape.ratSize (e.value m) ≤ B := by cases e <;> first | exact h | exact h.2.2.2

private def compareExpr (tmp : ℕ) (op : RationalTape.Test) (a b : Expr) : Script :=
  .seq (a.compile tmp) (.seq (b.compile (tmp+1)) (batch [.test op tmp (tmp+1),
    .lit tmp .zero,.lit (tmp+1) .zero]))

private theorem compare_run (f : ValueFunction n) {B : ℕ} (h0 : 2 ≤ B) (m : Files) {tmp : ℕ}
    (op : RationalTape.Test) (a b : Expr) (ha : a.valid tmp) (hb : b.valid tmp)
    (sa : a.safe B m) (sb : b.safe B m) (fr : Free m tmp) :
    Model f B ((a.cost m.ctrl).join ((b.cost m.ctrl).join ⟨7,1,0⟩)) (compareExpr tmp op a b) m
      (packFlag m (op.value (a.value m) (b.value m))) := by
  let x := a.value m
  let y := b.value m
  let m₁ := packFlag (m.put tmp 0 x) false
  let m₂ := packFlag (m₁.put (tmp+1) 0 y) false
  have hv (j) (h : j<tmp) : m₁.rat j = m.rat j := put_other _ h.ne ..
  obtain ⟨hy,hs⟩ := b.insensitive (m:=m₁) (z:=m) rfl hv B hb
  have ra := a.run f h0 m tmp ha sa fr
  have rb := b.run f h0 m₁ (tmp+1) (b.valid_mono (Nat.le_succ _) hb) (hs.mpr sb) (fr.write x)
  rw [hy] at rb
  let ls : List Inst := [.test op tmp (tmp+1),.lit tmp .zero,.lit (tmp+1) .zero]
  have tail := batch_run f B ls m₂ (by exact ⟨trivial,h0,h0,trivial⟩)
  have hx : m₂.rat tmp 0 = x := by
    change (m₁.put (tmp+1) 0 y).rat tmp 0 = _
    rw [put_other _ (by omega : tmp ≠ tmp+1)]
    exact put_here ..
  have hy' : m₂.rat (tmp+1) 0 = y := put_here ..
  have clean (j) (hj : tmp ≤ j) := put_ident m j 0
  have c₁ := clean tmp le_rfl
  have c₂ := clean (tmp+1) (Nat.le_succ _)
  rw [fr tmp le_rfl] at c₁
  rw [fr _ (Nat.le_succ _)] at c₂
  have endEq : batchEval f m₂ ls = packFlag m (op.value x y) := by
    simp only [ls,batchEval,List.foldl_cons,List.foldl_nil,Inst.eval,hx,hy',RationalTape.Literal.value]
    simp only [m₂,m₁,flag_put,flag_flag,put_swap _ (by omega : tmp+1 ≠ tmp) 0 0 y 0,put_twice,c₁,c₂]
  rw [endEq] at tail
  exact ra.seq (rb.seq tail)

private def Cost.total (a b : Cost) : Cost :=
  ⟨1+max a.steps b.steps,max a.arith b.arith,max a.calls b.calls⟩

private def Cost.dom (c d : Cost) := c.steps ≤ d.steps ∧ c.arith ≤ d.arith ∧ c.calls ≤ d.calls

private theorem Model.le {f : ValueFunction n} {B c d p m z} (h : Model f B c p m z)
    (hd : c.dom d) : Model f B d p m z := h.mono hd.1 hd.2.1 hd.2.2

private theorem Cost.join_mono {a b c d : Cost} (h : a.dom b) (g : c.dom d) :
    (a.join c).dom (b.join d) :=
  ⟨Nat.add_le_add (Nat.add_le_add_left h.1 _) g.1,Nat.add_le_add h.2.1 g.2.1,Nat.add_le_add h.2.2 g.2.2⟩

private theorem Address.ticks_mono {r s : ℕ → ℕ} (h : ∀ j, r j ≤ s j) (a : Address) :
    a.ticks r ≤ a.ticks s := by
  induction a with
  | zero | one => rfl
  | plus a b ia ib => exact Nat.add_le_add (Nat.add_le_add_left ia _) ib
  | times j a ia => exact Nat.add_le_add_left (Nat.mul_le_mul (h j) (Nat.add_le_add_right ia _)) _

private theorem Expr.cost_mono {r s : ℕ → ℕ} (h : ∀ j, r j ≤ s j) (e : Expr) :
    (e.cost r).dom (e.cost s) := by
  induction e with
  | lit => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | read j a => exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.ticks_mono h)) _,le_rfl,le_rfl⟩
  | field op a b ia ib => exact Cost.join_mono ia (Cost.join_mono ib ⟨le_rfl,le_rfl,le_rfl⟩)

private inductive Extent where
  | vertices
  | augmented
  | candidates

private abbrev Extent.val (n : ℕ) : Extent → ℕ
  | .vertices => n
  | .augmented => n+1
  | .candidates => 2*(n+1)

private def Extent.reg : Extent → ℕ
  | .vertices => 5
  | .augmented => 8
  | .candidates => 10

private theorem Extent.le (n : ℕ) (b : Extent) : b.val n ≤ 2*(n+1) := by cases b <;> simp [Extent.val] <;> omega

private def rangeHead (idx ri bound : ℕ) : List Inst :=
  [.indexClear idx,.lit ri .zero,.test .lt ri bound]

private def rangeTail (idx ri bound : ℕ) : List Inst :=
  [.indexUp idx,.field .add ri ri 9,.test .lt ri bound]

private def rangeCode (idx ri : ℕ) (b : Extent) (body : Script) : Script :=
  .seq (batch (rangeHead idx ri b.reg)) (.loop (.seq body (batch (rangeTail idx ri b.reg))))

private def loopStore (m : Files) (idx ri i N : ℕ) :=
  packFlag ((m.setIdx idx i false).put ri 0 i) (decide (i<N))

private def states (next : Files → Files) (m : Files) (idx ri N : ℕ) : ℕ → Files
  | 0 => loopStore m idx ri 0 N
  | i+1 => loopStore (next (states next m idx ri N i)) idx ri (i+1) N

private theorem states_flag (next : Files → Files) (m : Files) (idx ri N i : ℕ) :
    (states next m idx ri N i).flag = decide (i<N) := by cases i <;> rfl

private def rangeFee (L N : ℕ) (c : Cost) : Cost :=
  (⟨10*L+9,1,0⟩ : Cost).join (loopFee (c.join ⟨13,2,0⟩) N)

private theorem range_numeric (f : ValueFunction n) {B : ℕ} (h0 : 2 ≤ B) (m : Files)
    (idx ri N boundReg : ℕ) (hri : ri ≠ boundReg) (body : Script) (c : Cost) (next : Files → Files)
    (L : ℕ) (hL : m.index idx ≤ L) (hbound : m.rat boundReg 0 = N)
    (body_ok : ∀ i < N, let s := states next m idx ri (N) i; let z := next s
      Model f B c body s z ∧ z.index idx=i ∧ z.rat ri 0=i ∧ z.rat boundReg 0=N ∧ z.rat 9 0=1 ∧
        RationalTape.ratSize ((i+1 : ℕ) : ℚ) ≤ B) :
    Model f B (rangeFee L (N) c) (.seq (batch (rangeHead idx ri boundReg)) (.loop (.seq body (batch (rangeTail idx ri boundReg))))) m
      (states next m idx ri (N) (N)) := by
  let st := states next m idx ri N
  have hhead := batch_run f B (rangeHead idx ri boundReg) m (by exact ⟨trivial,h0,trivial,trivial⟩)
  have hval : batchEval f m (rangeHead idx ri boundReg) = st 0 := by
    simp [rangeHead,batchEval,Inst.eval,loopStore,st,states,Files.setIdx,RationalTape.Test.value,
      packFlag,Files.put,RationalTape.Literal.value,Ne.symm hri,hbound]
  rw [hval] at hhead
  have hh : Model f B ⟨10*L+9,1,0⟩ (batch (rangeHead idx ri boundReg)) m (st 0) :=
    hhead.mono (by simp [rangeHead,batchCost,Inst.cost,Cost.join,singleCost]; omega) le_rfl le_rfl
  have once (i : ℕ) (hi : i<N) : Model f B (c.join ⟨13,2,0⟩) (.seq body (batch (rangeTail idx ri boundReg)))
      (st i) (st (i+1)) := by
    let z := next (st i)
    obtain ⟨run,ix,num,bound,one,sz⟩ := body_ok i hi
    change z.index idx = i at ix
    change z.rat ri 0 = i at num
    change z.rat boundReg 0 = N at bound
    change z.rat 9 0 = 1 at one
    have sz' : RationalTape.ratSize (z.rat ri 0 + z.rat 9 0) ≤ B := by simpa [num,one] using sz
    have tail := batch_run f B (rangeTail idx ri boundReg) z (by
      exact ⟨trivial,⟨by simp,sz'⟩,trivial,trivial⟩)
    have hval' : batchEval f z (rangeTail idx ri boundReg) = st (i+1) := by
      change _ = loopStore z idx ri (i+1) N
      simp [rangeTail,batchEval,Inst.eval,loopStore,Files.setIdx,packFlag,Files.put,
        RationalTape.Test.value,RationalTape.FieldOp.value,num,ix,bound,one,Ne.symm hri]
      norm_cast
    rw [hval'] at tail
    exact run.seq tail
  exact hh.seq (Model.loop N st (fun i _ ↦ states_flag ..) once)

private def seekIndex (tmp idx src : ℕ) : Script := .seq
  (.seq (batch (rangeHead idx tmp src)) (.loop (.seq .skip (batch (rangeTail idx tmp src)))))
  (.atom (.lit tmp .zero))

private def indexFee (L : ℕ) : Cost := (rangeFee L L singleCost).join singleCost

private theorem seek_run (f : ValueFunction n) {B tmp idx src : ℕ} (h0 : 2≤B) (m : Files)
    (hne : tmp ≠ src) (hnine : tmp ≠ 9) (fr : Free m tmp) (N L : ℕ)
    (hidx : m.index idx ≤ L) (hN : N≤L)
    (hsrc : m.rat src 0 = N) (hone : m.rat 9 0=1) (hs : RationalTape.ratSize (N:ℚ) ≤ B) :
    Model f B (indexFee L) (seekIndex tmp idx src) m (m.setIdx idx N false) := by
  let st := states id m idx tmp N
  have hh (i) : st i = loopStore m idx tmp i N := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change loopStore (st i) idx tmp (i+1) N = _
      rw [ih]
      simp [loopStore,packFlag,Files.setIdx,Files.put]
  have body (i : ℕ) (hi : i<N) :
      Model f B singleCost .skip (st i) (id (st i)) ∧ (id (st i)).index idx=i ∧
      (id (st i)).rat tmp 0=i ∧ (id (st i)).rat src 0=N ∧ (id (st i)).rat 9 0=1 ∧
      RationalTape.ratSize ((i+1 : ℕ) : ℚ) ≤ B := by
    have ns (j : ℕ) : RationalTape.ratSize (j:ℚ) = j.size+2 := by simp [RationalTape.ratSize]; omega
    have hw : (i+1).size ≤ N.size := Nat.size_le_size hi
    have bound : RationalTape.ratSize ((i+1 : ℕ) : ℚ) ≤ B := by rw [ns] at hs ⊢; omega
    refine ⟨Model.skip ..,?_,?_,?_,?_,bound⟩ <;>
      simp [hh,loopStore,packFlag,Files.setIdx,Files.put,Ne.symm hne,Ne.symm hnine,hsrc,hone]
  have r := range_numeric f h0 m idx tmp N src hne .skip singleCost id L hidx hsrc body
  change Model _ _ _ _ _ (st N) at r
  rw [hh] at r
  have zero := Model.atom (f:=f) (B:=B) (loopStore m idx tmp N N) (.lit tmp .zero) h0
  have e : ((loopStore m idx tmp N N).put tmp 0 0) = m.setIdx idx N false := by
    have h := put_ident (m.setIdx idx N false) tmp 0
    rw [show (m.setIdx idx N false).rat tmp 0=0 from fr _ le_rfl] at h
    simp only [loopStore,flag_put,put_twice,h]
    simp [packFlag,Files.setIdx]
  change Model _ _ singleCost _ _ ((loopStore m idx tmp N N).put tmp 0 0) at zero
  rw [e] at zero
  apply (r.seq zero).mono <;> simp [indexFee,rangeFee,loopFee,Cost.join,singleCost] <;> omega

/-- A bounded array program. A range exposes the loop index in unary for
addressing and as a rational for rank tests. All range lengths are determined
by the ground-set size. -/
private inductive Kernel where
  | skip
  | assign (dst : ℕ) (a : Address) (x : Expr)
  | compare (op : RationalTape.Test) (x y : Expr)
  | mask (a : Address) (b : Bool)
  | value
  | fromReg (idx src : ℕ)
  | flag (b : Bool)
  | tag
  | seq (p q : Kernel)
  | branch (p q : Kernel)
  | range (idx ri : ℕ) (b : Extent) (body : Kernel)

private def Kernel.script (tmp : ℕ) : Kernel → Script
  | .skip => .skip
  | .assign j a x => Tape.assign tmp j a x
  | .compare op x y => compareExpr tmp op x y
  | .mask a b => .atom (.mask a b)
  | .value => .atom .value
  | .fromReg j src => seekIndex tmp j src
  | .flag b => .atom (.flag b)
  | .tag => .atom .tag
  | .seq p q => .seq (p.script tmp) (q.script tmp)
  | .branch p q => .branch (p.script tmp) (q.script tmp)
  | .range idx ri b p => rangeCode idx ri b (p.script tmp)

private def Kernel.eval (f : ValueFunction n) : Kernel → Files → Files
  | .skip, m => m
  | .assign j a x, m => packFlag (m.put j (a.val m.ctrl) (x.value m)) false
  | .compare op x y, m => packFlag m (op.value (x.value m) (y.value m))
  | .mask a b, m => m.setMask (a.val m.ctrl) b
  | .value, m => m.put 0 0 (f (m.query n))
  | .fromReg j src, m => m.setIdx j (min (2*(n+1)) (m.rat src 0).num.toNat) false
  | .flag b, m => packFlag m b
  | .tag, m => {m with tags := m.flag :: m.tags}
  | .seq p q, m => q.eval f (p.eval f m)
  | .branch p q, m => if m.flag then p.eval f m else q.eval f m
  | .range idx ri b p, m => states (p.eval f) m idx ri (b.val n) (b.val n)

private def Kernel.valid (tmp : ℕ) : Kernel → Prop
  | .skip | .tag | .flag _ => True
  | .value => 0 < tmp
  | .fromReg _ src => src<tmp ∧ tmp≠9
  | .assign j a x => j < tmp ∧ a.valid ∧ x.valid tmp
  | .compare _ x y => x.valid tmp ∧ y.valid tmp
  | .mask a _ => a.valid
  | .seq p q | .branch p q => p.valid tmp ∧ q.valid tmp
  | .range _ ri b p => ri < tmp ∧ ri ≠ b.reg ∧ p.valid tmp

private def Kernel.safe (f : ValueFunction n) (B : ℕ) : Kernel → Files → Prop
  | .skip, _ | .flag _, _ | .tag, _ | .mask .., _ => True
  | .assign _ _ x, m => x.safe B m
  | .compare _ x y, m => x.safe B m ∧ y.safe B m
  | .value, m => RationalTape.ratSize (f (m.query n)) ≤ B
  | .fromReg _ src, m => ∃ N ≤ 2*(n+1), m.rat src 0=N ∧ m.rat 9 0=1 ∧ RationalTape.ratSize (N:ℚ) ≤ B
  | .seq p q, m => p.safe f B m ∧ q.safe f B (p.eval f m)
  | .branch p q, m => if m.flag then p.safe f B m else q.safe f B m
  | .range idx ri b p, m => m.rat b.reg 0 = b.val n ∧ ∀ i < b.val n,
      let s := states (p.eval f) m idx ri (b.val n) i
      let z := p.eval f s
      p.safe f B s ∧ z.index idx=i ∧ z.rat ri 0=i ∧ z.rat b.reg 0=b.val n ∧ z.rat 9 0=1 ∧
        RationalTape.ratSize ((i+1 : ℕ) : ℚ) ≤ B

private def Kernel.fee (n : ℕ) : Kernel → Cost
  | .skip | .tag | .flag _ => singleCost
  | .value => ⟨n+3,0,1⟩
  | .fromReg .. => indexFee (2*(n+1))
  | .assign _ a x => (x.cost (fun _ ↦ 2*(n+1))).join ((⟨2*a.ticks (fun _ ↦ 2*(n+1))+3,0,0⟩ : Cost).join singleCost)
  | .compare _ x y => (x.cost (fun _ ↦ 2*(n+1))).join ((y.cost (fun _ ↦ 2*(n+1))).join ⟨7,1,0⟩)
  | .mask a _ => ⟨2*a.ticks (fun _ ↦ 2*(n+1))+7,0,0⟩
  | .seq p q => (p.fee n).join (q.fee n)
  | .branch p q => (p.fee n).total (q.fee n)
  | .range _ _ b p => rangeFee (2*(n+1)) (b.val n) (p.fee n)

private def Room (n tmp : ℕ) (m : Files) := Free m tmp ∧ ∀ j, m.index j ≤ 2*(n+1)

private theorem Room.put {m : Files} {n tmp j : ℕ} (h : Room n tmp m) (hj : j < tmp) (a q) :
    Room n tmp (m.put j a q) := by
  refine ⟨fun k hk ↦ ?_,h.2⟩
  rw [put_other _ (by omega : k ≠ j)]
  exact h.1 _ hk

private theorem Room.loopStore {m : Files} {tmp ri : ℕ} (h : Room n tmp m) (idx N : ℕ)
    (hri : ri < tmp) {i : ℕ} (hi : i ≤ 2*(n+1)) : Room n tmp (loopStore m idx ri i N) := by
  have h' : Room n tmp (m.setIdx idx i false) := ⟨h.1,fun j ↦ by
    by_cases e : j=idx <;> simp [Files.setIdx,e,hi,h.2]⟩
  exact h'.put hri 0 i

private theorem states_room {tmp idx ri N : ℕ} {m : Files} (h : Room n tmp m) (hri : ri < tmp)
    (hN : N ≤ 2*(n+1)) (p : Files → Files) (hp : ∀ m, Room n tmp m → Room n tmp (p m))
    {i : ℕ} (hi : i≤N) : Room n tmp (states p m idx ri N i) := by
  induction i with
  | zero => exact h.loopStore idx N hri (Nat.zero_le _)
  | succ i ih => exact (hp _ (ih (Nat.le_of_succ_le hi))).loopStore idx N hri (hi.trans hN)

private theorem Kernel.room (f : ValueFunction n) {tmp : ℕ} (p : Kernel) (hv : p.valid tmp)
    (m : Files) (h : Room n tmp m) : Room n tmp (p.eval f m) := by
  induction p generalizing m with
  | skip | compare | flag | tag | mask => exact h
  | assign => exact h.put hv.1 _ _
  | value => exact h.put hv _ _
  | fromReg j src =>
    refine ⟨h.1,fun k ↦ ?_⟩
    by_cases he : k=j <;> simp [Kernel.eval,Files.setIdx,he,h.2]
  | seq _ _ ia ib => exact ib hv.2 _ (ia hv.1 m h)
  | branch _ _ ia ib => unfold Kernel.eval; split <;> first | exact ia hv.1 _ h | exact ib hv.2 _ h
  | range idx ri b p ih => exact states_room h hv.1 (b.le n) (p.eval f) (ih hv.2.2) le_rfl

private theorem Kernel.run (f : ValueFunction n) {B tmp : ℕ} (h0 : 2≤B) (p : Kernel) (hv : p.valid tmp)
    (m : Files) (hr : Room n tmp m) (hs : p.safe f B m) :
    Model f B (p.fee n) (p.script tmp) m (p.eval f m) := by
  induction p generalizing m with
  | skip => exact Model.skip ..
  | flag b => exact Model.atom _ (.flag b) trivial
  | tag => exact Model.atom _ .tag trivial
  | value => exact Model.atom _ .value hs
  | fromReg j src =>
    obtain ⟨N,hN,hsrc,hone,sz⟩ := hs
    simpa [Kernel.fee,Kernel.script,Kernel.eval,hsrc,min_eq_right hN] using
      seek_run f h0 m (idx:=j) (Ne.symm hv.1.ne) hv.2 hr.1 N _ (hr.2 _) hN hsrc hone sz
  | assign j a x =>
    have rc (j) : m.ctrl j ≤ 2*(n+1) := hr.2 _
    apply (assign_run f h0 m hv.1 a hv.2.1 x hv.2.2 hs (x.size_of_safe hs) hr.1).le
    apply Cost.join_mono (x.cost_mono rc)
    apply Cost.join_mono _ ⟨le_rfl,le_rfl,le_rfl⟩
    exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.ticks_mono rc)) _,le_rfl,le_rfl⟩
  | compare op x y =>
    have rc (j) : m.ctrl j ≤ 2*(n+1) := hr.2 _
    exact (compare_run f h0 m op x y hv.1 hv.2 hs.1 hs.2 hr.1).le
      (Cost.join_mono (x.cost_mono rc) (Cost.join_mono (y.cost_mono rc) ⟨le_rfl,le_rfl,le_rfl⟩))
  | mask a b =>
    exact (Model.atom m (.mask a b) hv).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.ticks_mono (fun j ↦ hr.2 _))) _) le_rfl le_rfl
  | seq p q ip iq => exact (ip hv.1 _ hr hs.1).seq (iq hv.2 _ (p.room f hv.1 m hr) hs.2)
  | branch p q ip iq =>
    cases b : m.flag
    · have r := iq hv.2 m hr (by simpa only [Kernel.safe,b,Bool.false_eq_true,↓reduceIte] using hs)
      have rb : Model f B (q.fee n).tick (.branch (p.script tmp) (q.script tmp)) m (q.eval f m) :=
        Model.branch (by simpa [b] using r)
      simpa only [Kernel.script,Kernel.fee,Kernel.eval,b,Bool.false_eq_true,↓reduceIte] using
        (rb.mono (d:=(p.fee n).total (q.fee n)) (by simp [Cost.total,Cost.tick]; omega)
        (le_max_right ..) (le_max_right ..))
    · have r := ip hv.1 m hr (by simpa only [Kernel.safe,b,↓reduceIte] using hs)
      have rb : Model f B (p.fee n).tick (.branch (p.script tmp) (q.script tmp)) m (p.eval f m) :=
        Model.branch (by simpa [b] using r)
      simpa only [Kernel.script,Kernel.fee,Kernel.eval,b,↓reduceIte] using
        (rb.mono (d:=(p.fee n).total (q.fee n)) (by simp [Cost.total,Cost.tick]; omega)
        (le_max_left ..) (le_max_left ..))
  | range idx ri b p ih =>
    exact range_numeric f h0 m idx ri (b.val n) b.reg hv.2.1 _ (p.fee n) (p.eval f) _ (hr.2 idx) hs.1
      (fun i hi ↦ ⟨ih hv.2.2 _ (states_room hr hv.1 (b.le n) _ (p.room f hv.2.2) hi.le) (hs.2 i hi).1,
        (hs.2 i hi).2⟩)

namespace Caller

private def ix (j : ℕ) : Address := .times (j+2) .one
private def AddressMul : Address → Address → Address
  | .zero, _ => .zero
  | .one, b => b
  | .plus a c, b => .plus (AddressMul a b) (AddressMul c b)
  | .times j a, b => .times j (AddressMul a b)
private def grid (row col width : Address) := (AddressMul row width).plus col
private def nr := ix 0
private def augDim := nr.plus .one
private def twice (a : Address) := a.plus a
private def oddRow (a : Address) := (twice a).plus .one

private def reg (j : ℕ) : Expr := .read j .zero
private def idx (j : ℕ) : Expr := reg (120+j)
private def zero : Expr := .lit .zero
private def one : Expr := .lit .one
private def negOne : Expr := .lit .negOne
private instance : Add Expr := ⟨Expr.field .add⟩
private instance : Sub Expr := ⟨Expr.field .sub⟩
private instance : Mul Expr := ⟨Expr.field .mul⟩
private instance : Div Expr := ⟨Expr.field .div⟩
private def data (j : ℕ) (a : Address) : Expr := .read j a
private def set (j : ℕ) := Kernel.assign j Address.zero
private def put (j : ℕ) (a : Address) := Kernel.assign j a
private def cmds (l : List Kernel) := l.foldr Kernel.seq .skip
private def each (j : ℕ) (b : Extent) (body : Kernel) := Kernel.range j (120+j) b body
private def iteK (op : RationalTape.Test) (x y : Expr) (yes no : Kernel) :=
  Kernel.seq (.compare op x y) (.branch yes no)
private def whenK (op : RationalTape.Test) (x y : Expr) (p : Kernel) := iteK op x y p .skip
private def unlessEq (x y : Expr) (p : Kernel) := iteK .eq x y .skip p

private def rank (row vertex : Address) := data 3 (grid row vertex nr)
private def adj (u v : Address) := data 11 (grid u v nr)
private def dist (v : Address) := data 12 v
private def coord (v : Address) := data 4 v

/-- Build the union graph by testing ranks in all active rows. One dense
relaxation uses a separate destination file before copying the new distances. -/
private def graphHit : Kernel := whenK .lt (idx 3) (reg 1)
  (whenK .lt (rank (ix 3) (ix 1)) (rank (ix 3) (ix 2)) (put 11 (grid (ix 1) (ix 2) nr) one))

private def graphCell : Kernel := cmds [put 11 (grid (ix 1) (ix 2) nr) zero, each 3 .vertices graphHit]
private def graphRow : Kernel := each 2 .vertices graphCell
private def buildGraph : Kernel := each 1 .vertices graphRow

private def initialDistCell : Kernel :=
  iteK .lt zero (coord (ix 2)) (put 12 (ix 2) zero) (put 12 (ix 2) (reg 5))

private def relaxEdge : Kernel := whenK .eq (adj (ix 1) (ix 2)) one
  (whenK .lt (dist (ix 1)+one) (data 13 (ix 2)) (put 13 (ix 2) (dist (ix 1)+one)))

private def relaxVertex : Kernel := cmds [put 13 (ix 2) (dist (ix 2)),each 1 .vertices relaxEdge]
private def commitDist : Kernel := put 12 (ix 2) (data 13 (ix 2))
private def relaxRound : Kernel := cmds [each 2 .vertices relaxVertex,each 2 .vertices commitDist]
private def distances : Kernel := cmds [each 2 .vertices initialDistCell,each 4 .vertices relaxRound]

/-- Files 14, 15 and 16 hold the target, its distance and the source. File 17
is the old order row. Address registers 8, 7 and 9 mirror these three IDs. -/
private def targetCell : Kernel := whenK .lt (coord (ix 2)) zero
  (whenK .lt (dist (ix 2)) (reg 5)
    (whenK .le (reg 15) (dist (ix 2)) (cmds [set 14 (idx 2),set 15 (dist (ix 2))])))
private def targets : Kernel := cmds [set 14 negOne,set 15 negOne,each 2 .vertices targetCell,
  .compare .le zero (reg 14)]

private def testPhase := cmds [buildGraph,distances,targets]

private def predCell : Kernel := whenK .eq (adj (ix 1) (ix 8)) one
  (whenK .eq (dist (ix 1)+one) (reg 15) (set 16 (idx 1)))

private def predScan : Kernel := cmds [.fromReg 8 14,set 16 negOne,each 1 .vertices predCell,.fromReg 7 16]

private def spanExpr := rank (ix 3) (ix 8)-rank (ix 3) (ix 7)
private def orderCell : Kernel := whenK .lt (idx 3) (reg 1)
  (whenK .lt (reg 18) spanExpr (cmds [set 17 (idx 3),set 18 spanExpr]))

private def orderScan : Kernel := cmds [set 17 negOne,set 18 zero,each 3 .vertices orderCell,.fromReg 9 17]

private def predecessors : Kernel := .seq predScan orderScan

private def oldRank (u : Address) := rank (ix 9) u
private def onInterval (u : Address) (p : Kernel) :=
  whenK .lt (oldRank (ix 7)) (oldRank u) (whenK .le (oldRank u) (oldRank (ix 8)) p)
private def rawAddr (row v : Address) := grid row v nr
private def rawRank (row v : Address) := data 20 (rawAddr row v)
private def augAt (row u : Address) := grid row u augDim
private def column (row u : Address) := data 21 (augAt row u)
private def greedyAt (row v : Address) := column row (v.plus .one)
private def changeAt (v u : Address) := data 22 (grid v u nr)
private def rawWeight (row : Address) := data 23 row
private def kappa (v : Address) := data 24 v
private def share (v : Address) := data 25 v

/-- Even candidate rows contain the old orders. Odd rows represent one moved
vertex each. Rows outside the exchange interval have zero incoming weight. -/
private inductive Select where
  | val (x : Expr)
  | test (op : RationalTape.Test) (x y : Expr) (yes no : Select)

private def Select.store (j : ℕ) (a : Address) : Select → Kernel
  | .val x => put j a x
  | .test op x y yes no => iteK op x y (yes.store j a) (no.store j a)

private def Select.value (m : Files) : Select → ℚ
  | .val x => x.value m
  | .test op x y yes no => if op.value (x.value m) (y.value m) then yes.value m else no.value m

private def evenRank : Select := .test .lt (idx 2) (reg 1)
  (.val (rank (ix 2) (ix 1))) (.val (oldRank (ix 1)))

private def oddRank : Select :=
  let copy := Select.val (oldRank (ix 1))
  let moved := Select.test .eq (idx 1) (idx 2) (.val (oldRank (ix 7)))
    (.test .le (oldRank (ix 7)) (oldRank (ix 1))
      (.test .lt (oldRank (ix 1)) (oldRank (ix 2)) (.val (oldRank (ix 1)+one)) copy) copy)
  .test .lt (idx 2) (reg 5)
    (.test .lt (oldRank (ix 7)) (oldRank (ix 2))
      (.test .le (oldRank (ix 2)) (oldRank (ix 8)) moved copy) copy) copy

private def evenRankCell := evenRank.store 20 (rawAddr (twice (ix 2)) (ix 1))
private def oddRankCell := oddRank.store 20 (rawAddr (oddRow (ix 2)) (ix 1))

private def candidateCell : Kernel := .seq evenRankCell oddRankCell

private def candidateWeight : Kernel :=
  iteK .lt (idx 2) (reg 1) (put 23 (twice (ix 2)) (data 2 (ix 2)))
    (put 23 (twice (ix 2)) zero)

private def candidateRow : Kernel := cmds [candidateWeight, put 23 (oddRow (ix 2)) zero,
  each 1 .vertices candidateCell]

private def candidates : Kernel := each 2 .augmented candidateRow

/-- Evaluate the two nested rank prefixes of a vertex. The two service
entries per coordinate keep the call count quadratic in the ground-set size. -/
private def prefixBit (op : RationalTape.Test) : Kernel :=
  iteK op (rawRank (ix 5) (ix 1)) (rawRank (ix 5) (ix 2))
    (.mask (ix 1) true) (.mask (ix 1) false)

private def prefixQuery (op : RationalTape.Test) : Kernel := cmds [each 1 .vertices (prefixBit op),.value]

private def greedyCell : Kernel := cmds [prefixQuery .lt,set 26 (reg 0),prefixQuery .le,
  put 21 (augAt (ix 5) ((ix 2).plus .one)) (reg 0-reg 26)]

private def greedyRow : Kernel := cmds [put 21 (augAt (ix 5) .zero) one,each 2 .vertices greedyCell]
private def greedyColumns : Kernel := each 5 .candidates greedyRow

private def backTerm : Kernel := onInterval (ix 1) (whenK .lt (oldRank (ix 2)) (oldRank (ix 1))
  (set 31 (reg 31-kappa (ix 1)*changeAt (ix 1) (ix 2))))

private def backRow : Kernel := cmds [
  iteK .eq (idx 2) (reg 14) (set 31 one) (set 31 zero),
  each 1 .vertices backTerm, put 24 (ix 2) (reg 31 / changeAt (ix 2) (ix 2))]

private def backVisit : Kernel := onInterval (ix 2)
  (whenK .eq (oldRank (ix 2)) (reg 5-one-idx 4) backRow)

private def backRound : Kernel := each 2 .vertices backVisit
private def sumKappa : Kernel := set 31 (reg 31+kappa (ix 2))
private def putShare : Kernel := put 25 (ix 2) (reg 29*kappa (ix 2))
private def positiveSolve : Kernel := cmds [
  each 4 .vertices backRound,set 31 zero,each 2 .vertices sumKappa,set 29 (one / reg 31),
  each 2 .vertices putShare]

private def diffCell : Kernel := put 22 (grid (ix 2) (ix 1) nr)
  (greedyAt (oddRow (ix 2)) (ix 1)-greedyAt (twice (ix 9)) (ix 1))

private def checkDiag : Kernel := onInterval (ix 2)
  (whenK .eq (changeAt (ix 2) (ix 2)) zero (set 28 (idx 2)))

private def diffRow : Kernel := cmds [put 24 (ix 2) zero,put 25 (ix 2) zero,
  each 1 .vertices diffCell,checkDiag]

private def differences : Kernel := cmds [set 28 negOne,each 2 .vertices diffRow]
private def unitShare : Kernel := whenK .eq (idx 2) (reg 28) (put 25 (ix 2) one)
private def zeroSolve : Kernel := cmds [set 29 zero,each 2 .vertices unitShare]
private def solve : Kernel := iteK .le zero (reg 28) zeroSolve positiveSolve
private def chooseMass : Kernel := cmds [set 30 (data 2 (ix 9)),
  unlessEq (reg 29) zero (cmds [set 31 ((zero-coord (ix 8)) / reg 29),
    whenK .lt (reg 31) (reg 30) (set 30 (reg 31))])]
private def oddMass : Kernel := put 23 (oddRow (ix 2)) (reg 30*share (ix 2))
private def writeMass : Kernel := cmds [
  put 23 (twice (ix 9)) (data 2 (ix 9)-reg 30),each 2 .vertices oddMass]

private def exchange : Kernel := cmds [differences,solve,chooseMass,writeMass]

private def slot (i : Address) := data 32 i
private def weight (i : Address) := data 33 i
private def invEntry (i j : Address) := data 34 (augAt i j)
private def cEntry (i : Address) := data 35 i

private def normEntry : Kernel := put 34 (augAt (ix 6) (ix 2)) (invEntry (ix 6) (ix 2) / cEntry (ix 6))
private def elimEntry : Kernel := put 34 (augAt (ix 1) (ix 2))
  (invEntry (ix 1) (ix 2)-cEntry (ix 1)*invEntry (ix 6) (ix 2))
private def elimRow : Kernel := unlessEq (idx 1) (reg 36) (each 2 .augmented elimEntry)
private def setIncoming : Kernel := cmds [.fromReg 6 36,
  put 33 (ix 6) (rawWeight (ix 5)-reg 37),put 32 (ix 6) (idx 5)]
private def updateInverse : Kernel := cmds [setIncoming,each 2 .augmented normEntry,each 1 .augmented elimRow]

private def dotTerm : Kernel := put 35 (ix 1) (cEntry (ix 1)+invEntry (ix 1) (ix 2)*column (ix 5) (ix 2))
private def testDummy : Kernel := whenK .lt (slot (ix 1)) zero (unlessEq (cEntry (ix 1)) zero (set 36 (idx 1)))
private def dotRow : Kernel := cmds [put 35 (ix 1) zero,each 2 .augmented dotTerm,testDummy]
private def coordinates : Kernel := cmds [set 36 negOne,each 1 .augmented dotRow]

private def ratioRow : Kernel := whenK .lt (cEntry (ix 1)) zero
  (cmds [set 38 (weight (ix 1) / (zero-cEntry (ix 1))),
    whenK .lt (reg 38) (reg 37) (cmds [set 36 (idx 1),set 37 (reg 38)])])
private def ratioScan : Kernel := cmds [set 37 (rawWeight (ix 5)),each 1 .augmented ratioRow]
private def chooseRatio : Kernel := iteK .le zero (reg 36) (set 37 zero) ratioScan
private def raiseWeight : Kernel := put 33 (ix 1) (weight (ix 1)+reg 37*cEntry (ix 1))
private def assimilate : Kernel := cmds [coordinates,chooseRatio,each 1 .augmented raiseWeight,
  whenK .le zero (reg 36) updateInverse]

private def identityCell : Kernel := iteK .eq (idx 1) (idx 2)
  (put 34 (augAt (ix 1) (ix 2)) one) (put 34 (augAt (ix 1) (ix 2)) zero)
private def emptyRow : Kernel := cmds [put 32 (ix 1) negOne,put 33 (ix 1) zero,each 2 .augmented identityCell]
private def addCandidate : Kernel := whenK .lt zero (rawWeight (ix 5)) assimilate
private def reduceBasis : Kernel := cmds [each 1 .augmented emptyRow,each 5 .candidates addCandidate]

private def copyRank : Kernel := put 3 (grid (ix 10) (ix 2) nr) (rawRank (ix 11) (ix 2))
private def openRow : Kernel := cmds [.fromReg 10 1,set 38 (slot (ix 1)),.fromReg 11 38,
  put 2 (ix 10) (weight (ix 1))]
private def publishRow : Kernel := cmds [openRow,each 2 .vertices copyRank,set 1 (reg 1+one)]
private def visitSlot : Kernel := whenK .lt zero (weight (ix 1)) publishRow
private def compact : Kernel := cmds [set 1 zero,each 1 .augmented visitSlot]
private def movePoint : Kernel := cmds [put 4 (ix 8) (coord (ix 8)+reg 30*reg 29),
  put 4 (ix 7) (coord (ix 7)-reg 30*reg 29)]
private def showBasis : Kernel := .seq compact movePoint

private def stepPhase := cmds [predecessors,candidates,greedyColumns,exchange,reduceBasis,showBasis]

private def output : Kernel := each 2 .vertices
  (cmds [.compare .eq (dist (ix 2)) (reg 5),.tag])

private def setup : Kernel := cmds [set 9 one,set 8 (reg 5+one),set 10 (reg 8+reg 8)]

private def tmpReg := 200
private def code (p : Kernel) := (p.script tmpReg).code

private def startCode : Cmd := .seq (.seq initializeCode rewindCode) (.seq (code setup) (code testPhase))
private def cycleCode : Cmd := .seq (code stepPhase) (code testPhase)
private def program : Cmd := .seq startCode (.seq (.loop cycleCode) (code output))

end Caller

/-! Uniform polynomial envelopes for the three counters. A zero component
keeps degree zero, including in loops containing no value instructions. -/
private structure Power where
  coef : ℕ
  deg : ℕ
  deriving Repr

private def Power.eval (a : Power) (n : ℕ) := a.coef*(n+1)^a.deg
private def constP (c : ℕ) : Power := ⟨c,0⟩
private def dimP : Power := ⟨2,1⟩

private def Power.plus (p q : Power) := if p.coef=0 then q else if q.coef=0 then p else
  ⟨p.coef+q.coef,max p.deg q.deg⟩
private def Power.mul (p q : Power) := if p.coef*q.coef=0 then constP 0 else
  ⟨p.coef*q.coef,p.deg+q.deg⟩

private theorem Power.add_le (p q : Power) (n) : p.eval n + q.eval n ≤ (p.plus q).eval n := by
  unfold plus
  split_ifs with hp hq
  · simp [Power.eval,hp]
  · simp [Power.eval,hq]
  · have h (i j : ℕ) (e : i≤j) : (n+1)^i ≤ (n+1)^j := Nat.pow_le_pow_right (by omega) e
    simpa [Power.eval,Nat.add_mul] using Nat.add_le_add
      (Nat.mul_le_mul_left p.coef (h _ _ (le_max_left p.deg q.deg)))
      (Nat.mul_le_mul_left q.coef (h _ _ (le_max_right p.deg q.deg)))

private theorem Power.mul_eq (p q : Power) (n) : p.eval n * q.eval n = (p.mul q).eval n := by
  unfold mul
  split_ifs with h
  · rcases Nat.mul_eq_zero.mp h with h | h <;> simp [Power.eval,constP,h]
  · simp [Power.eval,pow_add]; ring

private structure Envelope where
  work : Power
  arith : Power
  calls : Power

private def Envelope.eval (e : Envelope) (n : ℕ) : Cost := ⟨e.work.eval n,e.arith.eval n,e.calls.eval n⟩
private def exactFee (w a h : ℕ) : Envelope := ⟨constP w,constP a,constP h⟩
private def Envelope.join (e g : Envelope) : Envelope :=
  ⟨((constP 1).plus e.work).plus g.work, e.arith.plus g.arith,e.calls.plus g.calls⟩

private theorem le_power_plus {x y : ℕ} {p q : Power} (hx : x ≤ p.eval n) (hy : y ≤ q.eval n) :
    x+y ≤ (p.plus q).eval n := (Nat.add_le_add hx hy).trans (p.add_le q n)
private theorem le_power_mul {x y : ℕ} {p q : Power} (hx : x ≤ p.eval n) (hy : y ≤ q.eval n) :
    x*y ≤ (p.mul q).eval n := (Nat.mul_le_mul hx hy).trans_eq (p.mul_eq q n)

private theorem const_le (a n : ℕ) : a ≤ (constP a).eval n := by simp [constP,Power.eval]
private theorem dim_le (n : ℕ) : 2*(n+1) ≤ dimP.eval n := by simp [dimP,Power.eval]

private theorem envelope_join {c d : Cost} {g h : Envelope} (hc : c.dom (g.eval n))
    (hd : d.dom (h.eval n)) : (c.join d).dom ((g.join h).eval n) :=
  ⟨le_power_plus (le_power_plus (const_le 1 n) hc.1) hd.1,le_power_plus hc.2.1 hd.2.1,
    le_power_plus hc.2.2 hd.2.2⟩

private def Address.power : Address → Power
  | .zero => constP 1
  | .one => constP 3
  | .plus a b => ((constP 1).plus a.power).plus b.power
  | .times _ a => (constP 15).plus (dimP.mul (a.power.plus (constP 10)))

private theorem Address.encloses (a : Address) (n : ℕ) :
    a.ticks (fun _ ↦ 2*(n+1)) ≤ a.power.eval n := by
  induction a with
  | zero | one => exact const_le ..
  | plus a b ia ib => exact le_power_plus (le_power_plus (const_le 1 n) ia) ib
  | times j a ih => exact le_power_plus (const_le 15 n) (le_power_mul (dim_le n) (le_power_plus ih (const_le 10 n)))

private def accessEnv (a : Address) (tail : ℕ) : Envelope :=
  ⟨((constP 2).mul a.power).plus (constP tail),constP 0,constP 0⟩

private theorem access_bound (a : Address) (n tail : ℕ) :
    (⟨2*a.ticks (fun _ ↦ 2*(n+1))+tail,0,0⟩ : Cost).dom ((accessEnv a tail).eval n) :=
  ⟨le_power_plus (le_power_mul (const_le 2 n) (a.encloses n)) (const_le tail n),const_le ..,const_le ..⟩

private def Expr.envelope : Expr → Envelope
  | .lit _ => exactFee 3 0 0
  | .read _ a => accessEnv a 3
  | .field _ a b => a.envelope.join (b.envelope.join (exactFee 3 1 0))

private theorem exact_bound (t a e n : ℕ) :
    (⟨t,a,e⟩ : Cost).dom ((exactFee t a e).eval n) := ⟨const_le ..,const_le ..,const_le ..⟩

private theorem Expr.encloses (e : Expr) (n : ℕ) : (e.cost (fun _ ↦ 2*(n+1))).dom (e.envelope.eval n) := by
  induction e with
  | lit => exact exact_bound ..
  | read j a => exact access_bound ..
  | field o a b ia ib => exact envelope_join ia (envelope_join ib (exact_bound ..))

private def rangeEnv (e : Envelope) : Envelope :=
  let inner := e.join (exactFee 13 2 0)
  (⟨((constP 10).mul dimP).plus (constP 9),constP 1,constP 0⟩ : Envelope).join
    ⟨(constP 1).plus (dimP.mul (inner.work.plus (constP 1))),dimP.mul inner.arith,dimP.mul inner.calls⟩

private theorem range_bound {c : Cost} {e : Envelope} (hc : c.dom (e.eval n)) {N : ℕ}
    (hN : N ≤ 2*(n+1)) : (rangeFee (2*(n+1)) N c).dom ((rangeEnv e).eval n) := by
  have ih := envelope_join hc (exact_bound 13 2 0 n)
  have bound := hN.trans (dim_le n)
  apply envelope_join
  · exact ⟨le_power_plus (le_power_mul (const_le 10 n) (dim_le n)) (const_le 9 n),const_le ..,const_le ..⟩
  · exact ⟨le_power_plus (const_le 1 n) (le_power_mul bound (le_power_plus ih.1 (const_le 1 n))),
      le_power_mul bound ih.2.1,le_power_mul bound ih.2.2⟩

private def Kernel.envelope : Kernel → Envelope
  | .skip | .tag | .flag _ => exactFee 1 0 0
  | .value => ⟨dimP.plus (constP 3),constP 0,constP 1⟩
  | .fromReg .. => (rangeEnv (exactFee 1 0 0)).join (exactFee 1 0 0)
  | .assign _ a x => x.envelope.join ((accessEnv a 3).join (exactFee 1 0 0))
  | .compare _ x y => x.envelope.join (y.envelope.join (exactFee 7 1 0))
  | .mask a _ => accessEnv a 7
  | .seq p q | .branch p q => p.envelope.join q.envelope
  | .range _ _ _ p => rangeEnv p.envelope

private theorem Kernel.encloses (p : Kernel) (n : ℕ) : (p.fee n).dom (p.envelope.eval n) := by
  induction p with
  | skip | tag | flag => exact exact_bound ..
  | value => exact ⟨le_power_plus ((show n ≤ 2*(n+1) by omega).trans (dim_le n)) (const_le 3 n),const_le ..,const_le ..⟩
  | fromReg j src => exact envelope_join (range_bound (exact_bound 1 0 0 n) le_rfl) (exact_bound ..)
  | assign j a x => exact envelope_join (x.encloses n) (envelope_join (access_bound ..) (exact_bound ..))
  | compare o x y => exact envelope_join (x.encloses n) (envelope_join (y.encloses n) (exact_bound ..))
  | mask a b => exact access_bound ..
  | seq _ _ ip iq => exact envelope_join ip iq
  | branch p q ip iq =>
    have h := envelope_join ip iq
    exact ⟨(show 1+max (p.fee n).steps (q.fee n).steps ≤ 1+(p.fee n).steps+(q.fee n).steps by omega).trans h.1,
      (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans h.2.1,(max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans h.2.2⟩
  | range _ _ b p ih => exact range_bound ih (b.le n)

namespace Caller

private theorem test_degrees : testPhase.envelope.work.deg ≤ 5 ∧ testPhase.envelope.arith.deg ≤ 3 ∧
    (testPhase.envelope.calls.deg ≤ 2 ∨ testPhase.envelope.calls.coef=0) := by decide

set_option maxRecDepth 8192 in
private theorem step_degrees : stepPhase.envelope.work.deg ≤ 5 ∧ stepPhase.envelope.arith.deg ≤ 3 ∧
    stepPhase.envelope.calls.deg ≤ 2 := by decide

private theorem output_degrees : output.envelope.work.deg ≤ 5 ∧ output.envelope.arith.deg ≤ 3 ∧
    (output.envelope.calls.deg ≤ 2 ∨ output.envelope.calls.coef=0) := by decide

end Caller

private def Kernel.rWrites : Kernel → Finset ℕ
  | .assign j .. => {j}
  | .value => {0}
  | .seq p q | .branch p q => p.rWrites ∪ q.rWrites
  | .range _ ri _ p => insert ri p.rWrites
  | _ => ∅

private def Kernel.iWrites : Kernel → Finset ℕ
  | .fromReg j _ => {j}
  | .seq p q | .branch p q => p.iWrites ∪ q.iWrites
  | .range j _ _ p => insert j p.iWrites
  | _ => ∅

private def Kernel.tagsWritten : Kernel → Bool
  | .tag => true
  | .seq p q | .branch p q => p.tagsWritten || q.tagsWritten
  | .range _ _ _ p => p.tagsWritten
  | _ => false

private def Kernel.maskWritten : Kernel → Bool
  | .mask .. => true
  | .seq p q | .branch p q => p.maskWritten || q.maskWritten
  | .range _ _ _ p => p.maskWritten
  | _ => false

private structure Frame (p : Kernel) (m z : Files) : Prop where
  rat : ∀ j ∉ p.rWrites, z.rat j = m.rat j
  idx : ∀ j ∉ p.iWrites, z.index j = m.index j
  tags : p.tagsWritten = false → z.tags = m.tags
  mask : p.maskWritten = false → z.mask = m.mask

private theorem Frame.join {p q r : Kernel} {m z y : Files} (hp : Frame p m z) (hq : Frame q z y)
    (er : r.rWrites = p.rWrites ∪ q.rWrites) (ei : r.iWrites = p.iWrites ∪ q.iWrites)
    (et : r.tagsWritten = (p.tagsWritten || q.tagsWritten)) (em : r.maskWritten = (p.maskWritten || q.maskWritten)) :
    Frame r m y := by
  refine ⟨fun j hj ↦ ?_,fun j hj ↦ ?_,fun ht ↦ ?_,fun hm ↦ ?_⟩
  · simp only [er,Finset.mem_union,not_or] at hj
    exact (hq.rat j hj.2).trans (hp.rat j hj.1)
  · simp only [ei,Finset.mem_union,not_or] at hj
    exact (hq.idx j hj.2).trans (hp.idx j hj.1)
  · simp only [et,Bool.or_eq_false_iff] at ht
    exact (hq.tags ht.2).trans (hp.tags ht.1)
  · simp only [em,Bool.or_eq_false_iff] at hm
    exact (hq.mask hm.2).trans (hp.mask hm.1)

private theorem Frame.id (p : Kernel) (m : Files) : Frame p m m :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

private theorem states_frame {p : Kernel} (next : Files → Files) (m : Files) (idx ri : ℕ)
    (b : Extent) (N : ℕ) (keep : ∀ m, Frame p m (next m)) (i : ℕ) :
    Frame (.range idx ri b p) m (states next m idx ri N i) := by
  let r := Kernel.range idx ri b p
  have extend (x z : Files) (h : Frame r m x) (g : Frame p x z) (l : ℕ) : Frame r m (loopStore z idx ri l N) := by
    refine ⟨fun j hj ↦ ?_,fun j hj ↦ ?_,fun ht ↦ (g.tags ht).trans (h.tags ht),fun hm ↦ (g.mask hm).trans (h.mask hm)⟩
    · have hh := hj; change j ∉ insert ri p.rWrites at hh
      simp only [Finset.mem_insert,not_or] at hh
      change ((z.setIdx idx l false).put ri 0 _).rat j = m.rat j
      rw [put_other _ hh.1]
      exact (g.rat _ hh.2).trans (h.rat _ hj)
    · have hh := hj; change j ∉ insert idx p.iWrites at hh
      simp only [Finset.mem_insert,not_or] at hh
      change Function.update z.index idx l j = m.index j
      rw [Function.update_of_ne hh.1]
      exact (g.idx _ hh.2).trans (h.idx _ hj)
  induction i with
  | zero => exact extend _ _ (Frame.id ..) (Frame.id ..) 0
  | succ i ih => exact extend _ _ ih (keep _) (i+1)

private theorem Kernel.frame (f : ValueFunction n) (p : Kernel) (m : Files) : Frame p m (p.eval f m) := by
  induction p generalizing m with
  | skip => exact Frame.id ..
  | flag | compare => exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  | mask a b => exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl,by simp [Kernel.maskWritten]⟩
  | tag => exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,by simp [Kernel.tagsWritten],fun _ ↦ rfl⟩
  | assign j a x => exact ⟨fun k hk ↦ put_other _ (by simpa [Kernel.rWrites] using hk) ..,
      fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  | value => exact ⟨fun k hk ↦ put_other _ (by simpa [Kernel.rWrites] using hk) ..,
      fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  | fromReg j src =>
    exact ⟨fun _ _ ↦ rfl,fun k hk ↦ Function.update_of_ne (by simpa [Kernel.iWrites] using hk) ..,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  | seq p q ip iq => exact (ip m).join (iq _) rfl rfl rfl rfl
  | branch p q ip iq =>
    unfold Kernel.eval
    split
    · exact (ip m).join (Frame.id q _) rfl rfl rfl rfl
    · exact (Frame.id p m).join (iq m) rfl rfl rfl rfl
  | range idx ri b p ih => exact states_frame _ m idx ri b _ ih _

private def Kernel.disciplined : Kernel → Prop
  | .seq p q | .branch p q => p.disciplined ∧ q.disciplined
  | .range j ri _ p => j ∉ p.iWrites ∧ ri ∉ p.rWrites ∧ p.disciplined
  | _ => True

private def Dimensions (n : ℕ) (m : Files) :=
  (∀ b : Extent, m.rat b.reg 0 = b.val n) ∧ m.rat 9 0=1

private def RetainsDims (p : Kernel) := (∀ b : Extent, b.reg ∉ p.rWrites) ∧ 9 ∉ p.rWrites

private theorem Frame.dims {p : Kernel} {m z : Files} (h : Frame p m z) (keep : RetainsDims p)
    (hm : Dimensions n m) : Dimensions n z :=
  ⟨fun b ↦ (congrFun (h.rat _ (keep.1 b)) 0).trans (hm.1 b),(congrFun (h.rat _ keep.2) 0).trans hm.2⟩

private theorem retains_sub {p q : Kernel} (h : RetainsDims p) (sub : q.rWrites ⊆ p.rWrites) :
    RetainsDims q := ⟨fun b hb ↦ h.1 b (sub hb),fun hb ↦ h.2 (sub hb)⟩

private theorem states_idx (next : Files → Files) (m : Files) (j ri N i : ℕ) :
    (states next m j ri N i).index j = i ∧ (states next m j ri N i).rat ri 0 = i := by
  cases i <;> simp [states,loopStore,packFlag,Files.setIdx,Files.put]

private def Kernel.legal (f : ValueFunction n) (B : ℕ) : Kernel → Files → Prop
  | .assign _ _ x, m => x.safe B m
  | .compare _ x y, m => x.safe B m ∧ y.safe B m
  | .value, m => RationalTape.ratSize (f (m.query n)) ≤ B
  | .fromReg _ src, m => ∃ N ≤ 2*(n+1), m.rat src 0=N
  | .seq p q, m => p.legal f B m ∧ q.legal f B (p.eval f m)
  | .branch p q, m => if m.flag then p.legal f B m else q.legal f B m
  | .range idx ri b p, m => ∀ i < b.val n, p.legal f B (states (p.eval f) m idx ri (b.val n) i)
  | _, _ => True

private theorem Kernel.safe_of_legal (f : ValueFunction n) {B : ℕ} (sz : ∀ i≤2*(n+1), RationalTape.ratSize (i:ℚ) ≤ B)
    (p : Kernel) (keep : RetainsDims p) (disc : p.disciplined) (m : Files) (dm : Dimensions n m)
    (leg : p.legal f B m) : p.safe f B m := by
  induction p generalizing m with
  | skip | tag | flag | compare | assign | value | mask => exact leg
  | fromReg j src =>
    obtain ⟨i,hi,e⟩ := leg
    exact ⟨i,hi,e,dm.2,sz _ hi⟩
  | seq p q ip iq =>
    have kp := retains_sub keep (Finset.subset_union_left (s₁:=p.rWrites) (s₂:=q.rWrites))
    have kq := retains_sub keep (Finset.subset_union_right (s₁:=p.rWrites) (s₂:=q.rWrites))
    exact ⟨ip kp disc.1 _ dm leg.1,iq kq disc.2 _ ((p.frame f m).dims kp dm) leg.2⟩
  | branch p q ip iq =>
    have kp := retains_sub keep (Finset.subset_union_left (s₁:=p.rWrites) (s₂:=q.rWrites))
    have kq := retains_sub keep (Finset.subset_union_right (s₁:=p.rWrites) (s₂:=q.rWrites))
    cases h : m.flag <;> simp only [Kernel.safe,Kernel.legal,h,Bool.false_eq_true,↓reduceIte] at leg ⊢
    · exact iq kq disc.2 m dm leg
    · exact ip kp disc.1 m dm leg
  | range idx ri b p ih =>
    have kp := retains_sub (q:=p) keep (Finset.subset_insert ..)
    refine ⟨dm.1 b,fun i hi ↦ ?_⟩
    let s := states (p.eval f) m idx ri (b.val n) i
    have dms : Dimensions n s := (states_frame (p.eval f) m idx ri b _ (p.frame f) i).dims keep dm
    have dz := (p.frame f s).dims kp dms
    have ids := states_idx (p.eval f) m idx ri (b.val n) i
    exact ⟨ih kp disc.2.2 s dms (leg i hi),((p.frame f s).idx _ disc.1).trans ids.1,
      (congrFun ((p.frame f s).rat _ disc.2.1) 0).trans ids.2,dz.1 b,dz.2,sz _ (hi.trans_le (b.le n))⟩

private instance (a : Address) : Decidable a.regular := by
  induction a with
  | zero | one => exact isTrue trivial
  | plus a b ia ib | times _ b ib =>
    unfold Address.regular
    infer_instance

private instance (a : Address) : Decidable a.valid := by unfold Address.valid; infer_instance

private instance (e : Expr) (lo : ℕ) : Decidable (e.valid lo) := by
  induction e with
  | lit => exact isTrue trivial
  | read j a => exact instDecidableAnd
  | field _ a b ia ib => exact instDecidableAnd

private instance (p : Kernel) (tmp : ℕ) : Decidable (p.valid tmp) := by
  induction p <;> unfold Kernel.valid <;> infer_instance

private instance (p : Kernel) : Decidable p.disciplined := by
  induction p <;> unfold Kernel.disciplined <;> infer_instance

private theorem retainsDims_of_fixed (p : Kernel)
    (h : 5 ∉ p.rWrites ∧ 8 ∉ p.rWrites ∧ 10 ∉ p.rWrites ∧ 9 ∉ p.rWrites) : RetainsDims p := by
  exact ⟨fun b ↦ by cases b <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1,h.2.2.2⟩

namespace Caller

private theorem test_valid : testPhase.valid tmpReg ∧ testPhase.disciplined := by decide
private theorem test_dims : RetainsDims testPhase := retainsDims_of_fixed _ (by decide)
private theorem output_valid : output.valid tmpReg ∧ output.disciplined := by decide
private theorem output_dims : RetainsDims output := retainsDims_of_fixed _ (by decide)
set_option maxRecDepth 8192 in
private theorem step_valid : stepPhase.valid tmpReg ∧ stepPhase.disciplined := by decide
set_option maxRecDepth 8192 in
private theorem step_dims : RetainsDims stepPhase := retainsDims_of_fixed _ (by decide)

private theorem ix_val (m : Files) (j : ℕ) : (ix j).val m.ctrl = m.index j := by
  simp [ix,Address.val,Files.ctrl]

private theorem addressMul_val (r : ℕ → ℕ) (a b : Address) :
    (AddressMul a b).val r = a.val r * b.val r := by
  induction a with
  | zero | one => simp [AddressMul,Address.val]
  | plus a c ia ic => simp [AddressMul,Address.val,ia,ic,Nat.add_mul]
  | times j a ia => simp [AddressMul,Address.val,ia,Nat.mul_assoc]

private theorem grid_val (m : Files) (a b w : Address) :
    (grid a b w).val m.ctrl = a.val m.ctrl * w.val m.ctrl + b.val m.ctrl := by
  simp [grid,Address.val,addressMul_val]

private def scan (f : ValueFunction n) (j : ℕ) (b : Extent) (p : Kernel) (m : Files) (i : ℕ) :=
  states (p.eval f) m j (120+j) (b.val n) i

private theorem scan_control (f : ValueFunction n) (j b p m i) :
    (scan f j b p m i).index j = i ∧ (scan f j b p m i).rat (120+j) 0 = i := states_idx ..

private theorem scan_ind {f : ValueFunction n} {j b p m} (P : ℕ → Files → Prop)
    (start : P 0 (loopStore m j (120+j) 0 (b.val n)))
    (step : ∀ i < b.val n, let s := scan f j b p m i; P i s →
      P (i+1) (loopStore (p.eval f s) j (120+j) (i+1) (b.val n))) {i : ℕ} (hi : i ≤ b.val n) :
    P i (scan f j b p m i) := by
  induction i with
  | zero => exact start
  | succ i ih => exact step i hi (ih (Nat.le_of_succ_le hi))

private theorem scan_frame (f : ValueFunction n) (j b p m i) :
    Frame (each j b p) m (scan f j b p m i) := states_frame _ m j _ b _ (p.frame f) i

private theorem loop_r {m : Files} {j ri k : ℕ} (h : k≠ri) (i N) :
    (loopStore m j ri i N).rat k = m.rat k := put_other _ h ..

private theorem keepR (f : ValueFunction n) (p : Kernel) (m : Files) (j : ℕ) (hj : j∉p.rWrites) :
    (p.eval f m).rat j = m.rat j := (p.frame f m).rat j hj

private theorem keepI (f : ValueFunction n) (p : Kernel) (m : Files) (j : ℕ) (hj : j∉p.iWrites) :
    (p.eval f m).index j = m.index j := (p.frame f m).idx j hj

private theorem scanR (f : ValueFunction n) (j b p m i k) (h : k∉(each j b p).rWrites) :
    (scan f j b p m i).rat k = m.rat k := (scan_frame f j b p m i).rat k h

private theorem scanI (f : ValueFunction n) (j b p m i k) (h : k∉(each j b p).iWrites) :
    (scan f j b p m i).index k = m.index k := (scan_frame f j b p m i).idx k h

private theorem put_at (m : Files) (j a : ℕ) (x : ℚ) (k : ℕ) :
    (m.put j a x).rat j k = if k=a then x else m.rat j k := by simp [Files.put,Function.update_apply]

private theorem cmds_nil (f : ValueFunction n) (m : Files) : (cmds []).eval f m = m := rfl
private theorem cmds_cons (f : ValueFunction n) (m : Files) (p : Kernel) (l : List Kernel) :
    (cmds (p::l)).eval f m = (cmds l).eval f (p.eval f m) := rfl

private theorem eval_if (f : ValueFunction n) (m : Files) (op : RationalTape.Test) (x y : Expr)
    (a b : Kernel) :
    (iteK op x y a b).eval f m =
    let m' := packFlag m (op.value (x.value m) (y.value m))
    if m'.flag then a.eval f m' else b.eval f m' := rfl

private def indicator (p : Prop) : ℚ := by classical exact if p then 1 else 0

private def hit (m : Files) (n u v r : ℕ) : Prop :=
  (r:ℚ) < m.rat 1 0 ∧ m.rat 3 (r*n+u) < m.rat 3 (r*n+v)

private def adjCell (m : Files) (n u v : ℕ) := indicator (∃ r<n, hit m n u v r)

private theorem graph_hit (f : ValueFunction n) (m : Files) {u v r : ℕ}
    (hm : m.index 0=n) (hu : m.index 1=u) (hv : m.index 2=v) (hr : m.index 3=r)
    (hnum : m.rat 123 0=r) :
    (graphHit.eval f m).rat 11 = if hit m n u v r then
      Function.update (m.rat 11) (u*n+v) 1 else m.rat 11 := by
  classical
  by_cases h₁ : (r:ℚ)<m.rat 1 0 <;> by_cases h₂ : m.rat 3 (r*n+u)<m.rat 3 (r*n+v) <;>
    simp [graphHit,whenK,iteK,Kernel.eval,idx,reg,rank,data,Expr.value,Address.val,grid_val,
      ix_val,nr,put,one,RationalTape.Test.value,RationalTape.Literal.value,packFlag,Files.put,hm,hu,hv,hr,hnum,h₁,h₂,hit]

private theorem graph_cell (f : ValueFunction n) (m : Files) {u v : ℕ}
    (hm : m.index 0=n) (hu : m.index 1=u) (hv : m.index 2=v) :
    (graphCell.eval f m).rat 11 = Function.update (m.rat 11) (u*n+v) (adjCell m n u v) := by
  classical
  let key := u*n+v
  let start := packFlag (m.put 11 key 0) false
  have e0 : (put 11 (grid (ix 1) (ix 2) nr) zero).eval f m = start := by
    simp [put,Kernel.eval,grid_val,ix_val,nr,zero,Expr.value,RationalTape.Literal.value,start,key,hm,hu,hv]
  let val (i : ℕ) := indicator (∃ r < i, hit m n u v r)
  let P := fun i (z : Files) ↦ z.rat 11 = Function.update (m.rat 11) key (val i)
  have base : P 0 (loopStore start 3 123 0 n) := by
    dsimp only [P]; rw [loop_r (by decide : 11≠123)]
    simp [start,val,indicator,packFlag,Files.put]
  have step (i : ℕ) (hi : i<n) : let z := scan f 3 .vertices graphHit start i
      P i z → P (i+1) (loopStore (graphHit.eval f z) 3 123 (i+1) n) := by
    dsimp only
    let z := scan f 3 .vertices graphHit start i
    intro ih
    have hdim (j) (hh : j∉(each 3 .vertices graphHit).iWrites) : z.index j = m.index j :=
      scanI f 3 .vertices graphHit start i j hh
    have hmem (j) (hh : j∉(each 3 .vertices graphHit).rWrites) (hj : j≠11) : z.rat j = m.rat j :=
      (scanR f 3 .vertices graphHit start i j hh).trans (put_other _ hj ..)
    have ids := scan_control f 3 .vertices graphHit start i
    have hh := graph_hit f z ((hdim 0 (by decide)).trans hm) ((hdim 1 (by decide)).trans hu)
      ((hdim 2 (by decide)).trans hv) ids.1 ids.2
    have hitEq : hit z n u v i ↔ hit m n u v i := by
      simp only [hit,hmem 1 (by decide) (by decide),hmem 3 (by decide) (by decide)]
    change z.rat 11 = _ at ih
    change (loopStore (graphHit.eval f z) 3 123 (i+1) n).rat 11 = _
    rw [loop_r (by decide : 11≠123),hh]
    simp only [hitEq]
    by_cases h : hit m n u v i
    · have hnew : ∃ r < i+1, hit m n u v r := ⟨i,by omega,h⟩
      simp only [h,if_true,ih,key,val,indicator,hnew,Function.update_idem]
    · have he : (∃ r < i+1, hit m n u v r) ↔ ∃ r < i, hit m n u v r := by
        constructor
        · rintro ⟨r,hr,hv⟩
          have ne : r≠i := fun e ↦ h (e ▸ hv)
          exact ⟨r,by omega,hv⟩
        · rintro ⟨r,hr,hv⟩; exact ⟨r,by omega,hv⟩
      by_cases hx : ∃ r < i, hit m n u v r <;> simp only [h,if_false,ih,val,indicator,he,hx,if_true]
  have out := scan_ind (f:=f) (j:=3) (b:=.vertices) (p:=graphHit) (m:=start) P base step (le_refl n)
  simpa only [P,key,val,adjCell,graphCell,cmds_cons,cmds_nil,e0,each,Kernel.eval,scan,Extent.val] using out

private theorem address_eq {u v i j n : ℕ} (hv : v<n) (hj : j<n) :
    (u*n+v=i*n+j) ↔ u=i ∧ v=j := by
  constructor
  · intro h
    have e := congrArg (fun k ↦ k%n) h
    simp [Nat.add_mod,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hj] at e
    have he : u*n=i*n := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_right (lt_of_le_of_lt (Nat.zero_le _) hj) he,e⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem graph_row (f : ValueFunction n) (m : Files) {u : ℕ} (hn : m.index 0=n) (hu : m.index 1=u)
    (x y : ℕ) (hy : y<n) :
    (graphRow.eval f m).rat 11 (x*n+y) = if x=u then adjCell m n x y else m.rat 11 (x*n+y) := by
  classical
  let P := fun i (s : Files) ↦ s.rat 11 (x*n+y) =
    if x=u ∧ y < i then adjCell m n x y else m.rat 11 (x*n+y)
  have base : P 0 (loopStore m 2 122 0 n) := by simp [P,loop_r (by decide : 11≠122)]
  have step (i : ℕ) (hi : i<n) : let z := scan f 2 .vertices graphCell m i
      P i z → P (i+1) (loopStore (graphCell.eval f z) 2 122 (i+1) n) := by
    dsimp only
    let z := scan f 2 .vertices graphCell m i
    intro ih
    have hn' : z.index 0=n := (scanI f 2 .vertices graphCell m i 0 (by decide)).trans hn
    have hu' : z.index 1=u := (scanI f 2 .vertices graphCell m i 1 (by decide)).trans hu
    have e := graph_cell f z hn' hu' (scan_control ..).1
    have old (j) (hj : j∉(each 2 .vertices graphCell).rWrites) : z.rat j = m.rat j := scanR f _ _ _ m i j hj
    have ea : adjCell z n u i = adjCell m n u i := by
      simp only [adjCell,hit,old 1 (by decide),old 3 (by decide)]
    change z.rat 11 (x*n+y) = _ at ih
    change (loopStore (graphCell.eval f z) 2 122 (i+1) n).rat 11 (x*n+y) = _
    rw [loop_r (by decide : 11≠122),e,ea,Function.update_apply]
    simp only [address_eq hy hi]
    by_cases h : x=u <;> by_cases he : y=i <;> simp_all [P] <;>
      split_ifs <;> first | rfl | omega
  have out := scan_ind (f:=f) (j:=2) (b:=.vertices) (p:=graphCell) (m:=m) P base step (le_refl n)
  simpa only [P,hy,and_true,graphRow,each,Kernel.eval,scan,Extent.val] using out

private theorem graph_result (f : ValueFunction n) (m : Files) (hn : m.index 0=n) (x y : Fin n) :
    (buildGraph.eval f m).rat 11 (x.val*n+y.val) = adjCell m n x.val y.val := by
  classical
  let P := fun i (s : Files) ↦ s.rat 11 (x.val*n+y.val) =
    if x.val < i then adjCell m n x.val y.val else m.rat 11 (x.val*n+y.val)
  have base : P 0 (loopStore m 1 121 0 n) := by simp [P,loop_r (by decide : 11≠121)]
  have step (i : ℕ) (hi : i<n) : let z := scan f 1 .vertices graphRow m i
      P i z → P (i+1) (loopStore (graphRow.eval f z) 1 121 (i+1) n) := by
    dsimp only
    let z := scan f 1 .vertices graphRow m i
    intro ih
    have hn' : z.index 0=n := (scanI f 1 .vertices graphRow m i 0 (by decide)).trans hn
    have e := graph_row f z hn' (scan_control ..).1 x.val y.val y.isLt
    have old (j) (hj : j∉(each 1 .vertices graphRow).rWrites) : z.rat j = m.rat j := scanR f _ _ _ m i j hj
    have ea : adjCell z n x.val y.val = adjCell m n x.val y.val := by
      simp only [adjCell,hit,old 1 (by decide),old 3 (by decide)]
    change z.rat 11 (x.val*n+y.val) = _ at ih
    change (loopStore (graphRow.eval f z) 1 121 (i+1) n).rat 11 (x.val*n+y.val) = _
    rw [loop_r (by decide : 11≠121),e,ea,ih]
    split_ifs <;> first | rfl | omega
  have out := scan_ind (f:=f) (j:=1) (b:=.vertices) (p:=graphRow) (m:=m) P base step (le_refl n)
  simpa only [P,x.isLt,↓reduceIte,buildGraph,each,Kernel.eval,scan,Extent.val] using out

private theorem adjCell_arc {f : ValueFunction n} {w : Mixture n} {m : Files}
    (showing : displays f w (m.pack n)) (small : w.support.card ≤ max 1 n) (u v : Fin n) :
    adjCell m n u.val v.val = indicator (Arc w u v) := by
  classical
  obtain ⟨hc,_,row,hr⟩ := showing
  change m.rat 1 0 = _ at hc
  unfold adjCell
  apply congrArg indicator
  apply propext
  constructor
  · rintro ⟨j,_,h⟩
    obtain ⟨hcount,hlt⟩ := h
    rw [hc] at hcount
    have hj : j < w.support.card := by exact_mod_cast hcount
    let i : Fin w.support.card := ⟨j,hj⟩
    have h1 := (hr i).2 u
    have h2 := (hr i).2 v
    change m.rat 3 (j*n+u.val) = _ at h1
    change m.rat 3 (j*n+v.val) = _ at h2
    rw [h1,h2] at hlt
    exact ⟨_,(row i).property,by exact_mod_cast hlt⟩
  · rintro ⟨o,ho,hov⟩
    let j := row.symm ⟨o,ho⟩
    have hn : 1≤n := by have := u.isLt; omega
    have hj := j.isLt.trans_le ((max_eq_right hn) ▸ small)
    refine ⟨j.val,hj,?_,?_⟩
    · rw [hc]; exact_mod_cast j.isLt
    · have a := (hr j).2 u
      have b := (hr j).2 v
      change m.rat 3 (j.val*n+u.val) = _ at a
      change m.rat 3 (j.val*n+v.val) = _ at b
      rw [a,b]; simpa [j] using (show ((o u).val : ℚ) < (o v).val by exact_mod_cast hov)

/-- A sweep writing only its current entry leaves the other coordinates
untouched and fills every visited entry with the prescribed value. -/
private theorem sweep {f : ValueFunction n} (j : ℕ) (b : Extent) (p : Kernel) (m : Files)
    (file : ℕ) (hfile : file≠120+j) (v : ℕ → ℚ)
    (body : ∀ i < b.val n, let s := scan f j b p m i
      ; (p.eval f s).rat file = Function.update (s.rat file) i (v i)) (x : ℕ) :
    ((each j b p).eval f m).rat file x = if x < b.val n then v x else m.rat file x := by
  let P := fun i (s : Files) ↦ s.rat file x = if x < i then v x else m.rat file x
  have base : P 0 (loopStore m j (120+j) 0 (b.val n)) := by simp [P,loop_r hfile]
  apply scan_ind (f:=f) (j:=j) (b:=b) (p:=p) (m:=m) P base _ (Nat.le_refl (b.val n))
  intro i hi
  dsimp only
  intro ih
  change (loopStore _ _ _ _ _).rat file x = _
  rw [loop_r hfile,body i hi,Function.update_apply]
  change (scan f j b p m i).rat file x = _ at ih
  rw [ih]
  by_cases e : x=i
  · subst x; simp
  · have he : x < i+1 ↔ x < i := by omega
    simp [e,he]

private theorem initial_dist (f : ValueFunction n) (m : Files) (hn : m.rat 5 0=n) (v : Fin n) :
    ((each 2 .vertices initialDistCell).eval f m).rat 12 v.val =
      if 0 < m.rat 4 v.val then 0 else (n:ℚ) := by
  let val := fun i => if 0 < m.rat 4 i then (0:ℚ) else n
  have h := sweep (f:=f) 2 .vertices initialDistCell m 12 (by decide) val (fun i _ ↦ by
    let z := scan f 2 .vertices initialDistCell m i
    have ix' : z.index 2 = i := (scan_control ..).1
    have hc : z.rat 4 = m.rat 4 := scanR _ _ _ _ _ _ _ (by decide)
    have hd : z.rat 5 0=n := (congrFun (scanR f 2 .vertices initialDistCell m i 5 (by decide)) 0).trans hn
    change (initialDistCell.eval f z).rat 12 = Function.update (z.rat 12) i (val i)
    by_cases h : 0<m.rat 4 i <;>
      simp [initialDistCell,iteK,Kernel.eval,coord,data,reg,put,Expr.value,ix_val,Address.val,
        zero,RationalTape.Literal.value,RationalTape.Test.value,packFlag,Files.put,ix',hc,hd,h,val]) v.val
  simpa [Extent.val,v.isLt,val] using h

private def nextPrefix (m : Files) (n v : ℕ) : ℕ → ℚ
  | 0 => m.rat 12 v
  | i+1 => let old := nextPrefix m n v i
      if m.rat 11 (i*n+v)=1 then min old (m.rat 12 i+1) else old

private theorem nextPrefix_congr {m z : Files} (h1 : z.rat 11=m.rat 11) (h2 : z.rat 12=m.rat 12) (n v i) :
    nextPrefix z n v i = nextPrefix m n v i := by
  induction i with
  | zero => simp [nextPrefix,h2]
  | succ i ih => simp [nextPrefix,h1,h2,ih]

private theorem relax_edge (f : ValueFunction n) (m : Files) {u v : ℕ} (hn : m.index 0=n)
    (hu : m.index 1=u) (hv : m.index 2=v) :
    (relaxEdge.eval f m).rat 13 = Function.update (m.rat 13) v
      (if m.rat 11 (u*n+v)=1 then min (m.rat 13 v) (m.rat 12 u+1) else m.rat 13 v) := by
  by_cases he : m.rat 11 (u*n+v)=1 <;> by_cases hlt : m.rat 12 u+1 < m.rat 13 v <;>
    simp [relaxEdge,whenK,iteK,Kernel.eval,adj,dist,data,show ∀ (a b : Expr) m, (a+b).value m = a.value m + b.value m from fun _ _ _ ↦ rfl,Expr.value,grid_val,ix_val,nr,
      put,one,RationalTape.Test.value,RationalTape.Literal.value,RationalTape.FieldOp.value,packFlag,Files.put,hn,hu,hv,he,hlt,
      min_def,Function.update_eq_self] <;> split_ifs <;> first | rfl | linarith

private theorem relax_vertex (f : ValueFunction n) (m : Files) {v : ℕ} (hn : m.index 0=n)
    (hv : m.index 2=v) :
    (relaxVertex.eval f m).rat 13 = Function.update (m.rat 13) v (nextPrefix m n v n) := by
  let start := packFlag (m.put 13 v (m.rat 12 v)) false
  have e0 : (put 13 (ix 2) (dist (ix 2))).eval f m = start := by
    simp [put,dist,data,Kernel.eval,Expr.value,ix_val,hv,start]
  let P := fun i (z : Files) ↦ z.rat 13 = Function.update (m.rat 13) v (nextPrefix m n v i)
  have base : P 0 (loopStore start 1 121 0 n) := by
    simp [P,loop_r (by decide : 13≠121),start,packFlag,Files.put,nextPrefix]
  have step (i : ℕ) (_hi : i<n) : let z := scan f 1 .vertices relaxEdge start i
      P i z → P (i+1) (loopStore (relaxEdge.eval f z) 1 121 (i+1) n) := by
    dsimp only
    let z := scan f 1 .vertices relaxEdge start i
    intro ih
    have old (j) (h : j∉(each 1 .vertices relaxEdge).rWrites) (hn : j≠13) : z.rat j=m.rat j :=
      (scanR f 1 .vertices relaxEdge start i j h).trans (put_other _ hn ..)
    have hn' : z.index 0=n := (scanI f 1 .vertices relaxEdge start i 0 (by decide)).trans hn
    have hv' : z.index 2=v := (scanI f 1 .vertices relaxEdge start i 2 (by decide)).trans hv
    have edge := relax_edge f z hn' (scan_control ..).1 hv'
    change z.rat 13 = _ at ih
    change (loopStore (relaxEdge.eval f z) 1 121 (i+1) n).rat 13 = _
    rw [loop_r (by decide : 13≠121),edge,ih,old 11 (by decide) (by decide),old 12 (by decide) (by decide)]
    simp [nextPrefix]
  have out := scan_ind (f:=f) (j:=1) (b:=.vertices) (p:=relaxEdge) (m:=start) P base step (le_refl n)
  simpa only [P,relaxVertex,cmds_cons,cmds_nil,e0,each,Kernel.eval,scan,Extent.val] using out

private theorem round_result (f : ValueFunction n) (m : Files) (hn : m.index 0=n) (v : Fin n) :
    (relaxRound.eval f m).rat 12 v.val = nextPrefix m n v.val n := by
  let p := each 2 .vertices relaxVertex
  let z := p.eval f m
  have hr (x : Fin n) : z.rat 13 x.val = nextPrefix m n x.val n := by
    have h := sweep (f:=f) 2 .vertices relaxVertex m 13 (by decide) (fun i ↦ nextPrefix m n i n)
      (fun i _ ↦ by
        let s := scan f 2 .vertices relaxVertex m i
        have hn' : s.index 0=n := (scanI f 2 .vertices relaxVertex m i 0 (by decide)).trans hn
        have h1 : s.rat 11=m.rat 11 := scanR _ _ _ _ _ _ _ (by decide)
        have h2 : s.rat 12=m.rat 12 := scanR _ _ _ _ _ _ _ (by decide)
        have h := relax_vertex f s hn' (scan_control ..).1
        rwa [nextPrefix_congr h1 h2] at h) x.val
    simpa only [Extent.val,x.isLt,↓reduceIte] using h
  have h := sweep (f:=f) 2 .vertices commitDist z 12 (by decide) (z.rat 13) (fun i _ ↦ by
    let s := scan f 2 .vertices commitDist z i
    have h1 : s.rat 13=z.rat 13 := scanR _ _ _ _ _ _ _ (by decide)
    have hi : s.index 2 = i := (scan_control ..).1
    change (commitDist.eval f s).rat 12 = Function.update (s.rat 12) i (z.rat 13 i)
    simp [commitDist,put,data,Kernel.eval,Expr.value,ix_val,hi,packFlag,Files.put,h1]) v.val
  simp only [Extent.val,v.isLt,↓reduceIte] at h
  exact h.trans (hr v)

private theorem le_prefix_iff (m : Files) (n v i : ℕ) (q : ℚ) :
    q ≤ nextPrefix m n v i ↔ q ≤ m.rat 12 v ∧
    ∀ j < i, m.rat 11 (j*n+v)=1 → q ≤ m.rat 12 j+1 := by
  induction i with
  | zero => simp [nextPrefix]
  | succ i ih =>
    have every (P : ℕ → Prop) : (∀ j < i+1, P j) ↔ (∀ j < i, P j) ∧ P i := by
      constructor
      · intro h; exact ⟨fun j hj ↦ h j (by omega),h _ (by omega)⟩
      · rintro ⟨h,hp⟩ j hj
        by_cases he : j=i
        · exact he ▸ hp
        · exact h _ (by omega)
    rw [every (fun j ↦ m.rat 11 (j*n+v)=1 → q ≤ m.rat 12 j+1)]
    by_cases h : m.rat 11 (i*n+v)=1 <;> simp [nextPrefix,h,ih,and_assoc]

private def clipped (n k d : ℕ) := if d≤k then d else n

private theorem relax_clipped {f : ValueFunction n} {w : Mixture n} (m : Files) (k : ℕ)
    (edges : ∀ u v : Fin n, m.rat 11 (u.val*n+v.val) = indicator (Arc w u v))
    (vals : ∀ u : Fin n, m.rat 12 u.val = clipped n k (distance f w u)) (v : Fin n) :
    nextPrefix m n v.val n = clipped n (k+1) (distance f w v) := by
  classical
  let d := distance f w
  have lower (u : Fin n) : d u ≤ n := distance_le_n f w u
  have hclip (u : Fin n) : clipped n (k+1) (d u) ≤ clipped n k (d u) := by
    unfold clipped; split_ifs <;> first | omega | exact lower _
  have hle : (clipped n (k+1) (d v) : ℚ) ≤ nextPrefix m n v.val n := by
    apply (le_prefix_iff ..).mpr
    refine ⟨by rw [vals]; exact_mod_cast hclip v,?_⟩
    intro j hj ha
    let u : Fin n := ⟨j,hj⟩
    have huv : Arc w u v := by
      by_contra h
      have he := edges u v
      simp [indicator,h,u,ha] at he
    have dd : d v ≤ d u+1 := distance_le_step huv
    rw [show m.rat 12 j = _ from vals u]
    have hh : clipped n (k+1) (d v) ≤ clipped n k (d u)+1 := by
      unfold clipped; split_ifs <;> have := lower v <;> omega
    exact_mod_cast hh
  apply le_antisymm _ hle
  obtain ⟨init,edgesLe⟩ := (le_prefix_iff m n v.val n _).mp (le_refl _)
  rw [vals] at init
  change nextPrefix m n v.val n ≤ (clipped n k (d v) : ℚ) at init
  by_cases h : d v ≤ k
  · simpa [clipped,h,show d v ≤ k+1 by omega] using init
  by_cases hh : d v = k+1 ∧ d v < n
  · obtain ⟨u,arc,dp⟩ := distance_pred hh.1 hh.2
    have he := edgesLe u.val u.isLt (by simp [edges,indicator,arc])
    rw [vals,dp] at he
    simpa [clipped,hh.1] using he
  · have e : clipped n (k+1) (d v) = clipped n k (d v) := by
      unfold clipped; split_ifs <;> have := lower v <;> omega
    exact e ▸ init

private theorem distances_result {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (hn : m.index 0=n) (nd : m.rat 5 0=n)
    (pt : ∀ v : Fin n, m.rat 4 v.val = point f w v)
    (edges : ∀ u v : Fin n, m.rat 11 (u.val*n+v.val) = indicator (Arc w u v)) (v : Fin n) :
    (distances.eval oracle m).rat 12 v.val = distance f w v := by
  let init := each 2 .vertices initialDistCell
  let m₀ := init.eval oracle m
  let P := fun i (s : Files) ↦ ∀ u : Fin n, s.rat 12 u.val = clipped n i (distance f w u)
  have base : P 0 (loopStore m₀ 4 124 0 n) := by
    intro u
    rw [loop_r (by decide : 12≠124)]
    have h := initial_dist oracle m nd u
    rw [pt] at h
    by_cases e : 0 < point f w u
    · simpa [m₀,init,clipped,e,distance_zero_iff.mpr e] using h
    · have ne : distance f w u ≠ 0 := fun hh ↦ e (distance_zero_iff.mp hh)
      simpa [m₀,init,clipped,e,ne] using h
  have step (i : ℕ) (hi : i<n) : let s := scan oracle 4 .vertices relaxRound m₀ i
      P i s → P (i+1) (loopStore (relaxRound.eval oracle s) 4 124 (i+1) n) := by
    dsimp only
    let s := scan oracle 4 .vertices relaxRound m₀ i
    intro ih u
    have hi0 : s.index 0=n := (scanI oracle 4 .vertices relaxRound m₀ i 0 (by decide)).trans
      ((keepI oracle init m 0 (by decide)).trans hn)
    have ha : s.rat 11=m.rat 11 := (scanR oracle 4 .vertices relaxRound m₀ i 11 (by decide)).trans
      (keepR oracle init m 11 (by decide))
    change (loopStore (relaxRound.eval oracle s) 4 124 (i+1) n).rat 12 u.val = _
    rw [loop_r (by decide : 12≠124),round_result oracle s hi0 u]
    exact relax_clipped s i (fun u v ↦ by rw [ha,edges]) ih u
  have out := scan_ind (f:=oracle) (j:=4) (b:=.vertices) (p:=relaxRound) (m:=m₀) P base step (le_refl n) v
  simpa only [clipped,distance_le_n f w v,↓reduceIte,distances,cmds_cons,cmds_nil,m₀,init,each,
    Kernel.eval,scan,Extent.val] using out

private def optId : Option ℕ → ℚ
  | none => -1
  | some i => i

private def scoreOf (score : ℕ → ℚ) : Option ℕ → ℚ
  | none => -1
  | some i => score i

private def winner (ok : ℕ → Prop) (score : ℕ → ℚ) : ℕ → Option ℕ
  | 0 => none
  | i+1 =>
    let old := winner ok score i
    if ok i ∧ scoreOf score old ≤ score i then some i else old

private def Best (ok : ℕ → Prop) (score : ℕ → ℚ) (k : ℕ) : Option ℕ → Prop
  | none => ∀ j < k, ¬ok j
  | some i => i<k ∧ ok i ∧ ∀ j < k, ok j → score j < score i ∨ (score j=score i ∧ j ≤ i)

private theorem winner_best (ok : ℕ → Prop) (score : ℕ → ℚ) (k : ℕ)
    (hs : ∀ i < k, ok i → -1 ≤ score i) : Best ok score k (winner ok score k) := by
  classical
  induction k with
  | zero => simp [winner,Best]
  | succ k ih =>
    have old := ih (fun j hj ↦ hs _ (hj.trans (Nat.lt_succ_self _)))
    rw [winner]
    cases e : winner ok score k with
    | none =>
      rw [e] at old
      change ∀ j < k, ¬ok j at old
      by_cases h : ok k
      · rw [if_pos ⟨h,hs k (by omega) h⟩]
        refine ⟨by omega,h,fun j hj hok ↦ ?_⟩
        have he : j=k := by by_contra hn; exact old j (by omega) hok
        exact Or.inr ⟨congrArg score he,he.le⟩
      · rw [if_neg (fun hh ↦ h hh.1)]
        intro j hj
        by_cases he : j=k
        · exact he ▸ h
        · exact old j (by omega)
    | some p =>
      rw [e] at old
      obtain ⟨hp,hpOk,top⟩ := old
      split_ifs with h
      · change ok k ∧ score p ≤ score k at h
        refine ⟨by omega,h.1,fun j hj hok ↦ ?_⟩
        by_cases he : j=k
        · exact Or.inr ⟨congrArg score he,he.le⟩
        rcases top j (by omega) hok with lt | ⟨eq,_⟩
        · exact Or.inl (lt.trans_le h.2)
        · rcases lt_or_eq_of_le h.2 with lt | eq'
          · exact Or.inl (eq ▸ lt)
          · exact Or.inr ⟨eq.trans eq',by omega⟩
      · change ¬ (ok k ∧ score p ≤ score k) at h
        refine ⟨by omega,hpOk,fun j hj hok ↦ ?_⟩
        by_cases he : j=k
        · subst j; exact Or.inl (lt_of_not_ge (fun ge ↦ h ⟨hok,ge⟩))
        · exact top j (by omega) hok

private def cand (m : Files) (n j : ℕ) : Prop := m.rat 4 j < 0 ∧ m.rat 12 j < n
private def selected (m : Files) (n : ℕ) := winner (cand m n) (m.rat 12) n

private theorem target_cell (f : ValueFunction n) (m : Files) {i : ℕ} (hn : m.rat 5 0=n)
    (hv : m.index 2=i) (hi : m.rat 122 0=i) :
    let yes := cand m n i ∧ m.rat 15 0 ≤ m.rat 12 i
    (targetCell.eval f m).rat 14 0 = (if yes then (i : ℚ) else m.rat 14 0) ∧
    (targetCell.eval f m).rat 15 0 = (if yes then m.rat 12 i else m.rat 15 0) := by
  classical
  by_cases e1 : m.rat 4 i<0 <;> by_cases e2 : m.rat 12 i<n <;> by_cases e3 : m.rat 15 0 ≤ m.rat 12 i <;>
    simp [targetCell,whenK,iteK,Kernel.eval,idx,reg,set,coord,dist,data,Expr.value,Address.val,
      ix_val,zero,RationalTape.Test.value,RationalTape.Literal.value,packFlag,Files.put,hn,hv,hi,e1,e2,e3,cand,cmds]

private theorem target_result (f : ValueFunction n) (m : Files) (hn : m.rat 5 0=n) :
    let z := targets.eval f m
    z.rat 14 0=optId (selected m n) ∧ z.rat 15 0=scoreOf (m.rat 12) (selected m n) ∧
    z.flag=(selected m n).isSome := by
  classical
  let start := packFlag ((m.put 14 0 (-1)).put 15 0 (-1)) false
  have h0 : (set 15 negOne).eval f ((set 14 negOne).eval f m) = start := rfl
  let best := winner (cand m n) (m.rat 12)
  let P := fun i (z : Files) ↦ z.rat 14 0=optId (best i) ∧ z.rat 15 0=scoreOf (m.rat 12) (best i)
  have base : P 0 (loopStore start 2 122 0 n) := by
    simp [P,loop_r (by decide : 14≠122),loop_r (by decide : 15≠122),start,best,winner,
      optId,scoreOf,packFlag,Files.put]
  have step (i : ℕ) (_hi : i<n) : let z := scan f 2 .vertices targetCell start i
      P i z → P (i+1) (loopStore (targetCell.eval f z) 2 122 (i+1) n) := by
    dsimp only
    let z := scan f 2 .vertices targetCell start i
    rintro ⟨hx,hd⟩
    change z.rat 14 0=optId (best i) at hx
    change z.rat 15 0=scoreOf _ (best i) at hd
    have old (j) (h : j∉(each 2 .vertices targetCell).rWrites) (h₁ : j≠14) (h₂ : j≠15) :
        z.rat j=m.rat j := (scanR f 2 .vertices targetCell start i j h).trans
      ((put_other _ h₂ ..).trans (put_other _ h₁ ..))
    have v4 := old 4 (by decide) (by decide) (by decide)
    have v12 := old 12 (by decide) (by decide) (by decide)
    have hn' : z.rat 5 0=n := (congrFun (old 5 (by decide) (by decide) (by decide)) 0).trans hn
    have hit := target_cell f z hn' (scan_control ..).1 (scan_control ..).2
    have ok : cand z n i ↔ cand m n i := by simp only [cand,v4,v12]
    dsimp only at hit
    simp only [ok,v12,hx,hd] at hit
    have new : best (i+1) = (if cand m n i ∧ scoreOf (m.rat 12) (best i) ≤ m.rat 12 i then some i else best i) := rfl
    dsimp only [P]
    rw [loop_r (by decide : 14≠122),loop_r (by decide : 15≠122),hit.1,hit.2,new]
    split_ifs <;> exact ⟨rfl,rfl⟩
  let z := (each 2 .vertices targetCell).eval f start
  have out : P n z := scan_ind (f:=f) (j:=2) (b:=.vertices) (p:=targetCell) (m:=start) P base step le_rfl
  change P n z at out
  have res : targets.eval f m = packFlag z (decide (0 ≤ z.rat 14 0)) := rfl
  rw [res]
  refine ⟨out.1,out.2,?_⟩
  change decide (0 ≤ z.rat 14 0) = (best n).isSome
  rw [out.1]
  cases best n <;> simp [optId]

private theorem test_result {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (hn : m.index 0=n) (nd : m.rat 5 0=n)
    (hs : displays f w (m.pack n)) (small : w.support.card ≤ max 1 n) :
    let z := testPhase.eval oracle m
    (∀ v : Fin n, z.rat 12 v.val = distance f w v) ∧
    (∀ u v : Fin n, z.rat 11 (u.val*n+v.val) = indicator (Arc w u v)) ∧
    ((z.flag=false ∧ Terminal f w) ∨ (z.flag=true ∧ ∃ t : Fin n,
      z.rat 14 0=t.val ∧ z.rat 15 0=distance f w t ∧ point f w t<0 ∧ distance f w t<n ∧
      ∀ u, point f w u<0 → distance f w u<n → distance f w u < distance f w t ∨
        (distance f w u=distance f w t ∧ u≤t))) := by
  classical
  let g := buildGraph.eval oracle m
  let d := distances.eval oracle g
  let z := targets.eval oracle d
  have arc (u v : Fin n) : g.rat 11 (u.val*n+v.val) = indicator (Arc w u v) :=
    (graph_result oracle m hn u v).trans (adjCell_arc hs small u v)
  have xg : g.rat 4 = m.rat 4 := keepR _ _ _ _ (by decide)
  have x (u : Fin n) : d.rat 4 u.val = point f w u :=
    (congrFun (keepR oracle distances g 4 (by decide)) u.val).trans ((congrFun xg u.val).trans (hs.2.1 u))
  have hdim : g.rat 5 0=n := (congrFun (keepR oracle buildGraph m 5 (by decide)) 0).trans nd
  have ds (u : Fin n) : d.rat 12 u.val = distance f w u :=
    distances_result oracle g ((keepI oracle buildGraph m 0 (by decide)).trans hn) hdim
      (fun v ↦ (congrFun xg _).trans (hs.2.1 v)) arc u
  have t := target_result oracle d ((congrFun (keepR oracle distances g 5 (by decide)) 0).trans hdim)
  have zarc : z.rat 11=g.rat 11 := (keepR oracle targets d 11 (by decide)).trans
    (keepR oracle distances g 11 (by decide))
  refine ⟨fun v ↦ (congrFun (keepR oracle targets d 12 (by decide)) _).trans (ds v),
    fun u v ↦ (congrFun zarc _).trans (arc u v),?_⟩
  have eqok (j : Fin n) : cand d n j.val ↔ point f w j<0 ∧ distance f w j<n := by
    simp [cand,x,ds]
  have b : Best (cand d n) (d.rat 12) n (selected d n) := winner_best _ _ n (by
    intro i hi _
    have h := ds ⟨i,hi⟩
    change d.rat 12 i = _ at h
    rw [h]; exact (by norm_num : (-1:ℚ) ≤ 0).trans (Nat.cast_nonneg _))
  cases e : selected d n with
  | none =>
    rw [e] at t b
    refine Or.inl ⟨t.2.2,fun u hu ↦ ?_⟩
    have hh := mt (eqok u).mpr (b u.val u.isLt)
    simp only [unreachable,Finset.mem_filter,Finset.mem_univ,true_and]
    have := distance_le_n f w u
    by_contra hne; exact hh ⟨hu,by omega⟩
  | some i =>
    rw [e] at t b
    let v : Fin n := ⟨i,b.1⟩
    have hv := (eqok v).mp b.2.1
    refine Or.inr ⟨t.2.2,v,t.1,t.2.1.trans (ds v),hv.1,hv.2,?_⟩
    intro u hsu hdu
    have best := b.2.2 u.val u.isLt ((eqok u).mpr ⟨hsu,hdu⟩)
    change d.rat 12 u.val < d.rat 12 v.val ∨ d.rat 12 u.val=d.rat 12 v.val ∧ u.val≤v.val at best
    simpa only [ds,Nat.cast_lt,Nat.cast_inj,Fin.le_def] using best

private theorem printed (f : ValueFunction n) (m : Files) (hn : m.rat 5 0=n) :
    (output.eval f m).tags.reverse =
      m.tags.reverse ++ List.ofFn (fun u : Fin n ↦ decide (m.rat 12 u.val = (n:ℚ))) := by
  let body := cmds [.compare .eq (dist (ix 2)) (reg 5),.tag]
  let word (k : ℕ) := List.ofFn (fun u : Fin k ↦ decide (m.rat 12 u.val=(n:ℚ)))
  let P := fun i (s : Files) ↦ s.tags.reverse = m.tags.reverse ++ word i
  have start : P 0 (loopStore m 2 122 0 n) := by simp [P,word,loopStore,Files.setIdx,packFlag,Files.put]
  have step (i : ℕ) (hi : i<n) : let s := scan f 2 .vertices body m i
      P i s → P (i+1) (loopStore (body.eval f s) 2 122 (i+1) n) := by
    dsimp only
    let s := scan f 2 .vertices body m i
    intro ih
    change s.tags.reverse = _ at ih
    have ri : s.index 2 = i := (scan_control ..).1
    have vals : s.rat 12=m.rat 12 := scanR f 2 .vertices body m i 12 (by decide)
    have N : s.rat 5 0=n := (congrFun (scanR f 2 .vertices body m i 5 (by decide)) 0).trans hn
    have wb : word (i+1) = word i ++ [decide (m.rat 12 i=(n:ℚ))] := by
      dsimp only [word]
      rw [List.ofFn_succ',List.concat_eq_append]; rfl
    change (body.eval f s).tags.reverse = m.tags.reverse ++ word (i+1)
    simp [body,cmds,Kernel.eval,dist,reg,data,Expr.value,ix_val,Address.val,RationalTape.Test.value,packFlag,
      ri,vals,N,ih,wb,List.append_assoc]
  exact scan_ind (f:=f) (j:=2) (b:=.vertices) (p:=body) (m:=m) P start step (le_refl n)

private theorem output_result {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (hn : m.rat 5 0=n) (hd : ∀ v : Fin n, m.rat 12 v.val = distance f w v)
    (ht : m.tags=[]) :
    ((output.eval oracle m).pack n).result =
      (List.ofFn (fun v : Fin n ↦ decide (v ∈ unreachable f w)),[]) := by
  have out := printed oracle m hn
  simp only [ht,List.reverse_nil,List.nil_append] at out
  change ((output.eval oracle m).tags.reverse, []) = _
  rw [out]
  simp [hd,unreachable]

private def latest (P : ℕ → Prop) : ℕ → Option ℕ
  | 0 => none
  | i+1 => if P i then some i else latest P i

private theorem latest_spec (P : ℕ → Prop) (k : ℕ) :
    match latest P k with
    | none => ∀ j < k, ¬ P j
    | some s => s < k ∧ P s ∧ ∀ j < k, P j → j≤s := by
  classical
  induction k with
  | zero => simp [latest]
  | succ k ih =>
    rw [latest]
    split_ifs with h
    · exact ⟨by omega,h,fun j hj _ ↦ by omega⟩
    · cases eq : latest P k <;> rw [eq] at ih
      · intro j hj
        by_cases he : j=k
        · exact he ▸ h
        · exact ih j (by omega)
      · obtain ⟨lt,pi,top⟩ := ih
        refine ⟨by omega,pi,fun j hj hjp ↦ top _ (by
          by_contra! h'; have he : j=k := by omega
          exact h (he ▸ hjp)) hjp⟩

private def predOK (m : Files) (n target j : ℕ) :=
  m.rat 11 (j*n+target)=1 ∧ m.rat 12 j+1=m.rat 15 0

private theorem pred_cell (f : ValueFunction n) (m : Files) {t i : ℕ}
    (hn : m.index 0=n) (ht : m.index 8=t) (hi : m.index 1=i) (hr : m.rat 121 0=i) :
    (predCell.eval f m).rat 16 0 = if predOK m n t i then (i:ℚ) else m.rat 16 0 := by
  classical
  by_cases ha : m.rat 11 (i*n+t)=1 <;> by_cases hd : m.rat 12 i+1 = m.rat 15 0 <;>
    simp [predCell,predOK,whenK,iteK,Kernel.eval,adj,dist,data,reg,set,idx,
      show ∀ (a b : Expr) m, (a+b).value m = a.value m + b.value m from fun _ _ _ ↦ rfl,
      Expr.value,Address.val,grid_val,ix_val,nr,one,RationalTape.Test.value,RationalTape.Literal.value,
      RationalTape.FieldOp.value,packFlag,Files.put,hn,ht,hi,hr,ha,hd]

private theorem pred_scan (f : ValueFunction n) (m : Files) (t : Fin n)
    (hn : m.index 0=n) (ht : m.rat 14 0=t.val) :
    let z := predScan.eval f m
    z.index 8=t.val ∧ z.rat 16 0=optId (latest (predOK m n t.val) n) ∧
      z.index 7 = min (2*(n+1)) (z.rat 16 0).num.toNat := by
  classical
  let src := (Kernel.fromReg 8 14).eval f m
  let start := (set 16 negOne).eval f src
  have tsmall : t.val ≤ 2*(n+1) := by have := t.isLt; omega
  have it : start.index 8=t.val := by
    simp [start,set,negOne,src,Kernel.eval,Files.setIdx,Files.put,packFlag,ht,min_eq_right tsmall]
  have in0 : start.index 0=n := hn
  let val := latest (predOK m n t.val)
  let P := fun i (z : Files) ↦ z.rat 16 0=optId (val i)
  have base : P 0 (loopStore start 1 121 0 n) := by
    simp [P,loop_r (by decide : 16≠121),start,set,negOne,Kernel.eval,packFlag,Files.put,
      Expr.value,Address.val,RationalTape.Literal.value,val,latest,optId]
  have step (i : ℕ) (_hi : i<n) : let z := scan f 1 .vertices predCell start i
      P i z → P (i+1) (loopStore (predCell.eval f z) 1 121 (i+1) n) := by
    dsimp only
    let z := scan f 1 .vertices predCell start i
    intro ih
    have old (j) (jj : j∉(each 1 .vertices predCell).rWrites) (h : j≠16) : z.rat j=m.rat j :=
      (scanR f 1 .vertices predCell start i j jj).trans (put_other _ h ..)
    have e := pred_cell f z ((scanI f 1 .vertices predCell start i 0 (by decide)).trans in0)
      ((scanI f 1 .vertices predCell start i 8 (by decide)).trans it) (scan_control ..).1 (scan_control ..).2
    have eq : predOK z n t.val i ↔ predOK m n t.val i := by
      simp only [predOK,old 11 (by decide) (by decide),old 12 (by decide) (by decide),old 15 (by decide) (by decide)]
    change z.rat 16 0=optId (val i) at ih
    change (loopStore (predCell.eval f z) 1 121 (i+1) n).rat 16 0=_
    rw [loop_r (by decide : 16≠121),e,ih]
    by_cases hp : predOK m n t.val i <;> simp [val,latest,eq,hp,optId]
  have hval := scan_ind (f:=f) (j:=1) (b:=.vertices) (p:=predCell) (m:=start) P base step (le_refl n)
  let z := (each 1 .vertices predCell).eval f start
  have ht8 : z.index 8=t.val := (keepI f (each 1 .vertices predCell) start 8 (by decide)).trans it
  change ((Kernel.fromReg 7 16).eval f z).index 8 = t.val ∧ _
  exact ⟨ht8,hval,rfl⟩

private def bestSpan (ok : ℕ→Prop) (score : ℕ→ℚ) : ℕ → ℚ × Option ℕ
  | 0 => (0,none)
  | i+1 =>
    let old := bestSpan ok score i
    if ok i ∧ old.1 < score i then (score i,some i) else old

private theorem span_spec (ok : ℕ→Prop) (score : ℕ→ℚ) (k : ℕ) :
    let r := bestSpan ok score k
    (∀ j < k, ok j → score j ≤ r.1) ∧ 0 ≤ r.1 ∧
      match r.2 with
      | none => r.1=0
      | some i => i<k ∧ ok i ∧ r.1=score i ∧ 0<score i := by
  classical
  induction k with
  | zero => simp [bestSpan]
  | succ k ih =>
    obtain ⟨top,nonneg,old⟩ := ih
    rw [bestSpan]
    split_ifs with h
    · refine ⟨fun j hj okj ↦ ?_,nonneg.trans h.2.le,by omega,h.1,rfl,nonneg.trans_lt h.2⟩
      by_cases he : j=k
      · subst j; rfl
      · exact (top j (by omega) okj).trans h.2.le
    · refine ⟨fun j hj okj ↦ ?_,nonneg,?_⟩
      · by_cases he : j=k
        · subst j; exact le_of_not_gt (fun lt ↦ h ⟨okj,lt⟩)
        · exact top _ (by omega) okj
      · cases e : (bestSpan ok score k).2 <;> rw [e] at old
        · exact old
        · exact ⟨old.1.trans (Nat.lt_succ_self _),old.2⟩

private def spanVal (m : Files) (n s t j : ℕ) := m.rat 3 (j*n+t)-m.rat 3 (j*n+s)
private def activeRow (m : Files) (j : ℕ) := (j:ℚ) < m.rat 1 0

private theorem order_cell (f : ValueFunction n) (m : Files) {s t j : ℕ} (hn : m.index 0=n)
    (hs : m.index 7=s) (ht : m.index 8=t) (hj : m.index 3=j) (rj : m.rat 123 0=j) :
    let span := spanVal m n s t j
    let take := activeRow m j ∧ m.rat 18 0 < span
    (orderCell.eval f m).rat 17 0=(if take then (j:ℚ) else m.rat 17 0) ∧
      (orderCell.eval f m).rat 18 0=(if take then span else m.rat 18 0) := by
  classical
  by_cases ha : (j:ℚ)<m.rat 1 0 <;> by_cases hb : m.rat 18 0 < spanVal m n s t j <;>
    simp [orderCell,whenK,iteK,cmds,Kernel.eval,idx,reg,set,spanExpr,rank,data,Expr.value,
      show ∀ (a b : Expr) m, (a-b).value m = a.value m - b.value m from fun _ _ _ ↦ rfl,
      grid_val,ix_val,nr,Address.val,packFlag,Files.put,RationalTape.Test.value,RationalTape.FieldOp.value,
      activeRow,spanVal,hn,hs,ht,hj,rj,ha,hb] at hb ⊢ <;> split_ifs <;> simp

private theorem order_scan (f : ValueFunction n) (m : Files) (s t : Fin n)
    (hn : m.index 0=n) (hs : m.index 7=s.val) (ht : m.index 8=t.val) :
    let z := orderScan.eval f m
    let b := bestSpan (activeRow m) (spanVal m n s.val t.val) n
    z.rat 17 0=optId b.2 ∧ z.rat 18 0=b.1 ∧ z.index 9=min (2*(n+1)) (z.rat 17 0).num.toNat := by
  classical
  let start := (set 18 zero).eval f ((set 17 negOne).eval f m)
  let best := bestSpan (activeRow m) (spanVal m n s.val t.val)
  let P := fun i (z : Files) ↦ z.rat 17 0=optId (best i).2 ∧ z.rat 18 0=(best i).1
  have base : P 0 (loopStore start 3 123 0 n) := by
    simp [P,loop_r (by decide : 17≠123),loop_r (by decide : 18≠123),start,set,negOne,zero,Kernel.eval,
      Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put,best,bestSpan,optId]
  have step (i : ℕ) (_hi : i<n) : let z := scan f 3 .vertices orderCell start i
      P i z → P (i+1) (loopStore (orderCell.eval f z) 3 123 (i+1) n) := by
    dsimp only
    let z := scan f 3 .vertices orderCell start i
    rintro ⟨hx,hd⟩
    change z.rat 17 0=optId (best i).2 at hx
    change z.rat 18 0=(best i).1 at hd
    have old (j) (hj : j∉(each 3 .vertices orderCell).rWrites) (h1 : j≠17) (h2 : j≠18) :
        z.rat j=m.rat j := (scanR f 3 .vertices orderCell start i j hj).trans
          ((put_other _ h2 ..).trans (put_other _ h1 ..))
    have orig (j) (h : j∉(each 3 .vertices orderCell).iWrites) : z.index j=m.index j :=
      scanI f 3 .vertices orderCell start i j h
    have hit := order_cell f z ((orig 0 (by decide)).trans hn) ((orig 7 (by decide)).trans hs)
      ((orig 8 (by decide)).trans ht) (scan_control ..).1 (scan_control ..).2
    have ok : activeRow z i ↔ activeRow m i := by
      simp only [activeRow,old 1 (by decide) (by decide) (by decide)]
    have eq : spanVal z n s.val t.val i = spanVal m n s.val t.val i := by
      simp only [spanVal,old 3 (by decide) (by decide) (by decide)]
    dsimp only at hit
    simp only [eq,ok,hx,hd] at hit
    have en : best (i+1) = (if activeRow m i ∧ (best i).1 < spanVal m n s.val t.val i
        then (spanVal m n s.val t.val i,some i) else best i) := rfl
    dsimp only [P]
    rw [loop_r (by decide : 17≠123),loop_r (by decide : 18≠123),hit.1,hit.2,en]
    split_ifs <;> exact ⟨rfl,rfl⟩
  have out := scan_ind (f:=f) (j:=3) (b:=.vertices) (p:=orderCell) (m:=start) P base step (le_refl n)
  exact ⟨out.1,out.2,rfl⟩

private theorem pred_picked {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (t : Fin n) (nd : m.index 0=n) (targ : m.rat 14 0=t.val)
    (label : m.rat 15 0=distance f w t) (neg : point f w t<0) (reach : distance f w t<n)
    (edge : ∀ u v : Fin n, m.rat 11 (u.val*n+v.val)=indicator (Arc w u v))
    (dist : ∀ v : Fin n, m.rat 12 v.val=distance f w v) :
    let z := predScan.eval oracle m
    ∃ s : Fin n, z.index 7=s.val ∧ z.index 8=t.val ∧ z.rat 16 0=s.val ∧
      Arc w s t ∧ distance f w s+1 = distance f w t ∧
      ∀ v, Arc w v t → distance f w v+1=distance f w t → v≤s := by
  classical
  let P := predOK m n t.val
  have equivalent (v : Fin n) : P v.val ↔ Arc w v t ∧ distance f w v+1=distance f w t := by
    unfold P predOK
    rw [edge,dist,label]
    by_cases ha : Arc w v t <;> simp [indicator,ha] <;> norm_cast
  have ex : ∃ v : Fin n, P v.val := by
    have hn : distance f w t ≠ 0 := fun h ↦ (distance_zero_iff.mp h).not_gt neg
    obtain ⟨u,hu,hd⟩ := distance_pred (k:=distance f w t-1) (by omega) reach
    exact ⟨u,(equivalent u).mpr ⟨hu,by omega⟩⟩
  obtain ⟨tape,src,ix'⟩ := pred_scan oracle m t nd targ
  have h := latest_spec P n
  cases e : latest P n with
  | none =>
    rw [e] at h
    exact False.elim (h _ ex.choose.isLt ex.choose_spec)
  | some i =>
    rw [e] at h
    let s : Fin n := ⟨i,h.1⟩
    have source : (predScan.eval oracle m).rat 16 0 = i := src.trans (congrArg optId e)
    have hi : i ≤ 2*(n+1) := by have := h.1; omega
    refine ⟨s,by simpa [source,min_eq_right hi,s] using ix',tape,source,
      ((equivalent s).mp h.2.1).1,((equivalent s).mp h.2.1).2,?_⟩
    exact fun v ha hd ↦ h.2.2 v.val v.isLt ((equivalent v).mpr ⟨ha,hd⟩)

private theorem order_picked {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (s t : Fin n) (nd : m.index 0=n) (si : m.index 7=s.val) (ti : m.index 8=t.val)
    (showing : displays f w (m.pack n)) (small : w.support.card ≤ max 1 n) (arc : Arc w s t) :
    let z := orderScan.eval oracle m
    ∃ o ∈ w.support, o s < o t ∧ (∀ p ∈ w.support, (interval p s t).card ≤ (interval o s t).card) ∧
      z.rat 17 0=z.index 9 ∧ z.index 9<w.support.card ∧ m.rat 2 (z.index 9)=w o ∧
      ∀ v : Fin n, m.rat 3 (z.index 9*n+v.val) = (o v).val := by
  classical
  obtain ⟨cnt,pt,row,rows⟩ := showing
  change m.rat 1 0=_ at cnt
  have hc : w.support.card≤n := small.trans (max_le (by have := s.isLt; omega) le_rfl)
  let score := spanVal m n s.val t.val
  let b := bestSpan (activeRow m) score n
  have active (j : ℕ) : activeRow m j ↔ j<w.support.card := by simp [activeRow,cnt]
  have sc (j : Fin w.support.card) : score j.val =
      (((row j).val t).val : ℚ)-(((row j).val s).val : ℚ) := by
    change m.rat 3 _ - m.rat 3 _ = _
    exact congrArg₂ (· - ·) ((rows j).2 t) ((rows j).2 s)
  have spec := span_spec (activeRow m) score n
  obtain ⟨top,nonneg,sel⟩ := spec
  change (match b.2 with | none => b.1=0 | some i => _) at sel
  obtain ⟨out,sz,ix'⟩ := order_scan oracle m s t nd si ti
  have existsPos : 0<b.1 := by
    obtain ⟨p,hp,hst⟩ := arc
    let i := row.symm ⟨p,hp⟩
    have hv := top i.val (i.isLt.trans_le hc) ((active _).mpr i.isLt)
    have ss : 0<score i.val := by rw [sc i]; simp [i,hst]
    exact ss.trans_le hv
  cases e : b.2 with
  | none => rw [e] at sel; exact False.elim (existsPos.ne' sel)
  | some j =>
    rw [e] at sel
    obtain ⟨hj,ha,eq,pos⟩ := sel
    let i : Fin w.support.card := ⟨j,(active j).mp ha⟩
    let o := (row i).val
    have ord : o s < o t := by
      have h := sc i; change score j = ((o t).val : ℚ) - (o s).val at h
      have : ((o s).val : ℚ) < (o t).val := by linarith
      exact_mod_cast this
    have h17 : (orderScan.eval oracle m).rat 17 0 = j := out.trans (congrArg optId e)
    have hix : (orderScan.eval oracle m).index 9=j := by
      simpa [h17,min_eq_right (by omega : j ≤ 2*(n+1))] using ix'
    refine ⟨o,(row i).property,ord,?_,h17.trans (congrArg Nat.cast hix.symm),hix ▸ i.isLt,?_,?_⟩
    · intro p hp
      let l := row.symm ⟨p,hp⟩
      have hh := top l.val (l.isLt.trans_le hc) ((active _).mpr l.isLt)
      change score l.val ≤ b.1 at hh
      rw [eq,show score j=score i.val from rfl,sc i,sc l] at hh
      simp only [l,Equiv.apply_symm_apply] at hh
      rw [size_interval,size_interval]
      by_cases h : p s ≤ p t
      · apply (Nat.cast_le (α:=ℚ)).mp
        rw [Nat.cast_sub h,Nat.cast_sub ord.le]
        exact hh
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    · rw [hix]; exact (rows i).1
    · intro v; rw [hix]; exact (rows i).2 v

end Caller

private def FitsCells (H : ℕ) (m : Files) := ∀ j k, RationalTape.ratSize (m.rat j k) ≤ H

private theorem FitsCells.put {m : Files} {H j a : ℕ} {q : ℚ} (h : FitsCells H m)
    (hw : RationalTape.ratSize q ≤ H) : FitsCells H (m.put j a q) := by
  intro k i
  by_cases jk : k=j
  · subst k; by_cases ia : i=a <;> simp [Files.put,ia,hw] <;> exact h ..
  · simpa [Files.put,jk] using h k i

private def Expr.defined (m : Files) : Expr → Prop
  | .field o a b => a.defined m ∧ b.defined m ∧ (o = .div → b.value m≠0)
  | _ => True

private def Expr.factor : Expr → ℕ
  | .lit _ | .read .. => 3
  | .field _ a b => 2*(a.factor+b.factor+6)

private theorem size_field (a b : ℚ) (op : RationalTape.FieldOp) (hn : op = .div → b≠0) :
    RationalTape.ratSize (op.value a b) ≤ 2*(RationalTape.ratSize a+RationalTape.ratSize b+6) := by
  have add (a b : ℚ) : RationalTape.ratSize (a+b) ≤ 2*(RationalTape.ratSize a+RationalTape.ratSize b+6) := by
    let terms : List (ℚ×ℚ) := [(a,1),(b,1)]
    have h := RationalTape.sizeBounds.2.2 terms terms (List.Sublist.refl _)
    simp [terms,RationalTape.sumProducts] at h; omega
  cases op with
  | add => exact add ..
  | sub => simpa [RationalTape.FieldOp.value,sub_eq_add_neg,RationalTape.ratSize] using add a (-b)
  | mul => exact (RationalTape.ratSize_mul ..).trans (by omega)
  | div => exact (RationalTape.ratSize_div _ _ (hn rfl)).trans (by omega)

private theorem Expr.safe_mono {B T : ℕ} {m : Files} (e : Expr) (hB : B≤T) (h : e.safe B m) : e.safe T m := by
  induction e with
  | lit | read => exact h.trans hB
  | field _ a b ia ib => exact ⟨ia h.1,ib h.2.1,h.2.2.1,h.2.2.2.trans hB⟩

private theorem Expr.bounded {H : ℕ} (m : Files) (hm : FitsCells H m) (e : Expr) (hd : e.defined m) :
    e.safe (e.factor*(H+1)) m := by
  induction e with
  | lit v =>
    cases v <;> change RationalTape.ratSize _ ≤ 3*(H+1) <;> norm_num [RationalTape.ratSize,RationalTape.Literal.value] <;> omega
  | read j a => exact (hm j _).trans (by simp [Expr.factor]; omega)
  | field o a b ia ib =>
    have A := ia hd.1
    have C := ib hd.2.1
    have hv := (size_field (a.value m) (b.value m) o hd.2.2).trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add (a.size_of_safe A) (b.size_of_safe C)) 6))
    refine ⟨a.safe_mono (Nat.mul_le_mul_right _ (by simp [Expr.factor]; omega)) A,
      b.safe_mono (Nat.mul_le_mul_right _ (by simp [Expr.factor]; omega)) C,hd.2.2,?_⟩
    exact hv.trans (by simp [Expr.factor]; nlinarith)

private def Kernel.factor : Kernel → ℕ
  | .assign _ _ x => max 1 x.factor
  | .compare _ x y => max 1 (max x.factor y.factor)
  | .seq p q | .branch p q => max p.factor q.factor
  | .range _ _ _ p => p.factor
  | _ => 1

private theorem Kernel.factor_pos (p : Kernel) : 1 ≤ p.factor := by
  induction p <;> simp_all [Kernel.factor]

/-- Only writes to logical files need individual size bounds. Intermediate
values in a fixed scalar formula have a uniform linear bound in the previous
cell sizes. Integer conversions additionally require a bounded natural value. -/
private def Kernel.writesOK (f : ValueFunction n) (H : ℕ) : Kernel → Files → Prop
  | .assign _ _ x, m => x.defined m ∧ RationalTape.ratSize (x.value m) ≤ H
  | .compare _ x y, m => x.defined m ∧ y.defined m
  | .value, m => RationalTape.ratSize (f (m.query n)) ≤ H
  | .fromReg _ src, m => ∃ N ≤ 2*(n+1), m.rat src 0=N
  | .seq p q, m => p.writesOK f H m ∧ q.writesOK f H (p.eval f m)
  | .branch p q, m => if m.flag then p.writesOK f H m else q.writesOK f H m
  | .range idx ri b p, m => ∀ i < b.val n, p.writesOK f H (states (p.eval f) m idx ri (b.val n) i)
  | _, _ => True

private theorem Kernel.fit_result (f : ValueFunction n) {H : ℕ} (natfit : ∀ i ≤ 2*(n+1), RationalTape.ratSize (i:ℚ) ≤ H)
    (p : Kernel) (m : Files) (hm : FitsCells H m) (hw : p.writesOK f H m) : FitsCells H (p.eval f m) := by
  induction p generalizing m with
  | assign => exact hm.put hw.2
  | value => exact hm.put hw
  | skip | flag | compare | tag | fromReg | mask => exact hm
  | seq p q ip iq => exact iq _ (ip _ hm hw.1) hw.2
  | branch p q ip iq =>
    cases h : m.flag <;> simp only [Kernel.eval,Kernel.writesOK,h,Bool.false_eq_true,↓reduceIte] at hw ⊢
    · exact iq _ hm hw
    · exact ip _ hm hw
  | range idx ri b p ih =>
    have mkloop (s : Files) (good : FitsCells H s) (i) (hi : i ≤ b.val n) :
        FitsCells H (loopStore s idx ri i (b.val n)) := by
      exact FitsCells.put (m:=s.setIdx idx i false) good (natfit i (hi.trans (b.le n)))
    have inv (i : ℕ) (hi : i ≤ b.val n) : FitsCells H (states (p.eval f) m idx ri (b.val n) i) := by
      induction i with
      | zero => exact mkloop _ hm _ (Nat.zero_le _)
      | succ i ii => exact mkloop _ (ih _ (ii (Nat.le_of_succ_le hi)) (hw i hi)) _ hi
    exact inv _ le_rfl

private theorem Kernel.legal_bound (f : ValueFunction n) {H B : ℕ} (natfit : ∀ i ≤ 2*(n+1), RationalTape.ratSize (i:ℚ) ≤ H)
    (p : Kernel) (hB : p.factor*(H+1) ≤ B) (m : Files) (hm : FitsCells H m) (hw : p.writesOK f H m) :
    p.legal f B m := by
  induction p generalizing m with
  | assign j a x =>
    exact x.safe_mono ((Nat.mul_le_mul_right _ (le_max_right 1 x.factor)).trans hB)
      (x.bounded m hm hw.1)
  | compare o x y =>
    have h := (Nat.mul_le_mul_right (H+1) (le_max_right 1 (max x.factor y.factor))).trans hB
    exact ⟨x.safe_mono ((Nat.mul_le_mul_right _ (le_max_left ..)).trans h) (x.bounded m hm hw.1),
      y.safe_mono ((Nat.mul_le_mul_right _ (le_max_right ..)).trans h) (y.bounded m hm hw.2)⟩
  | value => exact hw.trans ((by simp [Kernel.factor] at hB; omega) : H≤B)
  | fromReg | skip | tag | flag | mask => exact hw
  | seq p q ip iq =>
    exact ⟨ip ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hB) _ hm hw.1,
      iq ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hB) _ (p.fit_result f natfit m hm hw.1) hw.2⟩
  | branch p q ip iq =>
    cases h : m.flag <;> simp only [Kernel.legal,Kernel.writesOK,h,Bool.false_eq_true,↓reduceIte] at hw ⊢
    · exact iq ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hB) _ hm hw
    · exact ip ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hB) _ hm hw
  | range idx ri b p ih =>
    have inv (i : ℕ) (hi : i ≤ b.val n) : FitsCells H (states (p.eval f) m idx ri (b.val n) i) := by
      induction i with
      | zero => exact FitsCells.put (m:=m.setIdx idx 0 false) hm (natfit 0 (Nat.zero_le _))
      | succ i ii =>
        let z := p.eval f (states (p.eval f) m idx ri (b.val n) i)
        have h := p.fit_result f natfit _ (ii (Nat.le_of_succ_le hi)) (hw i hi)
        exact FitsCells.put (m:=z.setIdx idx (i+1) false) h (natfit _ (hi.trans (b.le n)))
    exact fun i hi ↦ ih hB _ (inv i hi.le) (hw i hi)

namespace Caller

private theorem frame_display {f : ValueFunction n} {w : Mixture n} {m z : Files} {p : Kernel}
    (fr : Frame p m z) (disp : displays f w (m.pack n))
    (h1 : 1∉p.rWrites) (h2 : 2∉p.rWrites) (h3 : 3∉p.rWrites) (h4 : 4∉p.rWrites) :
    displays f w (z.pack n) := by
  obtain ⟨cnt,pt,row,hr⟩ := disp
  exact ⟨(congrFun (fr.rat _ h1) 0).trans cnt,fun v ↦ (congrFun (fr.rat _ h4) v.val).trans (pt v),
    row,fun j ↦ ⟨(congrFun (fr.rat _ h2) j.val).trans (hr j).1,
      fun v ↦ (congrFun (fr.rat _ h3) _).trans ((hr j).2 v)⟩⟩

private structure Chosen (f : ValueFunction n) (w : Mixture n) (m : Files) where
  s : Fin n
  t : Fin n
  o : Order n
  pivot : Pivot f w s t o
  unS : m.index 7=s.val
  unT : m.index 8=t.val
  rowBound : m.index 9 < w.support.card
  sReg : m.rat 16 0=s.val
  tReg : m.rat 14 0=t.val
  oReg : m.rat 17 0=m.index 9
  weight : m.rat 2 (m.index 9)=w o
  ranks : ∀ u, m.rat 3 (m.index 9*n+u.val)=((o u).val:ℚ)

private theorem choose_pivot {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (nd : m.index 0=n) (ds : displays f w (m.pack n)) (small : w.support.card ≤ max 1 n)
    (edges : ∀ u v : Fin n, m.rat 11 (u.val*n+v.val)=indicator (Arc w u v))
    (lab : ∀ v : Fin n, m.rat 12 v.val=distance f w v)
    (t : Fin n) (tr : m.rat 14 0=t.val) (d : m.rat 15 0=distance f w t)
    (neg : point f w t<0) (rch : distance f w t<n)
    (top : ∀ v, point f w v<0 → distance f w v<n → distance f w v < distance f w t ∨
      (distance f w v=distance f w t ∧ v≤t)) : Nonempty (Chosen f w (predecessors.eval oracle m)) := by
  let a := predScan.eval oracle m
  let z := orderScan.eval oracle a
  obtain ⟨s,si,ti,sr,arc,near,upper⟩ := pred_picked oracle m t nd tr d neg rch edges lab
  have fp := predScan.frame oracle m
  have fs := orderScan.frame oracle a
  have disp : displays f w (a.pack n) := frame_display fp ds (by decide) (by decide) (by decide) (by decide)
  obtain ⟨o,ho,hst,wide,ids,rb,hweight,ranks⟩ :=
    order_picked oracle a s t ((fp.idx 0 (by decide)).trans nd) si ti disp small arc
  have szT : z.rat 14 = m.rat 14 := (fs.rat _ (by decide)).trans (fp.rat _ (by decide))
  refine ⟨⟨s,t,o,⟨neg,rch,top,arc,near,upper,ho,hst,wide⟩,
    (fs.idx 7 (by decide)).trans si,(fs.idx 8 (by decide)).trans ti,rb,
    (congrFun (fs.rat 16 (by decide)) 0).trans sr,(congrFun szT 0).trans tr,ids,
    (congrFun (fs.rat 2 (by decide)) _).trans hweight,
    fun u ↦ (congrFun (fs.rat 3 (by decide)) _).trans (ranks u)⟩⟩

private theorem obs_scan {α : Type*} [DecidableEq α] {f : ValueFunction n}
    (j : ℕ) (b : Extent) (p : Kernel) (m : Files) (obs : Files → α)
    (ctrl : ∀ z i, obs (loopStore z j (120+j) i (b.val n)) = obs z)
    (P : ℕ → Prop) [DecidablePred P] (v : α)
    (body : ∀ i < b.val n, let s := scan f j b p m i
      ; obs (p.eval f s) = if P i then v else obs s) (k : ℕ) (hk : k≤b.val n) :
    obs (scan f j b p m k) = if ∃ i < k, P i then v else obs m := by
  classical
  induction k with
  | zero => simpa [scan,states] using ctrl m 0
  | succ k ih =>
    have e : (∃ i < k+1, P i) ↔ P k ∨ ∃ i < k, P i := by
      constructor
      · rintro ⟨i,hi,h⟩
        exact (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi)).elim
          (fun hi ↦ Or.inr ⟨i,hi,h⟩) (fun e ↦ Or.inl (e ▸ h))
      · rintro (h|⟨i,hi,h⟩)
        · exact ⟨k,by omega,h⟩
        · exact ⟨i,by omega,h⟩
    change obs (loopStore _ _ _ _ _) = _
    rw [ctrl]
    change obs (p.eval f (scan f j b p m k))=_
    rw [body k hk,ih (Nat.le_of_succ_le hk)]
    by_cases h : P k <;> by_cases g : ∃ i < k, P i <;>
      simp only [e,h,g,or_true,true_or,or_false,false_or,ite_true,ite_false]

private theorem file_scan {f : ValueFunction n} (j : ℕ) (b : Extent) (p : Kernel) (m : Files)
    (file pos : ℕ) (hf : file≠120+j) (P : ℕ→Prop) [DecidablePred P] (v : ℚ)
    (body : ∀ i < b.val n, let s := scan f j b p m i
      ; (p.eval f s).rat file pos = if P i then v else s.rat file pos) :
    ((each j b p).eval f m).rat file pos = if ∃ i < b.val n, P i then v else m.rat file pos :=
  obs_scan j b p m (fun m ↦ m.rat file pos)
    (fun z i ↦ congrFun (loop_r (m:=z) hf i (b.val n)) pos) P v body _ le_rfl

private theorem expr_flag (m : Files) (q : Bool) (x : Expr) : x.value (packFlag m q) = x.value m := by
  induction x with
  | field _ _ _ ih ik => simp [Expr.value,ih,ik]
  | lit | read => rfl

private theorem select_flag (m : Files) (q : Bool) (x : Select) : x.value (packFlag m q) = x.value m := by
  induction x with
  | val x => exact expr_flag .. 
  | test op x y a b ha hb => simp only [Select.value,expr_flag,ha,hb]

private theorem select_store (f : ValueFunction n) (m : Files) (j : ℕ) (a : Address) (x : Select) :
    (x.store j a).eval f m = packFlag (m.put j (a.val m.ctrl) (x.value m)) false := by
  induction x generalizing m with
  | val => rfl
  | test op x y yes no hy hn =>
    simp only [Select.store,eval_if,Select.value]
    cases h : op.value (x.value m) (y.value m) <;>
      simp only [show ∀ (z : Files) b, (packFlag z b).flag=b from fun _ _ ↦ rfl,
        Bool.false_eq_true,ite_false,ite_true,hy,hn,select_flag] <;> rfl

private structure CandidateData where
  count : ℚ
  dim : ℕ
  row : ℕ
  source : ℕ
  target : ℕ
  ranks : ℕ → ℚ
  weights : ℕ → ℚ

private def candidateData (m : Files) : CandidateData :=
  ⟨m.rat 1 0,m.index 0,m.index 9,m.index 7,m.index 8,m.rat 3,m.rat 2⟩

private def CandidateData.old (q : CandidateData) (u : ℕ) := q.ranks (q.row*q.dim+u)

private def CandidateData.left (q : CandidateData) (r u : ℕ) :=
  if (r:ℚ)<q.count then q.ranks (r*q.dim+u) else q.old u

private def CandidateData.right (q : CandidateData) (r u : ℕ) :=
  if r<q.dim ∧ q.old q.source<q.old r ∧ q.old r≤q.old q.target then
    if u=r then q.old q.source else
      if q.old q.source≤q.old u ∧ q.old u<q.old r then q.old u+1 else q.old u
  else q.old u

private theorem even_value (m : Files) (r u : ℕ) (hr : m.index 2=r) (hu : m.index 1=u)
    (ir : m.rat 122 0=r) : evenRank.value m=(candidateData m).left r u := by
  simp [evenRank,Select.value,idx,reg,data,rank,oldRank,Expr.value,RationalTape.Test.value,grid_val,
    ix_val,nr,Address.val,candidateData,CandidateData.left,CandidateData.old,hr,hu,ir] <;> split_ifs <;> grind

private theorem odd_value (m : Files) (r u : ℕ) (hr : m.index 2=r) (hu : m.index 1=u)
    (ir : m.rat 122 0=r) (iu : m.rat 121 0=u) (nd : m.rat 5 0=m.index 0) :
    oddRank.value m=(candidateData m).right r u := by
  simp only [oddRank,Select.value,idx,reg,data,rank,oldRank,Expr.value,RationalTape.Test.value,grid_val,
    ix_val,nr,Address.val,candidateData,CandidateData.right,CandidateData.old,hr,hu,ir,iu,nd,
    decide_eq_true_eq,Nat.cast_lt,Nat.cast_inj]
  simp only [show ∀ (a b : Expr) (m : Files), (a+b).value m=a.value m+b.value m from fun _ _ _ ↦ rfl,
    one,Expr.value,RationalTape.Literal.value,RationalTape.FieldOp.value,oldRank,rank,data,grid_val,ix_val,nr,hu]
  split_ifs <;> first | rfl | omega | grind

private def KeepsCandidate (p : Kernel) := 0∉p.iWrites ∧ 7∉p.iWrites ∧ 8∉p.iWrites ∧ 9∉p.iWrites ∧
  1∉p.rWrites ∧ 2∉p.rWrites ∧ 3∉p.rWrites

private theorem frame_candidate {p : Kernel} {m z : Files} (fr : Frame p m z) (h : KeepsCandidate p) :
    candidateData z = candidateData m := by
  rcases h with ⟨d,s,t,o,c,w,r⟩
  simp only [candidateData,fr.rat 1 c,fr.rat 2 w,fr.rat 3 r,fr.idx 0 d,fr.idx 7 s,fr.idx 8 t,fr.idx 9 o]

private theorem cand_cell (f : ValueFunction n) (m : Files) (r i x y : ℕ)
    (nd : m.index 0=n) (dreg : m.rat 5 0=n)
    (hr : m.index 2=r) (hi : m.index 1=i) (ir : m.rat 122 0=r) (ii : m.rat 121 0=i)
    (hlt : i<n) (hy : y<n) :
    (candidateCell.eval f m).rat 20 (x*n+y) =
      if y=i ∧ x=r+r then (candidateData m).left r y else
      if y=i ∧ x=r+r+1 then (candidateData m).right r y else m.rat 20 (x*n+y) := by
  let l := (candidateData m).left r i
  let z := packFlag (m.put 20 ((r+r)*n+i) l) false
  have even : evenRankCell.eval f m=z := by
    rw [evenRankCell,select_store,even_value m r i hr hi ir]
    simp [rawAddr,grid_val,twice,Address.val,ix_val,nr,hr,hi,nd,z,l]
  have dc : candidateData z=candidateData m := by rfl
  have odd : oddRankCell.eval f z=packFlag (z.put 20 ((r+r+1)*n+i) ((candidateData m).right r i)) false := by
    change (oddRank.store _ _).eval _ _=_
    rw [select_store,odd_value z r i hr hi (by exact ir) (by exact ii) (by exact dreg.trans (congrArg Nat.cast nd.symm)),dc]
    simp [rawAddr,grid_val,oddRow,twice,Address.val,ix_val,nr,z,packFlag,Files.put,hr,hi,nd]
  change (oddRankCell.eval f (evenRankCell.eval f m)).rat 20 _=_
  rw [even,odd]; dsimp only [packFlag]
  rw [put_at]; change (if _ then _ else (m.put 20 _ l).rat 20 _) = _
  rw [put_at]
  simp only [address_eq hy hlt]
  dsimp only [l]
  split_ifs <;> first | rfl | grind

private def lane (q : CandidateData) (r x y : ℕ) := if x=r+r then q.left r y else q.right r y

private theorem cand_ranks (f : ValueFunction n) (m : Files) (r x y : ℕ) (hy : y<n)
    (nd : m.index 0=n) (dr : m.rat 5 0=n) (hr : m.index 2=r) (ir : m.rat 122 0=r) :
    ((each 1 .vertices candidateCell).eval f m).rat 20 (x*n+y) =
      if x=r+r ∨ x=r+r+1 then lane (candidateData m) r x y else m.rat 20 (x*n+y) := by
  classical
  let v := lane (candidateData m) r x y
  let P (i : ℕ) := y=i ∧ (x=r+r ∨ x=r+r+1)
  have h := file_scan (f:=f) 1 .vertices candidateCell m 20 (x*n+y) (by decide) P v (fun i hi ↦ by
    let s := scan f 1 .vertices candidateCell m i
    have fr := scan_frame f 1 .vertices candidateCell m i
    have dc := frame_candidate fr (by unfold KeepsCandidate; decide)
    have ctl := scan_control f 1 .vertices candidateCell m i
    change (candidateCell.eval f s).rat 20 _ = _
    rw [cand_cell f s r i x y ((fr.idx _ (by decide)).trans nd) ((congrFun (fr.rat _ (by decide)) 0).trans dr)
      ((fr.idx _ (by decide)).trans hr) ctl.1 ((congrFun (fr.rat _ (by decide)) 0).trans ir) ctl.2 hi hy,dc]
    dsimp only [P,v,lane]
    split_ifs <;> first | rfl | omega)
  have e : (∃ i < n, P i) ↔ x=r+r ∨ x=r+r+1 := by
    constructor
    · rintro ⟨i,_,_,h⟩; exact h
    · exact fun ht ↦ ⟨y,hy,rfl,ht⟩
  simpa only [Extent.val,e,v] using h

private def CandidateData.mass (q : CandidateData) (r : ℕ) := if (r:ℚ)<q.count then q.weights r else 0

private theorem cand_row (f : ValueFunction n) (m : Files) (r x y : ℕ) (hy : y<n)
    (nd : m.index 0=n) (dr : m.rat 5 0=n) (hr : m.index 2=r) (ir : m.rat 122 0=r) :
    let z := candidateRow.eval f m
    (z.rat 20 (x*n+y) = if x=r+r ∨ x=r+r+1 then lane (candidateData m) r x y else m.rat 20 (x*n+y)) ∧
    (z.rat 23 x = if x=r+r then (candidateData m).mass r else if x=r+r+1 then 0 else m.rat 23 x) := by
  let v := (candidateData m).mass r
  let a := packFlag (m.put 23 (r+r) v) false
  let b := packFlag (a.put 23 (r+r+1) 0) false
  have c0 : candidateWeight.eval f m=a := by
    by_cases h : (r:ℚ)<m.rat 1 0 <;>
      simp [candidateWeight,iteK,Kernel.eval,packFlag,put,zero,Expr.value,idx,reg,data,Address.val,
        ix_val,twice,hr,ir,RationalTape.Test.value,RationalTape.Literal.value,Files.put,a,v,CandidateData.mass,candidateData,h]
  have c1 : (put 23 (oddRow (ix 2)) zero).eval f a=b := by
    simp [put,Kernel.eval,oddRow,twice,Address.val,ix_val,a,b,hr,zero,Expr.value,RationalTape.Literal.value,
      packFlag,Files.put]
  simp only [candidateRow,cmds_cons,cmds_nil,c0,c1]
  refine ⟨cand_ranks f b r x y hy nd dr hr ir,?_⟩
  rw [keepR f _ b 23 (by decide)]
  change (a.put 23 _ 0).rat 23 x=_
  rw [put_at]; change (if _ then _ else (m.put 23 _ _).rat 23 x)=_
  rw [put_at]
  split_ifs <;> first | rfl | omega

private theorem candidate_result (f : ValueFunction n) (m : Files) (r x y : ℕ)
    (hy : y<n) (hr : r<n+1) (hx : x=r+r ∨ x=r+r+1) (nd : m.index 0=n) (dr : m.rat 5 0=n) :
    let z := candidates.eval f m
    z.rat 20 (x*n+y) = lane (candidateData m) r x y ∧
      z.rat 23 x = if x=r+r then (candidateData m).mass r else 0 := by
  classical
  let v := lane (candidateData m) r x y
  let w := if x=r+r then (candidateData m).mass r else 0
  have both (i : ℕ) (hi : i<n+1) :
      let s := scan f 2 .augmented candidateRow m i
      ((candidateRow.eval f s).rat 20 (x*n+y) = if i=r then v else s.rat 20 (x*n+y)) ∧
      ((candidateRow.eval f s).rat 23 x = if i=r then w else s.rat 23 x) := by
    dsimp only
    have fr := scan_frame f 2 .augmented candidateRow m i
    have dc := frame_candidate fr (by unfold KeepsCandidate; decide)
    have ctl := scan_control f 2 .augmented candidateRow m i
    obtain ⟨a,b⟩ := cand_row f _ i x y hy ((fr.idx _ (by decide)).trans nd)
      ((congrFun (fr.rat _ (by decide)) 0).trans dr) ctl.1 ctl.2
    rw [dc] at a b
    rw [a,b]
    dsimp only [v,w]
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | grind
  have h1 := file_scan (f:=f) 2 .augmented candidateRow m 20 (x*n+y) (by decide) (·=r) v
    (fun i hi ↦ (both i hi).1)
  have h2 := file_scan (f:=f) 2 .augmented candidateRow m 23 x (by decide) (·=r) w
    (fun i hi ↦ (both i hi).2)
  simpa only [candidates,Extent.val,exists_eq_right,hr,ite_true,v,w] using And.intro h1 h2

private def rankSet (n : ℕ) (R : ℕ → ℚ) (r i : ℕ) (op : RationalTape.Test) :=
  Finset.univ.filter fun v : Fin n ↦ op.value (R (r*n+v.val)) (R (r*n+i))

private theorem read_prefix (f : ValueFunction n) (m : Files) (r i : ℕ) (op : RationalTape.Test)
    (nd : m.index 0=n) (hr : m.index 5=r) (hi : m.index 2=i) :
    (prefixQuery op |>.eval f m).rat 0 0 = f (rankSet n (m.rat 20) r i op) := by
  let p := prefixBit op
  let b := each 1 .vertices p
  let bit (v : ℕ) := op.value (m.rat 20 (r*n+v)) (m.rat 20 (r*n+i))
  have mask (v : Fin n) : (b.eval f m).mask v.val=bit v.val := by
    have h := obs_scan (f:=f) 1 .vertices p m (fun z ↦ z.mask v.val)
      (fun _ _ ↦ rfl) (·=v.val) (bit v.val) (fun j hj ↦ by
        let z := scan f 1 .vertices p m j
        have fr := scan_frame f 1 .vertices p m j
        have dz : z.index 0=n := (fr.idx _ (by cases op <;> decide)).trans nd
        have zr : z.index 5=r := (fr.idx _ (by cases op <;> decide)).trans hr
        have zi : z.index 2=i := (fr.idx _ (by cases op <;> decide)).trans hi
        have zj : z.index 1=j := (scan_control ..).1
        have vals : z.rat 20=m.rat 20 := fr.rat _ (by cases op <;> decide)
        change (p.eval f z).mask _=_
        have ev : (p.eval f z).mask = Function.update z.mask j (bit j) := by
          cases hq : bit j <;> simp only [p,prefixBit,iteK,Kernel.eval,rawRank,rawAddr,data,Expr.value,
            grid_val,ix_val,nr,packFlag,Files.setMask,dz,zr,zi,zj,vals,show op.value (m.rat 20 (r*n+j))
              (m.rat 20 (r*n+i))=bit j from rfl,hq,Bool.false_eq_true,ite_false,ite_true]
        rw [ev,Function.update_apply]
        by_cases he : j=v.val <;> simp [he,Ne.symm,eq_comm (a:=v.val) (b:=j),z]) n le_rfl
    change (scan f 1 .vertices p m n).mask v.val=_
    simpa only [Extent.val,exists_eq_right,v.isLt,ite_true] using h
  have setEq : (b.eval f m).query n = rankSet n (m.rat 20) r i op := by
    ext v; simp [Files.query,rankSet,mask,bit]
  change ((b.eval f m).put 0 0 _).rat 0 0=_
  simp only [Files.put,Function.update_self]; exact congrArg f setEq

private def rankMarginal (f : ValueFunction n) (R : ℕ→ℚ) (r i : ℕ) :=
  f (rankSet n R r i .le) - f (rankSet n R r i .lt)

private theorem marginal_cell (f : ValueFunction n) (m : Files) (r i : ℕ)
    (nd : m.index 0=n) (hr : m.index 5=r) (hi : m.index 2=i) :
    (greedyCell.eval f m).rat 21 =
      Function.update (m.rat 21) (r*(n+1)+(i+1)) (rankMarginal f (m.rat 20) r i) := by
  let a := (prefixQuery .lt).eval f m
  let b := (set 26 (reg 0)).eval f a
  let c := (prefixQuery .le).eval f b
  have prev : a.rat 0 0 = _ := read_prefix f m r i .lt nd hr hi
  let p := cmds [prefixQuery .lt,set 26 (reg 0)]
  have fr : Frame p m b := p.frame f m
  have fc : Frame (prefixQuery .le) b c := Kernel.frame ..
  have nd' := (fr.idx 0 (by decide)).trans nd
  have hr' := (fr.idx 5 (by decide)).trans hr
  have hi' := (fr.idx 2 (by decide)).trans hi
  have q := read_prefix f b r i .le nd' hr' hi'
  have val : b.rat 20 = m.rat 20 := fr.rat _ (by decide)
  have pre : b.rat 26 0=a.rat 0 0 := by simp [b,set,reg,Kernel.eval,Expr.value,Address.val,packFlag,Files.put]
  change ((put 21 (augAt (ix 5) ((ix 2).plus .one)) (reg 0-reg 26)).eval f c).rat 21 = _
  have cur : c.rat 0 0=f (rankSet n (m.rat 20) r i .le) := q.trans (by rw [val])
  have last : c.rat 26 0=f (rankSet n (m.rat 20) r i .lt) :=
    (congrFun (fc.rat _ (by decide)) 0).trans (pre.trans prev)
  have ec : c.rat 21=m.rat 21 := (fc.rat _ (by decide)).trans (fr.rat _ (by decide))
  simp only [put,Kernel.eval,augAt,grid_val,augDim,nr,ix_val,Address.val,
    (fc.idx 0 (by decide)).trans nd',(fc.idx 5 (by decide)).trans hr',(fc.idx 2 (by decide)).trans hi',
    show ∀ (x y : Expr) (m : Files), (x-y).value m=x.value m-y.value m from fun _ _ _ ↦ rfl,
    reg,Expr.value,cur,last,packFlag,Files.put,Function.update_self,rankMarginal,ec]

private def augMarginal (f : ValueFunction n) (R : ℕ→ℚ) (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => rankMarginal f R r i

private theorem marginal_row (f : ValueFunction n) (m : Files) (r x u : ℕ)
    (nd : m.index 0=n) (hr : m.index 5=r) (hu : u<n+1) :
    (greedyRow.eval f m).rat 21 (x*(n+1)+u) =
      if x=r then augMarginal f (m.rat 20) x u else m.rat 21 (x*(n+1)+u) := by
  let a := packFlag (m.put 21 (r*(n+1)) 1) false
  have first : (put 21 (augAt (ix 5) .zero) one).eval f m=a := by
    simp [put,Kernel.eval,augAt,grid_val,ix_val,augDim,nr,Address.val,hr,nd,one,Expr.value,RationalTape.Literal.value,a]
  let P (i : ℕ) := x=r ∧ u=i+1
  have sweep' := file_scan (f:=f) 2 .vertices greedyCell a 21 (x*(n+1)+u) (by decide) P
    (augMarginal f (m.rat 20) x u) (fun i hi ↦ by
      let s := scan f 2 .vertices greedyCell a i
      have fr := scan_frame f 2 .vertices greedyCell a i
      have dc : s.rat 20=m.rat 20 := fr.rat _ (by decide)
      have ht := (scan_control f 2 .vertices greedyCell a i).1
      have key := address_eq (u:=x) (i:=r) hu (Nat.succ_lt_succ hi)
      change (greedyCell.eval f s).rat _ _ = _
      rw [marginal_cell f s r i ((fr.idx _ (by decide)).trans nd) ((fr.idx _ (by decide)).trans hr) ht,
        Function.update_apply,dc]
      by_cases h : P i
      · rcases h with ⟨rfl,rfl⟩; simp [P,augMarginal]
      · simp only [key,if_neg h,P]; rfl)
  simp only [greedyRow,cmds_cons,cmds_nil,first,sweep']
  change (if ∃ i < n, P i then _ else (m.put 21 _ 1).rat 21 _) = _
  rw [put_at]
  have key : x*(n+1)+u=r*(n+1) ↔ x=r ∧ u=0 := by
    simpa using (address_eq (u:=x) (i:=r) hu (Nat.zero_lt_succ n))
  have ex : (∃ i < n, P i) ↔ x=r ∧ 0<u := by
    constructor
    · rintro ⟨i,hi,h⟩; exact ⟨h.1,by rw [h.2]; omega⟩
    · rintro ⟨hx,hu'⟩; exact ⟨u-1,by omega,hx,by omega⟩
  cases u <;> by_cases e : x=r <;> simp [e,key,ex,augMarginal]

private theorem marginal_result (f : ValueFunction n) (m : Files) (x : Fin (2*(n+1))) (u : Fin (n+1))
    (nd : m.index 0=n) :
    (greedyColumns.eval f m).rat 21 (x.val*(n+1)+u.val) = augMarginal f (m.rat 20) x.val u.val := by
  have h := file_scan (f:=f) 5 .candidates greedyRow m 21 (x.val*(n+1)+u.val) (by decide)
    (x.val=·) (augMarginal f (m.rat 20) x.val u.val) (fun i hi ↦ by
      have fr := scan_frame f 5 .candidates greedyRow m i
      have p := marginal_row f _ i x.val u.val ((fr.idx _ (by decide)).trans nd) (scan_control ..).1 u.isLt
      simpa only [fr.rat 20 (by decide)] using p)
  simpa [greedyColumns,Extent.val,x.isLt] using h

private theorem marginal_order (f : ValueFunction n) (R : ℕ→ℚ) (r : ℕ) (o : Order n)
    (ho : ∀ u : Fin n, R (r*n+u.val)=(o u).val) (v : Fin n) :
    rankMarginal f R r v.val = greedy (normalize f) o v := by
  have h1 : rankSet n R r v.val .le = Finset.univ.filter (fun u ↦ o u ≤ o v) := by
    ext u; simp [rankSet,ho,RationalTape.Test.value]
  have h2 : rankSet n R r v.val .lt = Finset.univ.filter (fun u ↦ o u < o v) := by
    ext u; simp [rankSet,ho,RationalTape.Test.value]
  simp only [rankMarginal,h1,h2,greedy,normalize]; abel

private def movedOrder (o : Order n) (s t v : Fin n) : Order n :=
  if h : v ∈ interval o s t then (exists_move o (interval_mem.mp h).1).choose else o

private theorem movedOrder_spec (o : Order n) {s t v : Fin n} (h : v ∈ interval o s t) :
    MovedBefore o (movedOrder o s t v) s v := by
  simpa only [movedOrder,dif_pos h] using (exists_move o (interval_mem.mp h).1).choose_spec

private def evenOrder {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support) (o : Order n) (r : ℕ) :=
  if h : r<w.support.card then (row ⟨r,h⟩).val else o

private def oddOrder (o : Order n) (s t : Fin n) (r : ℕ) :=
  if h : r<n then movedOrder o s t ⟨r,h⟩ else o

private structure Batch (f : ValueFunction n) (w : Mixture n) (m : Files) (s t : Fin n) (o : Order n) where
  row : Fin w.support.card ≃ ↥w.support
  chosenRow : ∃ j : Fin w.support.card, j.val=m.index 9 ∧ (row j).val=o
  even : ∀ r < n+1, ∀ v : Fin n, m.rat 20 ((r+r)*n+v.val) = ((evenOrder row o r v).val : ℚ)
  odd : ∀ r < n+1, ∀ v : Fin n, m.rat 20 ((r+r+1)*n+v.val) = ((oddOrder o s t r v).val : ℚ)
  leftWeight : ∀ r < n+1, m.rat 23 (r+r) = if r<w.support.card then w (evenOrder row o r) else 0
  rightWeight : ∀ r < n+1, m.rat 23 (r+r+1) = 0

private theorem batch_built {f : ValueFunction n} {w : Mixture n} (oracle : ValueFunction n)
    (m : Files) (c : Chosen f w m) (disp : displays f w (m.pack n)) (nd : m.index 0=n) (dr : m.rat 5 0=n) :
    Nonempty (Batch f w (candidates.eval oracle m) c.s c.t c.o) := by
  obtain ⟨cnt,pt,row,hr⟩ := disp
  change m.rat 1 0=(w.support.card:ℚ) at cnt
  let q := candidateData m
  change ∀ j : Fin w.support.card, m.rat 2 j.val=w (row j).val ∧
    ∀ v : Fin n, m.rat 3 (j.val*n+v.val)=(((row j).val v).val:ℚ) at hr
  have old (u : Fin n) : q.old u.val=(c.o u).val := by
    simpa only [q,CandidateData.old,candidateData,nd] using c.ranks u
  have left (r : ℕ) (v : Fin n) : q.left r v.val=((evenOrder row c.o r v).val:ℚ) := by
    by_cases h : r<w.support.card
    · simpa [q,CandidateData.left,candidateData,nd,cnt,h,evenOrder] using (hr (⟨r,h⟩:Fin w.support.card)).2 v
    · simpa [q,CandidateData.left,candidateData,nd,cnt,h,evenOrder] using old v
  have right (r : ℕ) (v : Fin n) : q.right r v.val=((oddOrder c.o c.s c.t r v).val:ℚ) := by
    have qs : q.source=c.s.val := c.unS
    have qt : q.target=c.t.val := c.unT
    have qd : q.dim=n := nd
    by_cases h : r<n
    · let u : Fin n := ⟨r,h⟩
      change q.right u.val v.val=_
      rw [CandidateData.right,qs,qt,qd,old c.s,old c.t,old u,old v]
      simp only [u.isLt,true_and,Nat.cast_lt,Nat.cast_le,oddOrder,dif_pos h]
      by_cases e : u ∈ interval c.o c.s c.t
      · have hv := movedOrder_spec c.o e v
        simp only [Fin.val_fin_lt,Fin.val_fin_le] at *
        rw [show (movedOrder c.o c.s c.t ⟨r,h⟩ v).val = _ from hv]
        rcases interval_mem.mp e with ⟨lo,hi⟩
        simp only [lo,hi,and_self,ite_true,Fin.val_inj,apply_ite Nat.cast,Nat.cast_add,Nat.cast_one]
      · have g := mt interval_mem.mpr e
        change _= ((movedOrder c.o c.s c.t u v).val:ℚ)
        simp only [Fin.val_fin_lt,Fin.val_fin_le,g,ite_false,movedOrder,dif_neg e]
    · rw [oddOrder,dif_neg h]
      simpa only [CandidateData.right,qd,h,false_and,ite_false] using old v
  have mass (r : ℕ) : q.mass r = if r<w.support.card then w (evenOrder row c.o r) else 0 := by
    by_cases h : r<w.support.card
    · simpa [q,CandidateData.mass,candidateData,cnt,h,evenOrder] using (hr (⟨r,h⟩:Fin w.support.card)).1
    · simp [q,CandidateData.mass,candidateData,cnt,h]
  refine ⟨⟨row,?_,?_,?_,?_,?_⟩⟩
  · let j : Fin w.support.card := ⟨m.index 9,c.rowBound⟩
    refine ⟨j,(keepI oracle candidates m 9 (by decide)).symm,?_⟩
    ext v
    exact_mod_cast (((hr j).2 v).symm.trans (c.ranks v))
  · intro r hr v
    apply Eq.trans _ (left r v)
    simpa [lane] using (candidate_result oracle m r (r+r) v.val v.isLt hr (.inl rfl) nd dr).1
  · intro r hr v
    apply Eq.trans _ (right r v)
    simpa [lane] using (candidate_result oracle m r (r+r+1) v.val v.isLt hr (.inr rfl) nd dr).1
  · intro r hr
    apply Eq.trans _ (mass r)
    simpa using (candidate_result oracle m r (r+r) c.t.val c.t.isLt hr (.inl rfl) nd dr).2
  · intro r hr
    simpa using (candidate_result oracle m r (r+r+1) c.t.val c.t.isLt hr (.inr rfl) nd dr).2

private def batchOrder {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support) (o : Order n)
    (s t : Fin n) (h : ℕ) := if h%2=0 then evenOrder row o (h/2) else oddOrder o s t (h/2)

private theorem Batch.ranks {f : ValueFunction n} {w : Mixture n} {m : Files} {s t : Fin n} {o : Order n}
    (b : Batch f w m s t o) (h : Fin (2*(n+1))) (v : Fin n) :
    m.rat 20 (h.val*n+v.val) = ((batchOrder b.row o s t h.val v).val:ℚ) := by
  have hb := h.isLt
  by_cases e : h.val%2=0
  · have eq : h.val/2 + h.val/2 = h.val := by omega
    simpa only [batchOrder,e,ite_true,eq] using b.even (h.val/2) (by omega) v
  · have eq : h.val/2 + h.val/2+1 = h.val := by omega
    simpa only [batchOrder,if_neg e,eq] using b.odd (h.val/2) (by omega) v

private theorem columns_built {f : ValueFunction n} {w : Mixture n} (F : IntegralOracle n)
    (m : Files) {s t : Fin n} {o : Order n} (b : Batch f w m s t o) (nd : m.index 0=n)
    (h : Fin (2*(n+1))) (u : Fin (n+1)) :
    (greedyColumns.eval (values F) m).rat 21 (h.val*(n+1)+u.val) =
      augQ (shifted F) (batchOrder b.row o s t h.val) u := by
  rw [marginal_result _ m h u nd]
  cases u using Fin.cases with
  | zero => rfl
  | succ v =>
    rw [augQ_succ,values_shifted]
    exact marginal_order _ _ _ _ (b.ranks h) v

private structure View (n : ℕ) (o : Order n) (s t : Fin n) (m : Files) : Prop where
  dim : m.index 0=n
  dnum : m.rat 5 0=n
  src : m.index 7=s.val
  dst : m.index 8=t.val
  tnum : m.rat 14 0=t.val
  ranks : ∀ v : Fin n, m.rat 3 (m.index 9*n+v.val)=(o v).val

private def KeepsView (p : Kernel) := 0∉p.iWrites ∧ 7∉p.iWrites ∧ 8∉p.iWrites ∧ 9∉p.iWrites ∧
  5∉p.rWrites ∧ 14∉p.rWrites ∧ 3∉p.rWrites

private theorem View.frame {o : Order n} {s t : Fin n} {m z : Files} (v : View n o s t m)
    {p : Kernel} (fr : Frame p m z) (h : KeepsView p) : View n o s t z := by
  rcases h with ⟨d,src,dst,j,nu,tn,r⟩
  exact ⟨(fr.idx 0 d).trans v.dim,(congrFun (fr.rat 5 nu) 0).trans v.dnum,
    (fr.idx 7 src).trans v.src,(fr.idx 8 dst).trans v.dst,(congrFun (fr.rat 14 tn) 0).trans v.tnum,
    fun u ↦ by rw [fr.idx 9 j,fr.rat 3 r,v.ranks]⟩

private theorem chosen_view {f : ValueFunction n} {w : Mixture n} {m : Files} (c : Chosen f w m)
    (nd : m.index 0=n) (dr : m.rat 5 0=n) : View n c.o c.s c.t m :=
  ⟨nd,dr,c.unS,c.unT,c.tReg,c.ranks⟩

private def movedDiff (f : ValueFunction n) (o : Order n) (s t v u : Fin n) :=
  greedy f (movedOrder o s t v) u - greedy f o u

private def ColMatch (f : ValueFunction n) (o : Order n) (s t : Fin n) (m : Files) :=
  ∀ v u : Fin n, m.rat 21 ((v.val+v.val+1)*(n+1)+(u.val+1)) -
    m.rat 21 ((m.index 9+m.index 9)*(n+1)+(u.val+1)) = movedDiff f o s t v u

private theorem ColMatch.frame {f : ValueFunction n} {o : Order n} {s t : Fin n} {m z : Files}
    (h : ColMatch f o s t m) {p : Kernel} (fr : Frame p m z) (a : 9∉p.iWrites) (b : 21∉p.rWrites) :
    ColMatch f o s t z := by simpa only [ColMatch,fr.rat 21 b,fr.idx 9 a] using h

private theorem cols_match {g : ValueFunction n} {w : Mixture n} (F : IntegralOracle n)
    (m : Files) {s t : Fin n} {o : Order n} (b : Batch g w m s t o) (nd : m.index 0=n)
    (hn : w.support.card ≤ n) : ColMatch (normalize (values F)) o s t (greedyColumns.eval (values F) m) := by
  obtain ⟨j,ij,ho⟩ := b.chosenRow
  have hn' := j.isLt.trans_le hn
  intro v u
  let odd : Fin (2*(n+1)) := ⟨v.val+v.val+1,by have := v.isLt; omega⟩
  let even : Fin (2*(n+1)) := ⟨j.val+j.val,by omega⟩
  have eo : batchOrder b.row o s t even.val=o := by
    have a : even.val%2=0 := by dsimp [even]; omega
    have d : even.val/2=j.val := by dsimp [even]; omega
    simpa only [batchOrder,a,ite_true,d,evenOrder,dif_pos j.isLt] using ho
  have mo : batchOrder b.row o s t odd.val=movedOrder o s t v := by
    have a : odd.val%2≠0 := by dsimp [odd]; omega
    have d : odd.val/2=v.val := by dsimp [odd]; omega
    simp only [batchOrder,if_neg a,d,oddOrder,dif_pos v.isLt]
  rw [keepI (values F) greedyColumns m 9 (by decide),← ij]
  change _-_ = _
  exact congrArg₂ (·-·) (by simpa only [augQ_succ,mo,values_shifted,Fin.val_succ,odd] using columns_built F m b nd odd u.succ)
    (by simpa only [augQ_succ,eo,values_shifted,Fin.val_succ,even] using columns_built F m b nd even u.succ)

private theorem diff_sweep {g : ValueFunction n} {s t : Fin n} {o : Order n} (f : ValueFunction n)
    (m : Files) (v x y : Fin n) (view : View n o s t m) (cols : ColMatch g o s t m)
    (hv : m.index 2=v.val) :
    ((each 1 .vertices diffCell).eval f m).rat 22 (x.val*n+y.val) =
       if x=v then movedDiff g o s t v y else m.rat 22 (x.val*n+y.val) := by
  classical
  let P (i : ℕ) := x=v ∧ y.val=i
  have w := file_scan (f:=f) 1 .vertices diffCell m 22 (x.val*n+y.val) (by decide) P
    (movedDiff g o s t v y) (fun i hi ↦ by
      let z := scan f 1 .vertices diffCell m i
      have fr := scan_frame f 1 .vertices diffCell m i
      have zv : z.index 2=v.val := (fr.idx 2 (by decide)).trans hv
      have zi : z.index 1=i := (scan_control f 1 .vertices diffCell m i).1
      have zd : z.index 0=n := (fr.idx 0 (by decide)).trans view.dim
      have col : ColMatch g o s t z := cols.frame fr (by decide) (by decide)
      change (diffCell.eval f z).rat 22 _ = _
      simp only [diffCell,put,Kernel.eval,packFlag,put_at,grid_val,ix_val,nr,zd,zv,zi,
        show ∀ (a b : Expr) m, (a-b).value m=a.value m-b.value m from fun _ _ _ ↦ rfl,
        greedyAt,column,augAt,augDim,data,Expr.value,grid_val,twice,oddRow,Address.val,nr,ix_val,zd,zv,zi]
      by_cases e : P i
      · rcases e with ⟨rfl,rfl⟩; simpa only [P,eq_self,and_self,ite_true] using col x y
      · have ne : x.val*n+y.val ≠ v.val*n+i := fun h ↦ e ⟨Fin.ext ((address_eq y.isLt hi).mp h).1,
            ((address_eq y.isLt hi).mp h).2⟩
        simp only [if_neg ne,if_neg e]; rfl)
  have e : (∃ i < n, P i) ↔ x=v := ⟨fun ⟨_,_,h⟩ ↦ h.1,fun h ↦ ⟨y.val,y.isLt,h,rfl⟩⟩
  simpa only [Extent.val,e] using w

private def ZeroAt (f : ValueFunction n) (o : Order n) (s t : Fin n) (i : ℕ) :=
  ∃ v : Fin n, v.val=i ∧ v ∈ interval o s t ∧ movedDiff f o s t v v = 0

private theorem diag_check {g : ValueFunction n} {s t : Fin n} {o : Order n} (f : ValueFunction n)
    (m : Files) (v : Fin n) (view : View n o s t m) (hv : m.index 2=v.val) (iv : m.rat 122 0=v.val)
    (diag : m.rat 22 (v.val*n+v.val) = movedDiff g o s t v v) :
    (checkDiag.eval f m).rat 28 0 = if ZeroAt g o s t v.val then (v.val:ℚ) else m.rat 28 0 := by
  classical
  have h : ZeroAt g o s t v.val ↔ o s<o v ∧ o v≤o t ∧ movedDiff g o s t v v=0 := by
    constructor
    · rintro ⟨u,hu,hz,d⟩; obtain rfl := Fin.ext hu
      exact ⟨(interval_mem.mp hz).1,(interval_mem.mp hz).2,d⟩
    · exact fun ⟨a,b,d⟩ ↦ ⟨v,rfl,interval_mem.mpr ⟨a,b⟩,d⟩
  by_cases a : o s<o v <;> by_cases b : o v≤o t <;> by_cases d : movedDiff g o s t v v=0 <;>
    simp [checkDiag,onInterval,whenK,iteK,Kernel.eval,changeAt,idx,reg,rank,data,oldRank,put,set,
      Expr.value,Address.val,grid_val,ix_val,nr,zero,RationalTape.Literal.value,RationalTape.Test.value,packFlag,
      Files.put,view.dim,view.src,view.dst,hv,iv,view.ranks,diag,h,a,b,d]

private theorem diff_row {g : ValueFunction n} {s t : Fin n} {o : Order n} (f : ValueFunction n)
    (m : Files) (v : Fin n) (view : View n o s t m) (cols : ColMatch g o s t m)
    (hv : m.index 2=v.val) (iv : m.rat 122 0=v.val) :
    let z := diffRow.eval f m
    (∀ x y : Fin n, z.rat 22 (x.val*n+y.val) =
      if x=v then movedDiff g o s t v y else m.rat 22 (x.val*n+y.val)) ∧
    (z.rat 24 = Function.update (m.rat 24) v.val 0) ∧
    (z.rat 25 = Function.update (m.rat 25) v.val 0) ∧
    z.rat 28 0 = if ZeroAt g o s t v.val then (v.val:ℚ) else m.rat 28 0 := by
  let pre := cmds [put 24 (ix 2) zero,put 25 (ix 2) zero]
  let b := pre.eval f m
  let inner := each 1 .vertices diffCell
  let c := inner.eval f b
  have z_eq : diffRow.eval f m = checkDiag.eval f c := rfl
  have fr := pre.frame f m
  have fc := inner.frame f b
  have vb := view.frame fr (by unfold KeepsView; decide)
  have cb := cols.frame fr (by decide) (by decide)
  have ib := (fr.idx 2 (by decide)).trans hv
  have mat (x y : Fin n) : c.rat 22 (x.val*n+y.val) =
      if x=v then movedDiff g o s t v y else m.rat 22 (x.val*n+y.val) := by
    have eq : b.rat 22=m.rat 22 := fr.rat 22 (by decide)
    simpa only [c,inner,eq] using diff_sweep f b v x y vb cb ib
  have vd := vb.frame fc (by unfold KeepsView; decide)
  rw [z_eq]
  refine ⟨fun x y ↦ (congrFun (keepR f checkDiag c 22 (by decide)) _).trans (mat x y),?_,?_,?_⟩
  · rw [keepR f checkDiag c 24 (by decide),fc.rat _ (by decide)]
    simp [b,pre,cmds,put,Kernel.eval,packFlag,Files.put,ix_val,hv,zero,Expr.value,RationalTape.Literal.value]
  · rw [keepR f checkDiag c 25 (by decide),fc.rat _ (by decide)]
    simp [b,pre,cmds,put,Kernel.eval,packFlag,Files.put,ix_val,hv,zero,Expr.value,RationalTape.Literal.value]
  · rw [diag_check f c v vd ((fc.idx 2 (by decide)).trans ib)
      ((congrFun (fc.rat 122 (by decide)) 0).trans ((congrFun (fr.rat 122 (by decide)) 0).trans iv))
      (by simpa using mat v v),fc.rat _ (by decide),fr.rat _ (by decide)]

private def Diffs (g : ValueFunction n) (o : Order n) (s t : Fin n) (m : Files) :=
  ∀ v u : Fin n, m.rat 22 (v.val*n+u.val) = movedDiff g o s t v u

private theorem Diffs.frame {g : ValueFunction n} {o : Order n} {s t : Fin n} {m z : Files}
    (h : Diffs g o s t m) {p : Kernel} (fr : Frame p m z) (a : 22∉p.rWrites) :
    Diffs g o s t z := by simpa only [Diffs,fr.rat 22 a] using h

private theorem diffs_result {g : ValueFunction n} {s t : Fin n} {o : Order n} (f : ValueFunction n)
    (m : Files) (view : View n o s t m) (cols : ColMatch g o s t m) :
    let z := differences.eval f m
    Diffs g o s t z ∧ (∀ v : Fin n, z.rat 24 v.val=0 ∧ z.rat 25 v.val=0) ∧
    z.rat 28 0=optId (latest (ZeroAt g o s t) n) := by
  classical
  let a := (set 28 negOne).eval f m
  let z (i : ℕ) := scan f 2 .vertices diffRow a i
  have fr := (set 28 negOne).frame f m
  have va := view.frame fr (by unfold KeepsView; decide)
  have ca := cols.frame fr (by decide) (by decide)
  have step (v : Fin n) := diff_row f (z v.val) v
    (va.frame (scan_frame ..) (by unfold KeepsView; decide))
    (ca.frame (scan_frame ..) (by decide) (by decide)) (scan_control ..).1 (scan_control ..).2
  change Diffs g o s t (z n) ∧ (∀ v : Fin n,(z n).rat 24 v.val=0 ∧ (z n).rat 25 v.val=0) ∧ (z n).rat 28 0=_
  refine ⟨?_,?_,?_⟩
  · intro x y
    have h := file_scan (f:=f) 2 .vertices diffRow a 22 (x.val*n+y.val) (by decide) (x.val=·)
      (movedDiff g o s t x y) (fun i hi ↦ by
        let v : Fin n := ⟨i,hi⟩
        have h := (step v).1 x y
        by_cases e : x=v
        · subst x; simpa [v] using h
        · simpa only [if_neg e,if_neg (show x.val≠i from fun q ↦ e (Fin.ext q))] using h)
    have ex : ∃ i < n, x.val=i := ⟨x.val,x.isLt,rfl⟩
    exact h.trans (if_pos ex)
  · intro v
    constructor
    · change ((each 2 .vertices diffRow).eval f a).rat _ _=0
      simpa only [Extent.val,v.isLt,ite_true] using
        sweep (f:=f) 2 .vertices diffRow a 24 (by decide) (fun _ ↦ 0) (fun i hi ↦ (step ⟨i,hi⟩).2.1) v.val
    · change ((each 2 .vertices diffRow).eval f a).rat _ _=0
      simpa only [Extent.val,v.isLt,ite_true] using
        sweep (f:=f) 2 .vertices diffRow a 25 (by decide) (fun _ ↦ 0) (fun i hi ↦ (step ⟨i,hi⟩).2.2.1) v.val
  · let P (i : ℕ) (m : Files) := m.rat 28 0=optId (latest (ZeroAt g o s t) i)
    have base : P 0 (loopStore a 2 122 0 n) := by
      dsimp only [P]; rw [loop_r (by decide : 28≠122)]
      simp [a,set,Kernel.eval,reg,Expr.value,negOne,RationalTape.Literal.value,packFlag,Files.put,Address.val,latest,optId]
    apply scan_ind (f:=f) (j:=2) (b:=.vertices) (p:=diffRow) (m:=a) P base _ (le_refl n)
    intro i hi; dsimp only [P]; intro ih
    rw [loop_r (by decide : 28≠122),(step ⟨i,hi⟩).2.2.2]
    change (if ZeroAt g o s t i then _ else (z i).rat 28 0) = _
    change (z i).rat 28 0=_ at ih
    by_cases h : ZeroAt g o s t i <;> simp only [latest,h,ite_true,ite_false,optId,ih]

private def prefixSum (a : Fin n → ℚ) (k : ℕ) := ∑ v : Fin n with v.val<k, a v

private theorem prefix_zero (a : Fin n → ℚ) : prefixSum a 0=0 := by simp [prefixSum]
private theorem prefix_full (a : Fin n → ℚ) : prefixSum a n=∑ v, a v := by simp [prefixSum]
private theorem prefix_succ (a : Fin n → ℚ) (i : ℕ) (hi : i<n) :
    prefixSum a (i+1)=prefixSum a i+a ⟨i,hi⟩ := by
  have h : Finset.univ.filter (fun v : Fin n ↦ v.val < i+1) =
      insert ⟨i,hi⟩ (Finset.univ.filter (fun v : Fin n ↦ v.val < i)) := by
    ext v; simp [Fin.ext_iff]; omega
  unfold prefixSum; rw [h,Finset.sum_insert (by simp),add_comm]

private theorem scalar_accum (f : ValueFunction n) (m : Files) (j file pos : ℕ) (p : Kernel)
    (hf : file≠120+j) (a : Fin n → ℚ)
    (body : ∀ v : Fin n, let z := scan f j .vertices p m v.val
      ; (p.eval f z).rat file pos = z.rat file pos + a v) (k : ℕ) (hk : k≤n) :
    (scan f j .vertices p m k).rat file pos = m.rat file pos + prefixSum a k := by
  let P (i : ℕ) (z : Files) := z.rat file pos = m.rat file pos+prefixSum a i
  apply scan_ind (f:=f) (j:=j) (b:=.vertices) (p:=p) (m:=m) P _ _ hk
  · simp [P,loop_r hf,prefix_zero]
  · intro i hi; change i<n at hi; dsimp only [P]; intro ih
    rw [loop_r hf,body ⟨i,hi⟩,ih,prefix_succ _ _ hi,add_assoc]

private theorem interval_guard (f : ValueFunction n) (m : Files) (o : Order n) (s t v : Fin n)
    (view : View n o s t m) (j : ℕ) (hj : m.index j=v.val) (p : Kernel) :
    (onInterval (ix j) p).eval f m =
      if v∈interval o s t then p.eval f (packFlag m true) else packFlag m false := by
  by_cases h : o s<o v <;> by_cases g : o v≤o t <;>
    simp [onInterval,whenK,iteK,Kernel.eval,oldRank,rank,data,Expr.value,grid_val,nr,ix_val,
      packFlag,view.dim,view.src,view.dst,hj,view.ranks,RationalTape.Test.value,h,g,interval_mem]

private theorem view_flag {o : Order n} {s t : Fin n} {m : Files} (v : View n o s t m) (b : Bool) :
    View n o s t (packFlag m b) := ⟨v.dim,v.dnum,v.src,v.dst,v.tnum,v.ranks⟩

private def backAdd (g : ValueFunction n) (o : Order n) (s t v : Fin n) (κ : Fin n → ℚ) (u : Fin n) :=
  if u∈interval o s t ∧ o v<o u then -(κ u*movedDiff g o s t u v) else 0

@[local simp] private theorem add_expr (a b : Expr) (m : Files) : (a+b).value m=a.value m+b.value m := rfl
@[local simp] private theorem sub_expr (a b : Expr) (m : Files) : (a-b).value m=a.value m-b.value m := rfl
@[local simp] private theorem mul_expr (a b : Expr) (m : Files) : (a*b).value m=a.value m*b.value m := rfl
@[local simp] private theorem div_expr (a b : Expr) (m : Files) : (a/b).value m=a.value m/b.value m := rfl

private theorem back_term {g : ValueFunction n} {s t : Fin n} {o : Order n} (f : ValueFunction n)
    (m : Files) (κ : Fin n → ℚ) (v u : Fin n) (view : View n o s t m) (diff : Diffs g o s t m)
    (hu : m.index 1=u.val) (hv : m.index 2=v.val)
    (ready : u∈interval o s t → o v<o u → m.rat 24 u.val=κ u) :
    (backTerm.eval f m).rat 31 0 = m.rat 31 0 + backAdd g o s t v κ u := by
  rw [backTerm,interval_guard f m o s t u view 1 hu]
  by_cases inI : u∈interval o s t <;> by_cases later : o v<o u <;>
    simp [inI,later,backAdd,whenK,iteK,Kernel.eval,set,oldRank,rank,reg,kappa,changeAt,data,
      Expr.value,grid_val,Address.val,nr,ix_val,one,packFlag,Files.put,RationalTape.Test.value,RationalTape.FieldOp.value,
      view.dim,hv,hu,view.ranks,diff u v,ready,inI,later,sub_eq_add_neg]

private def rowRhs (t v : Fin n) : ℚ := if v=t then 1 else 0

private def SolvesRows (g : ValueFunction n) (o : Order n) (s t : Fin n) (κ : Fin n→ℚ) :=
  ∀ v ∈ interval o s t, 0<movedDiff g o s t v v ∧ 0≤κ v ∧
    κ v*movedDiff g o s t v v + ∑ u ∈ (interval o s t).filter (fun u ↦ o v<o u),
      κ u*movedDiff g o s t u v = rowRhs t v

private theorem back_sum {g : ValueFunction n} {o : Order n} {s t : Fin n} {κ : Fin n→ℚ}
    (sol : SolvesRows g o s t κ) (v : Fin n) (hv : v∈interval o s t) :
    (rowRhs t v+prefixSum (backAdd g o s t v κ) n) / movedDiff g o s t v v=κ v := by
  rw [prefix_full]
  have e : (∑ u : Fin n, backAdd g o s t v κ u) =
      -(∑ u ∈ (interval o s t).filter (fun u ↦ o v<o u), κ u*movedDiff g o s t u v) := by
    simp only [backAdd,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_neg_distrib]
    congr 2; ext u; simp [and_assoc]
  rw [e]; apply (div_eq_iff (sol v hv).1.ne').mpr
  linarith [(sol v hv).2.2]

private def backStart : Kernel := iteK .eq (idx 2) (reg 14) (set 31 one) (set 31 zero)

private theorem back_start (f : ValueFunction n) (m : Files) (t v : Fin n) (ri : m.rat 122 0=v.val)
    (rt : m.rat 14 0=t.val) : (backStart.eval f m).rat 31 0=rowRhs t v := by
  by_cases e : v=t <;> simp [backStart,iteK,idx,reg,set,zero,one,Kernel.eval,Expr.value,Address.val,
    RationalTape.Literal.value,RationalTape.Test.value,Files.put,packFlag,ri,rt,rowRhs,Fin.val_inj,e]

private theorem back_prefix {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) (κ : Fin n→ℚ) (v : Fin n) (view : View n o s t m) (diff : Diffs g o s t m)
    (hv : m.index 2=v.val) (ready : ∀ u∈interval o s t, o v<o u → m.rat 24 u.val=κ u)
    (k : ℕ) (hk : k≤n) :
    (scan f 1 .vertices backTerm m k).rat 31 0=m.rat 31 0+prefixSum (backAdd g o s t v κ) k := by
  apply scalar_accum f m 1 31 0 backTerm (by decide) _ _ k hk
  intro u
  have fr := scan_frame f 1 .vertices backTerm m u.val
  exact back_term f _ κ v u (view.frame fr (by unfold KeepsView; decide)) (diff.frame fr (by decide))
    (scan_control ..).1 ((fr.idx 2 (by decide)).trans hv)
    (fun hi later ↦ (congrFun (fr.rat 24 (by decide)) _).trans (ready u hi later))

private theorem back_row {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) {κ : Fin n→ℚ} (sol : SolvesRows g o s t κ) (v : Fin n) (inI : v∈interval o s t)
    (view : View n o s t m) (diff : Diffs g o s t m) (hv : m.index 2=v.val) (ri : m.rat 122 0=v.val)
    (ready : ∀ u∈interval o s t, o v<o u → m.rat 24 u.val=κ u) :
    (backRow.eval f m).rat 24 = Function.update (m.rat 24) v.val (κ v) := by
  let a := backStart.eval f m
  let b := (each 1 .vertices backTerm).eval f a
  have fa : Frame backStart m a := backStart.frame f m
  have fb : Frame (each 1 .vertices backTerm) a b := Kernel.frame ..
  have va := view.frame fa (by unfold KeepsView; decide)
  have da := diff.frame fa (by decide)
  have num : b.rat 31 0=rowRhs t v+prefixSum (backAdd g o s t v κ) n :=
    (back_prefix f a κ v va da ((fa.idx 2 (by decide)).trans hv)
      (fun u hu hl ↦ (congrFun (fa.rat 24 (by decide)) _).trans (ready u hu hl)) n le_rfl).trans
      (congrArg (·+_) (back_start f m t v ri view.tnum))
  have vb := va.frame fb (by unfold KeepsView; decide)
  have db := da.frame fb (by decide)
  have bi : b.index 2=v.val := (fb.idx 2 (by decide)).trans ((fa.idx 2 (by decide)).trans hv)
  have prev : b.rat 24=m.rat 24 := (fb.rat _ (by decide)).trans (fa.rat _ (by decide))
  change ((put 24 (ix 2) (reg 31 / changeAt (ix 2) (ix 2))).eval f b).rat 24 = _
  simp only [put,Kernel.eval,packFlag,Files.put,Function.update_self,ix_val,bi,div_expr,reg,changeAt,
    data,Expr.value,Address.val,grid_val,nr,ix_val,vb.dim,bi,num,db v v,back_sum sol v inI,prev]

private theorem back_visit {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) {κ : Fin n→ℚ} (sol : SolvesRows g o s t κ) (v : Fin n) (k : ℕ)
    (view : View n o s t m) (diff : Diffs g o s t m) (hv : m.index 2=v.val)
    (ri : m.rat 122 0=v.val) (rk : m.rat 124 0=k)
    (ready : n=k+1+(o v).val → ∀ u∈interval o s t, o v<o u → m.rat 24 u.val=κ u) :
    (backVisit.eval f m).rat 24 =
      if v∈interval o s t ∧ n=k+1+(o v).val then Function.update (m.rat 24) v.val (κ v) else m.rat 24 := by
  rw [backVisit,interval_guard f m o s t v view 2 hv]
  by_cases h : v∈interval o s t
  · simp only [if_pos h,true_and]
    have e : ((o v).val:ℚ)=(n:ℚ)-1-k ↔ n=k+1+(o v).val := by
      constructor
      · intro he
        exact_mod_cast (show (n:ℚ)=(k:ℚ)+1+(o v).val from by linarith)
      · intro he; have eq : (n:ℚ)=(k:ℚ)+1+(o v).val := by exact_mod_cast he
        linarith
    simp only [whenK,eval_if,oldRank,rank,data,reg,one,idx,sub_expr,Expr.value,grid_val,nr,ix_val,
      Address.val,packFlag,view.dim,hv,view.ranks,view.dnum,rk,RationalTape.Literal.value,RationalTape.Test.value,decide_eq_true_eq,e]
    by_cases he : n=k+1+(o v).val
    · simp only [he,h,and_self,ite_true,decide_true]
      exact back_row f (packFlag m true) sol v h (view_flag view true) diff hv ri (ready he)
    · simp [he,Kernel.eval]
  · simp [h,packFlag]

private def known (o : Order n) (s t : Fin n) (k i : ℕ) (v : Fin n) :=
  v∈interval o s t ∧ (n≤k+(o v).val ∨ (n=k+1+(o v).val ∧ v.val < i))

private def correctK (o : Order n) (s t : Fin n) (κ : Fin n→ℚ) (k i : ℕ) (m : Files) :=
  ∀ v : Fin n, m.rat 24 v.val = if known o s t k i v then κ v else 0

private theorem back_round {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) {κ : Fin n→ℚ} (sol : SolvesRows g o s t κ) (k : ℕ)
    (view : View n o s t m) (diff : Diffs g o s t m) (rk : m.rat 124 0=k)
    (old : correctK o s t κ k 0 m) (i : ℕ) (hi : i≤n) :
    correctK o s t κ k i (scan f 2 .vertices backVisit m i) := by
  classical
  let P := fun i z ↦ correctK o s t κ k i z
  apply scan_ind (f:=f) (j:=2) (b:=.vertices) (p:=backVisit) (m:=m) P _ _ hi
  · intro v; rw [loop_r (by decide : 24≠122)]; exact old v
  · intro j hj; dsimp only [P]; intro ih
    change j<n at hj
    let v : Fin n := ⟨j,hj⟩
    let z := scan f 2 .vertices backVisit m j
    have fr := scan_frame f 2 .vertices backVisit m j
    have ctl := scan_control f 2 .vertices backVisit m j
    have reads (eq : n=k+1+(o v).val) (u : Fin n) (hu : u∈interval o s t) (later : o v<o u) :
        z.rat 24 u.val=κ u := by
      have hk : known o s t k j u := ⟨hu,.inl (by change (o v).val < (o u).val at later; omega)⟩
      exact (ih u).trans (if_pos hk)
    have upd := back_visit f z sol v k (view.frame fr (by unfold KeepsView; decide)) (diff.frame fr (by decide))
      ctl.1 ctl.2 ((congrFun (fr.rat 124 (by decide)) 0).trans rk) reads
    intro u
    rw [loop_r (by decide : 24≠122)]
    change (backVisit.eval f z).rat 24 u.val=_
    rw [upd]
    by_cases eq : u=v
    · subst u; change _ = if known o s t k (j+1) v then _ else _
      have ev : v.val=j := rfl
      by_cases e : v∈interval o s t ∧ n=k+1+(o v).val
      · simp [e,known,ev,e.1,e.2]
      · simp only [if_neg e]
        have iff : known o s t k (j+1) v ↔ known o s t k j v := by
          unfold known; apply and_congr_right; intro h
          have hn : n≠k+1+(o v).val := fun hv ↦ e ⟨h,hv⟩
          omega
        simpa only [iff] using ih v
    · have vne : u.val≠v.val := fun e ↦ eq (Fin.ext e)
      have ne : u.val≠j := vne
      have diffIdx : (u.val < j+1) ↔ (u.val < j) := by omega
      have iff : known o s t k (j+1) u ↔ known o s t k j u := by simp only [known,diffIdx]
      by_cases e : v∈interval o s t ∧ n=k+1+(o v).val
      · rw [if_pos e,Function.update_of_ne vne]; exact (ih u).trans (by simp only [iff])
      · rw [if_neg e]; exact (ih u).trans (by simp only [iff])

private theorem back_prefix_ranks {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) {κ : Fin n→ℚ} (sol : SolvesRows g o s t κ)
    (view : View n o s t m) (diff : Diffs g o s t m) (zeroK : ∀ v : Fin n, m.rat 24 v.val=0) :
    ∀ k ≤ n, correctK o s t κ k 0 (scan f 4 .vertices backRound m k) := by
  classical
  let P := fun k z ↦ correctK o s t κ k 0 z
  have base : P 0 (loopStore m 4 124 0 n) := by
    intro v; rw [loop_r (by decide : 24≠124),zeroK]
    simp [known,not_le.mpr (o v).isLt]
  have step (k : ℕ) (hk : k<n) : let z := scan f 4 .vertices backRound m k
      ; P k z → P (k+1) (loopStore (backRound.eval f z) 4 124 (k+1) n) := by
    dsimp only; intro ih
    have fr := scan_frame f 4 .vertices backRound m k
    have h := back_round f _ sol k (view.frame fr (by unfold KeepsView; decide)) (diff.frame fr (by decide))
      (scan_control ..).2 ih n le_rfl
    intro v; rw [loop_r (by decide : 24≠124)]
    have e : known o s t k n v ↔ known o s t (k+1) 0 v := by
      unfold known; apply and_congr_right; intro _; have := v.isLt; omega
    exact (h v).trans (by simp only [e])
  exact fun k hk ↦ scan_ind (f:=f) (j:=4) (b:=.vertices) (p:=backRound) (m:=m) P base step hk

private theorem back_result {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) {κ : Fin n→ℚ} (sol : SolvesRows g o s t κ)
    (view : View n o s t m) (diff : Diffs g o s t m) (zeroK : ∀ v : Fin n, m.rat 24 v.val=0) :
    let z := (each 4 .vertices backRound).eval f m
    ∀ v : Fin n, z.rat 24 v.val = if v∈interval o s t then κ v else 0 := by
  have out := back_prefix_ranks f m sol view diff zeroK n le_rfl
  dsimp only; intro v; exact (out v).trans (by simp [known])

private def restrictedK (o : Order n) (s t : Fin n) (κ : Fin n→ℚ) (v : Fin n) :=
  if v ∈ interval o s t then κ v else 0

private def totalK (o : Order n) (s t : Fin n) (κ : Fin n→ℚ) :=
  ∑ v ∈ interval o s t, κ v

private theorem sum_restricted (o : Order n) (s t : Fin n) (κ : Fin n→ℚ) :
    ∑ v, restrictedK o s t κ v = totalK o s t κ := by simp [restrictedK,totalK,Finset.sum_ite]

private def positiveEx (o : Order n) (s t : Fin n) (κ : Fin n→ℚ) : Exchange n :=
  ⟨movedOrder o s t,fun v ↦ (1/totalK o s t κ)*restrictedK o s t κ v,1/totalK o s t κ⟩

private def zeroEx (o : Order n) (s t v : Fin n) : Exchange n :=
  ⟨movedOrder o s t,fun u ↦ if u=v then 1 else 0,0⟩

private theorem moved_props {f : ValueFunction n} (hf : Submodular f) {o : Order n} {s t : Fin n}
    (v : Fin n) (hv : v∈interval o s t) :
    MovedBefore o (movedOrder o s t v) s v ∧ 0≤movedDiff f o s t v v ∧
    (∀ u,u≠v → movedDiff f o s t v u≤0) ∧
    ∀ u,o u<o s ∨ o v<o u → movedDiff f o s t v u=0 :=
  ⟨movedOrder_spec o hv,moved_column hf (interval_mem.mp hv).1 (movedOrder_spec o hv)⟩

private theorem moved_sum (f : ValueFunction n) (o : Order n) (s t v : Fin n) :
    ∑ u, movedDiff f o s t v u = 0 := by simp [movedDiff,Finset.sum_sub_distrib,sum_greedy]

private theorem zero_triangular {f : ValueFunction n} (hf : Submodular f) {o : Order n} {s t v : Fin n}
    (hv : v∈interval o s t) (h0 : movedDiff f o s t v v=0) : Triangular f o s t (zeroEx o s t v) := by
  let c := movedDiff f o s t
  have h (u) : c v u≤0 := by
    by_cases hu : u=v
    · exact hu ▸ h0.le
    · exact (moved_props hf v hv).2.2.1 u hu
  have hz (u) : c v u=0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun u _ ↦ h u)).mp (moved_sum f o s t v) u (Finset.mem_univ _)
  refine ⟨moved_props hf,Or.inl ⟨rfl,v,hv,hz,fun _ _ ↦ rfl⟩,?_,?_,?_⟩
  · intro u _; change 0 ≤ if u=v then (1:ℚ) else 0; split <;> norm_num
  · change (∑ u ∈ interval o s t, if u=v then (1:ℚ) else 0)=1; simp [hv]
  · intro u; change (∑ w ∈ interval o s t, (if w=v then 1 else 0)*c w u) = 0*_
    simp [ite_mul,hz]

private theorem total_pos {f : ValueFunction n} {o : Order n} {s t : Fin n} {κ : Fin n→ℚ}
    (hst : o s<o t) (sol : SolvesRows f o s t κ) : 0<totalK o s t κ := by
  have ht : t∈interval o s t := interval_mem.mpr ⟨hst,le_rfl⟩
  have hf : (interval o s t).filter (fun u ↦ o t<o u) = ∅ := by
    apply Finset.filter_false_of_mem
    exact fun u hu ↦ not_lt_of_ge (interval_mem.mp hu).2
  have h := (sol t ht).2.2
  simp [hf,rowRhs] at h
  have p : 0<κ t*movedDiff f o s t t t := by linarith
  exact Finset.sum_pos' (fun v hv ↦ (sol v hv).2.1) ⟨t,ht,pos_of_mul_pos_left p (sol t ht).1.le⟩

private theorem positive_triangular {f : ValueFunction n} (hf : Submodular f) {o : Order n} {s t : Fin n}
    {κ : Fin n→ℚ} (hst : o s<o t) (sol : SolvesRows f o s t κ) : Triangular f o s t (positiveEx o s t κ) := by
  let d := 1/totalK o s t κ
  let c := movedDiff f o s t
  have hp : 0<d := one_div_pos.mpr (total_pos hst sol)
  have hu : d*totalK o s t κ=1 := by simp [d,(total_pos hst sol).ne']
  refine ⟨moved_props hf,Or.inr ⟨hp,κ,fun v hv ↦ ⟨(sol v hv).1,(sol v hv).2.1,?_,(sol v hv).2.2⟩,hu⟩,?_,?_,?_⟩
  · simp [positiveEx,restrictedK,hv]
  · intro v hv; change 0≤d*restrictedK o s t κ v
    simp only [restrictedK,if_pos hv]; exact mul_nonneg hp.le (sol v hv).2.1
  · change (∑ v ∈ interval o s t, d*restrictedK o s t κ v)=1
    rw [← Finset.mul_sum]; convert hu using 2
    exact Finset.sum_congr rfl (fun v hv ↦ if_pos hv)
  · intro u
    change (∑ v ∈ interval o s t, d*restrictedK o s t κ v*c v u)=d*direction s t u
    simp only [mul_assoc,← Finset.mul_sum]
    apply congrArg (d*·)
    calc
      _ = ∑ v ∈ interval o s t, κ v*c v u := Finset.sum_congr rfl fun v hv ↦ by simp [restrictedK,hv]
      _ = _ := lifted_rows hst c κ (fun v _ ↦ moved_sum f o s t v)
        (fun v hv ↦ (moved_props hf v hv).2.2.2) (fun v hv ↦ (sol v hv).2.2) u

private theorem kappa_sum (f : ValueFunction n) (m : Files) (K : Fin n→ℚ)
    (hk : ∀ v : Fin n, m.rat 24 v.val=K v) (k : ℕ) (h : k≤n) :
    (scan f 2 .vertices sumKappa m k).rat 31 0 = m.rat 31 0+prefixSum K k := by
  apply scalar_accum f m 2 31 0 sumKappa (by decide) _ _ k h
  intro v
  let z := scan f 2 .vertices sumKappa m v.val
  have zi : z.index 2=v.val := (scan_control ..).1
  have kv : z.rat 24 v.val=K v := (congrFun (scanR f 2 .vertices sumKappa m v.val 24 (by decide)) v.val).trans (hk v)
  change (sumKappa.eval f z).rat 31 0=z.rat 31 0+K v
  simp [sumKappa,set,Kernel.eval,packFlag,Files.put,reg,kappa,data,Expr.value,Address.val,ix_val,zi,kv,RationalTape.FieldOp.value]

private def Solved (e : Exchange n) (m : Files) := m.rat 29 0=e.delta ∧ ∀ v : Fin n,m.rat 25 v.val=e.share v

private theorem pos_solved {g : ValueFunction n} {o : Order n} {s t : Fin n} (f : ValueFunction n)
    (m : Files) {κ : Fin n→ℚ} (sol : SolvesRows g o s t κ) (view : View n o s t m)
    (diff : Diffs g o s t m) (zeroK : ∀ v : Fin n,m.rat 24 v.val=0) :
    Solved (positiveEx o s t κ) (positiveSolve.eval f m) := by
  let p := each 4 .vertices backRound
  let a := p.eval f m
  let b := (set 31 zero).eval f a
  let c := (each 2 .vertices sumKappa).eval f b
  let d := (set 29 (one / reg 31)).eval f c
  have key (v : Fin n) : b.rat 24 v.val=restrictedK o s t κ v :=
    (congrFun (keepR f (set 31 zero) a 24 (by decide)) v.val).trans (back_result f m sol view diff zeroK v)
  have total : c.rat 31 0 = totalK o s t κ := by
    have h := kappa_sum f b _ key n le_rfl
    have init : b.rat 31 0=0 := by simp [b,set,Kernel.eval,zero,Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put]
    exact h.trans (by rw [init,zero_add,prefix_full,sum_restricted])
  have delta : d.rat 29 0=1/totalK o s t κ := by
    simp [d,set,one,reg,Kernel.eval,Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put,total]
  have kd (v : Fin n) : d.rat 24 v.val=restrictedK o s t κ v :=
    (congrFun (keepR f (set 29 (one / reg 31)) c 24 (by decide)) _).trans
      ((congrFun (keepR f (each 2 .vertices sumKappa) b 24 (by decide)) _).trans (key v))
  change Solved _ ((each 2 .vertices putShare).eval f d)
  refine ⟨(congrFun (keepR f (each 2 .vertices putShare) d 29 (by decide)) 0).trans delta,?_⟩
  intro v
  have out := sweep (f:=f) 2 .vertices putShare d 25 (by decide)
    (fun i ↦ d.rat 29 0*d.rat 24 i) (fun i hi ↦ by
      let z := scan f 2 .vertices putShare d i
      have fr := scan_frame f 2 .vertices putShare d i
      have zi : z.index 2=i := (scan_control ..).1
      have kr : z.rat 24=d.rat 24 := fr.rat _ (by decide)
      have dr : z.rat 29=d.rat 29 := fr.rat _ (by decide)
      change (putShare.eval f z).rat 25=Function.update (z.rat 25) i _
      simp [putShare,put,Kernel.eval,reg,kappa,data,Expr.value,Address.val,ix_val,packFlag,Files.put,zi,kr,dr,RationalTape.FieldOp.value]) v.val
  exact out.trans (by simp [Extent.val,v.isLt,kd,delta,positiveEx])

private theorem zero_solved (f : ValueFunction n) (m : Files) (o : Order n) (s t v : Fin n)
    (diag : m.rat 28 0=v.val) (zs : ∀ u : Fin n, m.rat 25 u.val=0) :
    Solved (zeroEx o s t v) (zeroSolve.eval f m) := by
  let a := (set 29 zero).eval f m
  have za : a.rat 29 0=0 := by simp [a,set,zero,Kernel.eval,Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put]
  change Solved _ ((each 2 .vertices unitShare).eval f a)
  refine ⟨(congrFun (keepR f (each 2 .vertices unitShare) a 29 (by decide)) 0).trans za,?_⟩
  intro u
  let P (i : ℕ) := i=v.val ∧ u.val=i
  have res := file_scan (f:=f) 2 .vertices unitShare a 25 u.val (by decide) P 1 (fun i hi ↦ by
    let z := scan f 2 .vertices unitShare a i
    have ri : z.rat 122 0=i := (scan_control ..).2
    have zi : z.index 2=i := (scan_control ..).1
    have dv : z.rat 28 0=v.val := (congrFun (scanR f 2 .vertices unitShare a i 28 (by decide)) 0).trans diag
    change (unitShare.eval f z).rat 25 u.val=if P i then _ else z.rat 25 u.val
    by_cases e : i=v.val <;> by_cases h : u.val=i <;>
      simp [unitShare,whenK,iteK,Kernel.eval,idx,reg,put,one,RationalTape.Literal.value,RationalTape.Test.value,
        packFlag,Files.put,Function.update_apply,ix_val,Expr.value,Address.val,ri,zi,dv,P,h,e] <;> grind)
  have e : (∃ i < n,P i) ↔ u=v := by
    constructor
    · rintro ⟨i,_,e,h⟩; exact Fin.ext (h.trans e)
    · rintro rfl; exact ⟨u.val,u.isLt,rfl,rfl⟩
  have az : a.rat 25 u.val=0 := zs u
  exact res.trans (by by_cases h : u=v <;> simp only [Extent.val,zeroEx,az,e,h,ite_true,ite_false])

private structure SolveWitness (f : ValueFunction n) (o : Order n) (s t : Fin n) (m : Files) where
  ex : Exchange n
  triangular : Triangular f o s t ex
  moved : ex.moved=movedOrder o s t
  shareOutside : ∀ v∉interval o s t, ex.share v=0
  tapes : Solved ex m

private theorem solve_result {g : ValueFunction n} (hg : Submodular g) {o : Order n} {s t : Fin n}
    (f : ValueFunction n) (m : Files) (view : View n o s t m) (hst : o s<o t)
    (diff : Diffs g o s t m) (both : ∀ v : Fin n, m.rat 24 v.val=0 ∧ m.rat 25 v.val=0)
    (row : m.rat 28 0=optId (latest (ZeroAt g o s t) n)) :
    Nonempty (SolveWitness g o s t (solve.eval f m)) := by
  classical
  have spec := latest_spec (ZeroAt g o s t) n
  cases e : latest (ZeroAt g o s t) n with
  | none =>
    rw [e] at row spec
    have no (v : Fin n) (hv : v∈interval o s t) : 0<movedDiff g o s t v v :=
      (moved_props hg v hv).2.1.lt_of_ne fun he ↦ spec v.val v.isLt ⟨v,rfl,hv,he.symm⟩
    obtain ⟨κ,hκ⟩ := triangular_solve o t (movedDiff g o s t) (interval o s t) no
      (fun v hv ↦ (moved_props hg v hv).2.2.1)
    have sol : SolvesRows g o s t κ := fun v hv ↦ ⟨no v hv,hκ v hv⟩
    have eq : solve.eval f m=positiveSolve.eval f (packFlag m false) := by
      norm_num [solve,iteK,Kernel.eval,reg,Expr.value,Address.val,zero,RationalTape.Test.value,RationalTape.Literal.value,row,optId,packFlag]
    rw [eq]
    exact ⟨⟨positiveEx o s t κ,positive_triangular hg hst sol,rfl,
      fun v hv ↦ by simp [positiveEx,restrictedK,hv],
      pos_solved f (packFlag m false) sol (view_flag view false) diff (fun v ↦ (both v).1)⟩⟩
  | some i =>
    rw [e] at row spec
    obtain ⟨v,vi,hv,hz⟩ := spec.2.1
    have id : m.rat 28 0=v.val := by simpa only [optId,vi] using row
    have eq : solve.eval f m=zeroSolve.eval f (packFlag m true) := by
      simp [solve,iteK,Kernel.eval,reg,Expr.value,Address.val,zero,RationalTape.Test.value,RationalTape.Literal.value,id,packFlag]
    rw [eq]
    exact ⟨⟨zeroEx o s t v,zero_triangular hg hv hz,rfl,
      fun u hu ↦ by have ne : u≠v := fun e ↦ hu (e.symm ▸ hv); simp [zeroEx,ne],
      zero_solved f (packFlag m true) o s t v id (fun w ↦ (both w).2)⟩⟩

private theorem chosen_mass {g : ValueFunction n} {w : Mixture n} {o : Order n} {s t : Fin n}
    (f : ValueFunction n) (m : Files) (view : View n o s t m) {e : Exchange n}
    (sol : Solved e m) (hw : m.rat 2 (m.index 9)=w o) (pt : m.rat 4 t.val=point g w t) :
    (chooseMass.eval f m).rat 30 0=moveMass g w o t e := by
  by_cases d : e.delta=0 <;> by_cases h : -point g w t/e.delta < w o <;>
    simp [chooseMass,cmds,unlessEq,whenK,iteK,set,reg,data,coord,Kernel.eval,packFlag,Files.put,
      Expr.value,Address.val,ix_val,zero,RationalTape.Test.value,RationalTape.Literal.value,RationalTape.FieldOp.value,
      view.dst,hw,pt,sol.1,d,h,moveMass,min_def] <;> split_ifs <;> first | rfl | linarith

private theorem mass_writes (f : ValueFunction n) (m : Files) (x : ℕ) :
    (writeMass.eval f m).rat 23 x =
      if (∃ i < n,x=i+i+1) then m.rat 30 0*m.rat 25 (x/2)
      else if x=m.index 9+m.index 9 then m.rat 2 (m.index 9)-m.rat 30 0 else m.rat 23 x := by
  classical
  let p := put 23 (twice (ix 9)) (data 2 (ix 9)-reg 30)
  let a := p.eval f m
  have eq : a.rat 23 x = if x=m.index 9+m.index 9 then m.rat 2 (m.index 9)-m.rat 30 0 else m.rat 23 x := by
    simp [a,p,put,Kernel.eval,packFlag,put_at,twice,Address.val,ix_val,reg,data,Expr.value,RationalTape.FieldOp.value]
  change ((each 2 .vertices oddMass).eval f a).rat 23 x=_
  have r := file_scan (f:=f) 2 .vertices oddMass a 23 x (by decide) (fun i ↦ x=i+i+1)
    (m.rat 30 0*m.rat 25 (x/2)) (fun i hi ↦ by
      let z := scan f 2 .vertices oddMass a i
      have fr := scan_frame f 2 .vertices oddMass a i
      have zi : z.index 2=i := (scan_control ..).1
      have q : z.rat 30=m.rat 30 := fr.rat _ (by decide)
      have sh : z.rat 25=m.rat 25 := fr.rat _ (by decide)
      change (oddMass.eval f z).rat 23 x=if x=i+i+1 then _ else z.rat 23 x
      by_cases e : x=i+i+1 <;>
        simp [oddMass,put,Kernel.eval,reg,share,data,Expr.value,packFlag,put_at,oddRow,twice,Address.val,
          ix_val,zi,q,sh,e,RationalTape.FieldOp.value,show (i+i+1)/2=i by omega])
  exact r.trans (by simp only [Extent.val,eq])

private def evenId {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨i.val+i.val,by have := i.isLt; omega⟩
private def oddId {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨i.val+i.val+1,by have := i.isLt; omega⟩

private def lanes (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2*k) where
  toFun := Sum.elim evenId oddId
  invFun h := if h.val%2=0 then .inl ⟨h.val/2,by have := h.isLt; omega⟩
    else .inr ⟨h.val/2,by have := h.isLt; omega⟩
  left_inv i := by
    cases i with
    | inl i => simp [evenId,show (i.val+i.val)%2=0 by omega,show (i.val+i.val)/2=i.val by omega]
    | inr i => simp [oddId,show (i.val+i.val+1)%2≠0 by omega,show (i.val+i.val+1)/2=i.val by omega]
  right_inv h := by
    by_cases e : h.val%2=0 <;> simp only [e,ite_true,ite_false,Sum.elim_inl,Sum.elim_inr] <;> apply Fin.ext <;> dsimp [oddId,evenId] <;> omega

private theorem sum_lanes {A : Type*} [AddCommMonoid A] {k : ℕ} (a : Fin (2*k) → A) :
    ∑ h,a h = (∑ i : Fin k,a (evenId i)) + ∑ i : Fin k,a (oddId i) := by
  rw [← (lanes k).sum_comp a,Fintype.sum_sum_type]; rfl

private theorem pad_sum {A : Type*} [AddCommMonoid A] {k l : ℕ} (h : k ≤ l) (a : Fin l→A) (b : Fin k→A)
    (inside : ∀ i : Fin k,a (i.castLE h)=b i) (outside : ∀ i : Fin l,k ≤ i.val → a i=0) :
    ∑ i,a i = ∑ i,b i := by
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (fun x y e ↦ Fin.ext (congrArg (Fin.val (n:=l)) e)) b a _ (fun i ↦ (inside i).symm)
  intro i hi; apply outside
  exact le_of_not_gt fun e ↦ hi ⟨⟨i.val,e⟩,Fin.ext rfl⟩

private def initMass {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support) (r : ℕ) :=
  if h : r<w.support.card then w (row ⟨r,h⟩).val else 0

private def afterMass {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support)
    (j : Fin w.support.card) (e : Exchange n) (a : ℚ) (h : Fin (2*(n+1))) : ℚ :=
  let r := h.val/2
  if h.val%2=0 then initMass row r-(if r=j.val then a else 0)
  else if lt : r<n then a*e.share ⟨r,lt⟩ else 0

private theorem even_mass {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support)
    (j : Fin w.support.card) (e : Exchange n) (a : ℚ) (r : Fin (n+1)) :
    afterMass row j e a (evenId r)=initMass row r.val-(if r.val=j.val then a else 0) := by
  simp only [evenId,afterMass,show (r.val+r.val)%2=0 by omega,show (r.val+r.val)/2=r.val by omega,ite_true]

private theorem odd_mass {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support)
    (j : Fin w.support.card) (e : Exchange n) (a : ℚ) (r : Fin (n+1)) :
    afterMass row j e a (oddId r)=if lt : r.val<n then a*e.share ⟨r.val,lt⟩ else 0 := by
  simp only [oddId,afterMass,if_neg (show (r.val+r.val+1)%2≠0 by omega),show (r.val+r.val+1)/2=r.val by omega]

private theorem even_order {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support)
    (o : Order n) (s t : Fin n) (r : Fin (n+1)) :
    batchOrder row o s t (evenId r).val=evenOrder row o r.val := by
  simp only [batchOrder,evenId,show (r.val+r.val)%2=0 by omega,show (r.val+r.val)/2=r.val by omega,ite_true]

private theorem odd_order {w : Mixture n} (row : Fin w.support.card ≃ ↥w.support)
    (o : Order n) (s t : Fin n) (r : Fin (n+1)) :
    batchOrder row o s t (oddId r).val=oddOrder o s t r.val := by
  simp only [batchOrder,oddId,if_neg (show (r.val+r.val+1)%2≠0 by omega),show (r.val+r.val+1)/2=r.val by omega]

private theorem expand_mass {f : ValueFunction n} {w : Mixture n} {m : Files} {o : Order n} {s t : Fin n}
    (row : Fin w.support.card ≃ ↥w.support) (hn : w.support.card≤n+1) (j : Fin w.support.card)
    (oj : (row j).val=o) (e : SolveWitness f o s t m) (a : ℚ) :
    ∑ h : Fin (2*(n+1)),Finsupp.single (batchOrder row o s t h.val) (afterMass row j e.ex a h) =
      redistribute w o s t e.ex a := by
  classical
  have base : (∑ r : Fin (n+1), Finsupp.single (evenOrder row o r.val) (initMass row r.val))=w := by
    rw [pad_sum hn (fun r ↦ Finsupp.single (evenOrder row o r.val) (initMass row r.val)) (fun i ↦ Finsupp.single (row i).val (w (row i).val))
      (fun i ↦ by simp [evenOrder,initMass,i.isLt]) (fun i hi ↦ by simp [initMass,not_lt.mpr hi])]
    rw [show (∑ i : Fin w.support.card,Finsupp.single (row i).val (w (row i).val)) =
        ∑ o : w.support,Finsupp.single o.val (w o.val) from row.sum_comp (fun o : w.support ↦ Finsupp.single o.val (w o.val))]
    simpa [Finsupp.sum] using (Finsupp.sum_single w)
  let sel : Fin (n+1) := j.castLE hn
  have oe : evenOrder row o sel.val=o := by simp [sel,evenOrder,j.isLt,oj]
  have removed : (∑ i : Fin (n+1), Finsupp.single (evenOrder row o i.val) (if i.val=j.val then a else 0)) =
      Finsupp.single o a := by
    rw [Finset.sum_eq_single sel]
    · simp [sel,evenOrder,j.isLt,oj]
    · intro b _ hb
      have ne : b.val≠j.val := fun h ↦ hb (Fin.ext h)
      simp [ne]
    · simp
  have odd : (∑ r : Fin (n+1),Finsupp.single (oddOrder o s t r.val) (if h : r.val<n then a*e.ex.share ⟨r.val,h⟩ else 0)) =
      ∑ v ∈ interval o s t,Finsupp.single (e.ex.moved v) (a*e.ex.share v) := by
    rw [pad_sum (show n≤n+1 by omega) (fun r ↦ Finsupp.single (oddOrder o s t r.val) (if h : r.val<n then a*e.ex.share ⟨r.val,h⟩ else 0)) (fun v ↦ Finsupp.single (e.ex.moved v) (a*e.ex.share v))
      (fun v ↦ by simp [oddOrder,v.isLt,e.moved]) (fun i hi ↦ by simp [not_lt.mpr hi])]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv ↦ by simp [e.shareOutside v hv])).symm
  rw [sum_lanes]
  simp only [even_order,odd_order,even_mass,odd_mass,Finsupp.single_sub,Finset.sum_sub_distrib,base,removed,odd,redistribute]

private theorem mass_nonneg {f : ValueFunction n} {w : Mixture n} {m : Files} {o : Order n} {s t : Fin n}
    (cw : ConvexWeights w) (row : Fin w.support.card ≃ ↥w.support) (j : Fin w.support.card)
    (oj : (row j).val=o) (e : SolveWitness f o s t m) (piv : Pivot f w s t o)
    (h : Fin (2*(n+1))) : 0≤afterMass row j e.ex (moveMass f w o t e.ex) h := by
  let a := moveMass f w o t e.ex
  have hd : 0≤e.ex.delta := e.triangular.2.1.elim (fun he ↦ he.1.ge) (fun he ↦ he.1.le)
  have ha : 0≤a := by unfold a moveMass; split <;> first | exact coeff_nonneg cw o | exact le_min (coeff_nonneg cw o) (div_nonneg (neg_nonneg.mpr piv.1.le) hd)
  have cap : a≤w o := by dsimp [a,moveMass]; split <;> first | rfl | exact min_le_left .. 
  obtain ⟨r,er⟩ := (lanes (n+1)).surjective h
  cases r with
  | inl i =>
    change evenId i=h at er; subst h; rw [even_mass]
    by_cases he : i.val=j.val
    · simpa only [he,ite_true,initMass,dif_pos j.isLt,oj,sub_nonneg] using cap
    · simp only [if_neg he,sub_zero,initMass]; split <;> first | exact coeff_nonneg cw _ | rfl
  | inr i =>
    change oddId i=h at er; subst h; rw [odd_mass]
    split_ifs with h
    · apply mul_nonneg ha
      by_cases inI : (⟨i.val,h⟩:Fin n)∈interval o s t
      · exact e.triangular.2.2.1 _ inI
      · rw [e.shareOutside _ inI]
    · rfl

private structure Incoming (F : IntegralOracle n) (raw : Mixture n) (m : Files) where
  order : Fin (2*(n+1)) → Order n
  mass : Fin (2*(n+1)) → ℚ
  ranks : ∀ h (v : Fin n), m.rat 20 (h.val*n+v.val)=((order h v).val:ℚ)
  columns : ∀ h (u : Fin (n+1)), m.rat 21 (h.val*(n+1)+u.val)=augQ F (order h) u
  weights : ∀ h, m.rat 23 h.val=mass h
  nonneg : ∀ h,0≤mass h
  expand : ∑ h,Finsupp.single (order h) (mass h)=raw

private theorem Incoming.mem {F : IntegralOracle n} {raw : Mixture n} {m : Files}
    (b : Incoming F raw m) (h) (hp : 0<b.mass h) : b.order h ∈ raw.support := by
  rw [Finsupp.mem_support_iff,← DFunLike.congr_fun b.expand (b.order h),Finsupp.finsetSum_apply]
  apply ne_of_gt
  apply Finset.sum_pos' (fun i _ ↦ by
    simp only [Finsupp.single_apply]; split <;> first | exact b.nonneg _ | rfl)
  exact ⟨h,Finset.mem_univ _,by simpa using hp⟩

private theorem Incoming.vector {F : IntegralOracle n} {raw : Mixture n} {m : Files}
    (b : Incoming F raw m) (cw : ConvexWeights raw) :
    (∑ h,b.mass h • augQ F (b.order h))=Fin.cons (α:=fun _ ↦ ℚ) 1 (point (values F) raw) := by
  funext u
  cases u using Fin.cases with
  | zero =>
    have eq := congrArg (Finsupp.linearCombination ℚ (fun _ : Order n ↦ (1:ℚ))) b.expand
    simp only [map_sum,Finsupp.linearCombination_single,smul_eq_mul,mul_one,mass_eval,cw.2] at eq
    simpa [Finset.sum_apply] using eq
  | succ v =>
    have eq := congrArg (Finsupp.linearCombination ℚ (fun o ↦ greedy (values F) o v)) b.expand
    simp only [map_sum,Finsupp.linearCombination_single,smul_eq_mul,point_eval] at eq
    simpa [Finset.sum_apply] using eq

private def Batch.frame {g : ValueFunction n} {w : Mixture n} {o : Order n} {s t : Fin n} {m z : Files}
    (b : Batch g w m s t o) {p : Kernel} (fr : Frame p m z) (i : 9∉p.iWrites)
    (r : 20∉p.rWrites) (wts : 23∉p.rWrites) : Batch g w z s t o :=
  ⟨b.row,by simpa only [fr.idx 9 i] using b.chosenRow,
    fun j hj v ↦ (congrFun (fr.rat 20 r) _).trans (b.even j hj v),
    fun j hj v ↦ (congrFun (fr.rat 20 r) _).trans (b.odd j hj v),
    fun j hj ↦ (congrFun (fr.rat 23 wts) _).trans (b.leftWeight j hj),
    fun j hj ↦ (congrFun (fr.rat 23 wts) _).trans (b.rightWeight j hj)⟩

private structure Prepared (F : IntegralOracle n) (g : ValueFunction n) (w : Mixture n)
    (o : Order n) (s t : Fin n) (m : Files) where
  view : View n o s t m
  batch : Batch g w m s t o
  cols : ∀ (h : Fin (2*(n+1))) (u : Fin (n+1)),m.rat 21 (h.val*(n+1)+u.val)=
    augQ F (batchOrder batch.row o s t h.val) u
  wt : m.rat 2 (m.index 9)=w o
  pt : ∀ v : Fin n,m.rat 4 v.val=point g w v

private def KeepsPrepared (p : Kernel) := KeepsView p ∧ 20∉p.rWrites ∧ 21∉p.rWrites ∧
  23∉p.rWrites ∧ 2∉p.rWrites ∧ 4∉p.rWrites

private def Prepared.frame {F : IntegralOracle n} {g : ValueFunction n} {w : Mixture n} {o : Order n}
    {s t : Fin n} {m z : Files} (d : Prepared F g w o s t m) {p : Kernel} (fr : Frame p m z)
    (keep : KeepsPrepared p) : Prepared F g w o s t z := by
  obtain ⟨v,r,c,wts,a,x⟩ := keep
  have ix := v.2.2.2.1
  exact ⟨d.view.frame fr v,d.batch.frame fr ix r wts,
    fun h u ↦ (congrFun (fr.rat 21 c) _).trans (d.cols h u),
    by rw [fr.idx 9 ix,fr.rat 2 a,d.wt],fun u ↦ (congrFun (fr.rat 4 x) _).trans (d.pt u)⟩

private theorem prepare_result {w : Mixture n} (F : IntegralOracle n) (m : Files)
    (c : Chosen (normalize (values F)) w m) (disp : displays (normalize (values F)) w (m.pack n))
    (nd : m.index 0=n) (dr : m.rat 5 0=n) (hn : w.support.card≤n) :
    let a := candidates.eval (values F) m
    let z := greedyColumns.eval (values F) a
    Nonempty (Prepared (shifted F) (normalize (values F)) w c.o c.s c.t z) ∧
      ColMatch (normalize (values F)) c.o c.s c.t z := by
  obtain ⟨b⟩ := batch_built (values F) m c disp nd dr
  let a := candidates.eval (values F) m
  let z := greedyColumns.eval (values F) a
  have fa : Frame candidates m a := candidates.frame _ _
  have fz : Frame greedyColumns a z := greedyColumns.frame _ _
  have va := (chosen_view c nd dr).frame fa (by unfold KeepsView; decide)
  have vb := va.frame fz (by unfold KeepsView; decide)
  let kept := b.frame fz (by decide) (by decide) (by decide)
  refine ⟨⟨⟨vb,kept,columns_built F a b va.dim,?_,?_⟩⟩,cols_match F a b va.dim hn⟩
  · rw [fz.idx 9 (by decide),fa.idx 9 (by decide),fz.rat 2 (by decide),fa.rat 2 (by decide)]
    exact c.weight
  · intro u; rw [fz.rat 4 (by decide),fa.rat 4 (by decide)]; exact disp.2.1 u

private def SolveWitness.frame {g : ValueFunction n} {o : Order n} {s t : Fin n} {m z : Files}
    (e : SolveWitness g o s t m) {p : Kernel} (fr : Frame p m z) (d : 29∉p.rWrites) (sh : 25∉p.rWrites) :
    SolveWitness g o s t z :=
  ⟨e.ex,e.triangular,e.moved,e.shareOutside,(congrFun (fr.rat 29 d) 0).trans e.tapes.1,
    fun v ↦ (congrFun (fr.rat 25 sh) _).trans (e.tapes.2 v)⟩

private theorem incoming_result {F : IntegralOracle n} {g : ValueFunction n} {w : Mixture n} {o : Order n}
    {s t : Fin n} (f : ValueFunction n) (m : Files) (p : Prepared F g w o s t m)
    (e : SolveWitness g o s t m) (cw : ConvexWeights w) (piv : Pivot g w s t o)
    (hn : w.support.card≤n+1) (mass : m.rat 30 0=moveMass g w o t e.ex) :
    Nonempty (Incoming F (redistribute w o s t e.ex (moveMass g w o t e.ex)) (writeMass.eval f m)) := by
  classical
  obtain ⟨j,hj,ho⟩ := p.batch.chosenRow
  let a := moveMass g w o t e.ex
  have fr := writeMass.frame f m
  refine ⟨⟨fun h ↦ batchOrder p.batch.row o s t h.val,afterMass p.batch.row j e.ex a,
    fun h v ↦ (congrFun (fr.rat 20 (by decide)) _).trans (p.batch.ranks h v),
    fun h u ↦ (congrFun (fr.rat 21 (by decide)) _).trans (p.cols h u),?_,
    mass_nonneg cw p.batch.row j ho e piv,expand_mass p.batch.row hn j ho e a⟩⟩
  intro h
  obtain ⟨i,ei⟩ := (lanes (n+1)).surjective h
  cases i with
  | inl i =>
    change evenId i=h at ei; subst h
    rw [even_mass,mass_writes]
    change (if ∃ j < n,i.val+i.val=j+j+1 then _ else if i.val+i.val=m.index 9+m.index 9 then _ else _) = _
    have no : ¬∃ j < n,i.val+i.val=j+j+1 := by omega
    rw [if_neg no,← hj]
    by_cases same : i.val=j.val
    · simp only [same,ite_true,initMass,dif_pos j.isLt,ho,eq_self]
      exact congrArg₂ (·-·) ((congrArg (m.rat 2) hj).trans p.wt) mass
    · have ne : i.val+i.val ≠ j.val+j.val := by omega
      rw [if_neg ne,if_neg same,sub_zero]
      change m.rat 23 (i.val+i.val)=_
      rw [p.batch.leftWeight i.val i.isLt]
      by_cases ok : i.val<w.support.card <;> simp [initMass,evenOrder,ok]
  | inr i =>
    change oddId i=h at ei; subst h
    rw [odd_mass,mass_writes]
    have ik : (oddId i).val=i.val+i.val+1 := rfl
    rw [ik]
    by_cases ok : i.val<n
    · have ex : ∃ j < n,i.val+i.val+1=j+j+1 := ⟨i.val,ok,rfl⟩
      rw [if_pos ex,dif_pos ok,show (i.val+i.val+1)/2=i.val by omega,mass]
      exact congrArg _ (e.tapes.2 ⟨i.val,ok⟩)
    · have ex : ¬∃ j < n,i.val+i.val+1=j+j+1 := by omega
      rw [if_neg ex,dif_neg ok,if_neg (show i.val+i.val+1≠m.index 9+m.index 9 by omega)]
      exact p.batch.rightWeight i.val i.isLt

private structure BeforeReduction (F : IntegralOracle n) (w : Mixture n) (m : Files) where
  s : Fin n
  t : Fin n
  o : Order n
  ex : Exchange n
  pivot : Pivot (normalize (values F)) w s t o
  triangular : Triangular (normalize (values F)) o s t ex
  input : Incoming (shifted F) (redistribute w o s t ex (moveMass (normalize (values F)) w o t ex)) m
  view : View n o s t m
  pt : ∀ v : Fin n,m.rat 4 v.val=point (normalize (values F)) w v
  delta : m.rat 29 0=ex.delta
  amount : m.rat 30 0=moveMass (normalize (values F)) w o t ex

private theorem exchanged {w : Mixture n} (F : IntegralOracle n) (m : Files) {o : Order n} {s t : Fin n}
    (p : Prepared (shifted F) (normalize (values F)) w o s t m)
    (hs : Submodular (normalize (values F))) (piv : Pivot (normalize (values F)) w s t o)
    (cw : ConvexWeights w) (hn : w.support.card≤n+1) (cm : ColMatch (normalize (values F)) o s t m) :
    Nonempty (BeforeReduction F w (exchange.eval (values F) m)) := by
  let f := values F
  let a := differences.eval f m
  let b := solve.eval f a
  let c := chooseMass.eval f b
  let z := writeMass.eval f c
  have fa : Frame differences m a := differences.frame f m
  have fb : Frame solve a b := solve.frame f a
  have fc : Frame chooseMass b c := chooseMass.frame f b
  have fz : Frame writeMass c z := writeMass.frame f c
  have pa := p.frame fa (by unfold KeepsPrepared KeepsView; decide)
  have pb := pa.frame fb (by unfold KeepsPrepared KeepsView; decide)
  have pc := pb.frame fc (by unfold KeepsPrepared KeepsView; decide)
  obtain ⟨df,zeros,which⟩ := diffs_result f m p.view cm
  obtain ⟨e⟩ := solve_result hs f a pa.view piv.2.2.2.2.2.2.2.1 df zeros which
  let e' := e.frame fc (by decide) (by decide)
  have mass : c.rat 30 0=moveMass (normalize f) w o t e'.ex :=
    chosen_mass f b pb.view e.tapes pb.wt (pb.pt t)
  obtain ⟨input⟩ := incoming_result f c pc e' cw piv hn mass
  exact ⟨⟨s,t,o,e'.ex,piv,e'.triangular,input,pc.view.frame fz (by unfold KeepsView; decide),
    fun v ↦ (congrFun (fz.rat 4 (by decide)) _).trans (pc.pt v),
    (congrFun (fz.rat 29 (by decide)) 0).trans e'.tapes.1,
    (congrFun (fz.rat 30 (by decide)) 0).trans mass⟩⟩

private theorem write_row (f : ValueFunction n) (m : Files) (j : ℕ) (b : Extent) (p : Kernel)
    (file r : ℕ) (hf : file≠120+j) (val : Fin (b.val n)→ℚ)
    (putCell : ∀ u : Fin (b.val n), let z := scan f j b p m u.val
      ; (∀ x : ℕ,z.rat file (x*b.val n+u.val)=m.rat file (x*b.val n+u.val)) →
        (p.eval f z).rat file=Function.update (z.rat file) (r*b.val n+u.val) (val u))
    (k : ℕ) (hk : k≤b.val n) (x : ℕ) (v : Fin (b.val n)) :
    (scan f j b p m k).rat file (x*b.val n+v.val) =
      if x=r ∧ v.val<k then val v else m.rat file (x*b.val n+v.val) := by
  let P (i : ℕ) (z : Files) := ∀ (x : ℕ) (v : Fin (b.val n)),z.rat file (x*b.val n+v.val)=
    if x=r ∧ v.val < i then val v else m.rat file (x*b.val n+v.val)
  have base : P 0 (loopStore m j (120+j) 0 (b.val n)) := by
    intro x v; simp [loop_r hf]
  have step (i : ℕ) (hi : i<b.val n) : let z := scan f j b p m i
      ; P i z → P (i+1) (loopStore (p.eval f z) j (120+j) (i+1) (b.val n)) := by
    dsimp only; intro ih x v
    let u : Fin (b.val n) := ⟨i,hi⟩
    have fresh (x : ℕ) := ih x u
    have eq := putCell u (fun x ↦ (fresh x).trans (if_neg (by simp [u])))
    rw [loop_r hf,eq,Function.update_apply]
    by_cases key : x=r ∧ v.val=i
    · obtain ⟨rfl,ev⟩ := key
      have vu : v=u := Fin.ext ev
      subst v; simp [u]
    · have ne : x*b.val n+v.val≠r*b.val n+u.val := fun h ↦ key ((address_eq v.isLt hi).mp h)
      rw [if_neg ne,ih]
      have e : (x=r ∧ v.val < i+1) ↔ (x=r ∧ v.val < i) := by omega
      simp only [e]
  exact scan_ind (f:=f) (j:=j) (b:=b) (p:=p) (m:=m) P base step hk x v

private theorem write_rows (f : ValueFunction n) (m : Files) (j : ℕ) (b : Extent) (p : Kernel)
    (file : ℕ) (hf : file≠120+j) (val : Fin (b.val n)→Fin (b.val n)→ℚ)
    (putRow : ∀ i : Fin (b.val n), let z := scan f j b p m i.val
      ; (∀ x y : Fin (b.val n),z.rat file (x.val*b.val n+y.val)=
          if x.val < i.val then val x y else m.rat file (x.val*b.val n+y.val)) →
        ∀ x y : Fin (b.val n),(p.eval f z).rat file (x.val*b.val n+y.val)=
          if x=i then val x y else z.rat file (x.val*b.val n+y.val))
    (k : ℕ) (hk : k≤b.val n) (x y : Fin (b.val n)) :
    (scan f j b p m k).rat file (x.val*b.val n+y.val)=
      if x.val<k then val x y else m.rat file (x.val*b.val n+y.val) := by
  let P (i : ℕ) (z : Files) := ∀ x y : Fin (b.val n),z.rat file (x.val*b.val n+y.val)=
    if x.val < i then val x y else m.rat file (x.val*b.val n+y.val)
  have base : P 0 (loopStore m j (120+j) 0 (b.val n)) := by intro x y; simp [loop_r hf]
  have step (i : ℕ) (hi : i<b.val n) : let z := scan f j b p m i
      ; P i z → P (i+1) (loopStore (p.eval f z) j (120+j) (i+1) (b.val n)) := by
    dsimp only; intro ih x y
    rw [loop_r hf,putRow ⟨i,hi⟩ ih x y,ih]
    by_cases h : x.val=i
    · have e : x=⟨i,hi⟩ := Fin.ext h; simp [e]
    · have e : x≠⟨i,hi⟩ := fun e ↦ h (congrArg Fin.val e)
      simp only [if_neg e,show (x.val < i+1) ↔ (x.val < i) by omega]
  exact scan_ind (f:=f) (j:=j) (b:=b) (p:=p) (m:=m) P base step hk x y

private theorem accum_indexed (f : ValueFunction n) (m : Files) (j file pos : ℕ) (b : Extent) (p : Kernel)
    (hf : file≠120+j) (a : Fin (b.val n) → ℚ)
    (body : ∀ v : Fin (b.val n), let z := scan f j b p m v.val
      ; (p.eval f z).rat file pos = z.rat file pos + a v) (k : ℕ) (hk : k≤b.val n) :
    (scan f j b p m k).rat file pos = m.rat file pos + prefixSum a k := by
  let P (i : ℕ) (z : Files) := z.rat file pos = m.rat file pos+prefixSum a i
  apply scan_ind (f:=f) (j:=j) (b:=b) (p:=p) (m:=m) P _ _ hk
  · simp [P,loop_r hf,prefix_zero]
  · intro i hi; dsimp only [P]; intro ih
    rw [loop_r hf,body ⟨i,hi⟩,ih,prefix_succ a i hi,add_assoc]

private abbrev Slots (n : ℕ) := Fin (n+1)
private abbrev Labels (n : ℕ) := Fin (2*(n+1))
private abbrev Tableau (n : ℕ) := Reduction.Basis (Slots n) (Labels n)

private def slotCode (v : Option (Labels n)) : ℚ := v.elim (-1) (fun j ↦ (j.val:ℚ))

private structure InTable (m : Files) (b : Tableau n) : Prop where
  slot : ∀ i, m.rat 32 i.val=slotCode (b.slot i)
  weight : ∀ i,m.rat 33 i.val=b.weight i
  inv : ∀ i j,m.rat 34 (i.val*(n+1)+j.val)=b.inv i j

private def KeepsTable (p : Kernel) := 32∉p.rWrites ∧ 33∉p.rWrites ∧ 34∉p.rWrites

private theorem InTable.frame {m z : Files} {b : Tableau n} (t : InTable m b) {p : Kernel}
    (fr : Frame p m z) (keep : KeepsTable p) : InTable z b :=
  ⟨fun i ↦ (congrFun (fr.rat _ keep.1) _).trans (t.slot i),
    fun i ↦ (congrFun (fr.rat _ keep.2.1) _).trans (t.weight i),
    fun i j ↦ (congrFun (fr.rat _ keep.2.2) _).trans (t.inv i j)⟩

private theorem identity_row (f : ValueFunction n) (m : Files) (i : Slots n)
    (nd : m.index 0=n) (ix' : m.index 1=i.val) (ri : m.rat 121 0=i.val)
    (x y : Slots n) :
    ((each 2 .augmented identityCell).eval f m).rat 34 (x.val*(n+1)+y.val)=
       if x=i then (1 : Matrix (Slots n) (Slots n) ℚ) i y else m.rat 34 (x.val*(n+1)+y.val) := by
  let V (u : Slots n) := (1 : Matrix (Slots n) (Slots n) ℚ) i u
  have h := write_row f m 2 .augmented identityCell 34 i.val (by decide) V (fun u fresh ↦ by
    let z := scan f 2 .augmented identityCell m u.val
    have fr := scan_frame f 2 .augmented identityCell m u.val
    have ii : z.index 1=i.val := (fr.idx _ (by decide)).trans ix'
    have iv : z.rat 121 0=i.val := (congrFun (fr.rat _ (by decide)) 0).trans ri
    have dn : z.index 0=n := (fr.idx _ (by decide)).trans nd
    have ct := scan_control f 2 .augmented identityCell m u.val
    have cu : z.index 2=u.val := ct.1
    have ur : z.rat 122 0=u.val := ct.2
    change (identityCell.eval f z).rat 34=Function.update (z.rat 34) (i.val*(n+1)+u.val) (V u)
    by_cases e : i=u <;> simp [identityCell,iteK,put,Kernel.eval,reg,idx,zero,one,augAt,grid_val,
      augDim,Expr.value,ix_val,nr,Address.val,packFlag,Files.put,RationalTape.Test.value,RationalTape.Literal.value,
      ct,cu,ii,iv,ur,dn,Fin.val_inj,e,V,Matrix.one_apply]) (n+1) le_rfl x.val y
  exact h.trans (by by_cases hx : x=i <;> simp [V,y.isLt,Fin.val_inj,hx,Extent.val])

private theorem empty_row (f : ValueFunction n) (m : Files) (i x y : Slots n)
    (nd : m.index 0=n) (ix' : m.index 1=i.val) (ri : m.rat 121 0=i.val) :
    let z := emptyRow.eval f m
    (z.rat 32=Function.update (m.rat 32) i.val (-1)) ∧
    (z.rat 33=Function.update (m.rat 33) i.val 0) ∧
    z.rat 34 (x.val*(n+1)+y.val) =
       if x=i then (1 : Matrix (Slots n) (Slots n) ℚ) i y else m.rat 34 (x.val*(n+1)+y.val) := by
  let pre := cmds [put 32 (ix 1) negOne,put 33 (ix 1) zero]
  let a := pre.eval f m
  have fr : Frame pre m a := pre.frame f m
  change _ ∧ _ ∧ ((each 2 .augmented identityCell).eval f a).rat 34 _ = _
  refine ⟨?_,?_,?_⟩
  · change ((each 2 .augmented identityCell).eval f a).rat 32=_
    rw [keepR f _ a 32 (by decide)]
    simp [a,pre,cmds,put,Kernel.eval,negOne,zero,Expr.value,ix_val,ix',packFlag,Files.put,RationalTape.Literal.value]
  · change ((each 2 .augmented identityCell).eval f a).rat 33=_
    rw [keepR f _ a 33 (by decide)]
    simp [a,pre,cmds,put,Kernel.eval,negOne,zero,Expr.value,ix_val,ix',packFlag,Files.put,RationalTape.Literal.value]
  · rw [identity_row f a i ((fr.idx _ (by decide)).trans nd) ((fr.idx _ (by decide)).trans ix')
      ((congrFun (fr.rat _ (by decide)) 0).trans ri),fr.rat _ (by decide)]

private theorem empty_table (f : ValueFunction n) (m : Files) (nd : m.index 0=n) :
    InTable ((each 1 .augmented emptyRow).eval f m) (Reduction.emptyBasis (I:=Slots n) (J:=Labels n)) := by
  have cell (i x y : Slots n) := empty_row f (scan f 1 .augmented emptyRow m i.val) i x y
    ((scanI f 1 .augmented emptyRow m i.val 0 (by decide)).trans nd) (scan_control ..).1 (scan_control ..).2
  constructor
  · intro i
    have h := sweep (f:=f) 1 .augmented emptyRow m 32 (by decide) (fun _ ↦ -1)
      (fun k hk ↦ (cell ⟨k,hk⟩ 0 0).1) i.val
    exact h.trans (if_pos i.isLt)
  · intro i
    have h := sweep (f:=f) 1 .augmented emptyRow m 33 (by decide) (fun _ ↦ 0)
      (fun k hk ↦ (cell ⟨k,hk⟩ 0 0).2.1) i.val
    exact h.trans (if_pos i.isLt)
  · intro x y
    have h := write_rows f m 1 .augmented emptyRow 34 (by decide) (fun i j ↦ (1 : Matrix (Slots n) (Slots n) ℚ) i j)
      (fun i _ x y ↦ by
        have r := (cell i x y).2.2
        by_cases e : x=i
        · subst x; simpa using r
        · simpa only [if_neg e] using r) (n+1) le_rfl x y
    exact h.trans (if_pos x.isLt)

private structure ColFile (A : Labels n→Slots n→ℚ) (h : Labels n) (m : Files) : Prop where
  dim : m.index 0=n
  outer : m.index 5=h.val
  num : m.rat 125 0=h.val
  cols : ∀ u : Slots n,m.rat 21 (h.val*(n+1)+u.val)=A h u

private def KeepsCol (p : Kernel) := 0∉p.iWrites ∧ 5∉p.iWrites ∧ 125∉p.rWrites ∧ 21∉p.rWrites

private theorem ColFile.frame {A : Labels n→Slots n→ℚ} {h : Labels n} {m z : Files}
    (a : ColFile A h m) {p : Kernel} (fr : Frame p m z) (keep : KeepsCol p) : ColFile A h z :=
  ⟨(fr.idx _ keep.1).trans a.dim,(fr.idx _ keep.2.1).trans a.outer,
    (congrFun (fr.rat _ keep.2.2.1) 0).trans a.num,fun u ↦ (congrFun (fr.rat _ keep.2.2.2) _).trans (a.cols u)⟩

private theorem dot_prefix {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n}
    (f : ValueFunction n) (m : Files) (i : Slots n) (mat : InTable m b) (col : ColFile A h m)
    (ix' : m.index 1=i.val) (k : ℕ) (hk : k≤n+1) :
    (scan f 2 .augmented dotTerm m k).rat 35 i.val =
      m.rat 35 i.val+prefixSum (fun u : Slots n ↦ b.inv i u * A h u) k := by
  apply accum_indexed f m 2 35 i.val .augmented dotTerm (by decide) _ _ k hk
  intro u
  let z := scan f 2 .augmented dotTerm m u.val
  have fr := scan_frame f 2 .augmented dotTerm m u.val
  have cz : ColFile A h z := col.frame fr (by unfold KeepsCol; decide)
  have tab : InTable z b := mat.frame fr (by unfold KeepsTable; decide)
  have ii : z.index 1=i.val := (fr.idx _ (by decide)).trans ix'
  have j : z.index 2=u.val := (scan_control ..).1
  change (dotTerm.eval f z).rat 35 i.val = z.rat 35 i.val+_
  simp [dotTerm,put,cEntry,invEntry,column,augAt,grid_val,augDim,reg,data,Kernel.eval,
    Expr.value,Address.val,ix_val,nr,packFlag,Files.put,RationalTape.FieldOp.value,ii,j,cz.dim,cz.outer,
    tab.inv i u,cz.cols u]

private theorem stable_cell (f : ValueFunction n) (m : Files) (j : ℕ) (b : Extent) (p : Kernel)
    (file pos : ℕ) (hf : file≠120+j)
    (body : ∀ i < b.val n,let z := scan f j b p m i
      ; (p.eval f z).rat file pos=z.rat file pos) :
    ((each j b p).eval f m).rat file pos=m.rat file pos := by
  have h := file_scan (f:=f) j b p m file pos hf (fun _ ↦ False) 0
    (fun i hi ↦ (body i hi).trans (if_false ..).symm)
  exact h.trans (if_neg (fun ⟨_,_,hf⟩ ↦ hf))

private def DummyOK (b : Tableau n) (c : Slots n→ℚ) (k : ℕ) :=
  ∃ i : Slots n,i.val=k ∧ b.slot i=none ∧ c i≠0

private theorem slot_neg (opt : Option (Labels n)) : slotCode opt < 0 ↔ opt=none := by
  cases opt <;> simp [slotCode]

private theorem dot_row {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n}
    (f : ValueFunction n) (m : Files) (i : Slots n) (mat : InTable m b) (col : ColFile A h m)
    (ix' : m.index 1=i.val) (ri : m.rat 121 0=i.val) :
    let z := dotRow.eval f m
    let c := b.inv *ᵥ A h
    z.rat 35=Function.update (m.rat 35) i.val (c i) ∧
    z.rat 36 0=if DummyOK b c i.val then (i.val:ℚ) else m.rat 36 0 := by
  classical
  let init := put 35 (ix 1) zero
  let a := init.eval f m
  let loop := each 2 .augmented dotTerm
  let z := loop.eval f a
  let c := b.inv *ᵥ A h
  have fa : Frame init m a := init.frame f m
  have fz : Frame loop a z := loop.frame f a
  have ma : InTable a b := mat.frame fa (by unfold KeepsTable; decide)
  have ca := col.frame fa (by unfold KeepsCol; decide)
  have ct : a.index 1=i.val := (fa.idx _ (by decide)).trans ix'
  have initEq : a.rat 35=Function.update (m.rat 35) i.val 0 := by
    simp [a,init,put,Kernel.eval,zero,RationalTape.Literal.value,Expr.value,ix_val,ix',packFlag,Files.put]
  have dot : z.rat 35 i.val=c i := by
    refine (dot_prefix f a i ma ca ct (n+1) le_rfl).trans ?_
    rw [initEq,Function.update_self,zero_add,prefix_full]; rfl
  have whole : z.rat 35=Function.update (m.rat 35) i.val (c i) := by
    funext x
    by_cases he : x=i.val
    · simpa only [he,Function.update_self] using dot
    · rw [Function.update_of_ne he]
      have res := stable_cell f a 2 .augmented dotTerm 35 x (by decide) (fun j hj ↦ by
        let y := scan f 2 .augmented dotTerm a j
        have iv : y.index 1=i.val := (scanI f 2 .augmented dotTerm a j 1 (by decide)).trans ct
        change (dotTerm.eval f y).rat 35 x=y.rat 35 x
        simp only [dotTerm,put,Kernel.eval,packFlag,put_at,ix_val,iv,if_neg he])
      exact res.trans (by rw [initEq,Function.update_of_ne he])
  have zi : z.index 1=i.val := (fz.idx _ (by decide)).trans ct
  have zr : z.rat 121 0=i.val := (congrFun (fz.rat _ (by decide)) _).trans ((congrFun (fa.rat _ (by decide)) _).trans ri)
  have mz := ma.frame fz (by unfold KeepsTable; decide)
  have orig : z.rat 36 0=m.rat 36 0 := (congrFun (fz.rat _ (by decide)) _).trans (congrFun (fa.rat _ (by decide)) _)
  have iff : DummyOK b c i.val ↔ b.slot i=none ∧ c i≠0 := by
    constructor
    · rintro ⟨u,hu,d,v⟩; obtain rfl := Fin.ext hu; exact ⟨d,v⟩
    · exact fun ⟨d,v⟩ ↦ ⟨i,rfl,d,v⟩
  change (testDummy.eval f z).rat 35=Function.update _ i.val (c i) ∧ (testDummy.eval f z).rat 36 0=_
  refine ⟨(keepR f testDummy z 35 (by decide)).trans whole,?_⟩
  change _ = if DummyOK b c i.val then _ else _
  by_cases d : b.slot i=none <;> by_cases e : c i=0 <;>
    simp [testDummy,whenK,unlessEq,iteK,Kernel.eval,slot,cEntry,reg,data,set,idx,zero,Expr.value,
      ix_val,Address.val,packFlag,Files.put,RationalTape.Literal.value,RationalTape.Test.value,zi,zr,mz.slot i,
      slot_neg,dot,iff,d,e,orig] <;> norm_num [slotCode]

private theorem last_scan (f : ValueFunction n) (m : Files) (j : ℕ) (b : Extent) (p : Kernel)
    (file : ℕ) (hf : file≠120+j) (ok : ℕ→Prop) [DecidablePred ok] (start : m.rat file 0 = -1)
    (step : ∀ i < b.val n,let z := scan f j b p m i
      ; (p.eval f z).rat file 0=if ok i then (i:ℚ) else z.rat file 0)
    (k : ℕ) (hk : k≤b.val n) :
    (scan f j b p m k).rat file 0=optId (latest ok k) := by
  classical
  let P (i : ℕ) (z : Files) := z.rat file 0=optId (latest ok i)
  apply scan_ind (f:=f) (j:=j) (b:=b) (p:=p) (m:=m) P _ _ hk
  · simpa only [P,loop_r hf,latest,optId] using start
  · intro i hi; dsimp only [P]; intro ih
    rw [loop_r hf,step i hi,ih]
    by_cases e : ok i <;> simp only [latest,e,ite_true,ite_false,optId]

private inductive DummyChoice (b : Tableau n) (c : Slots n→ℚ) : ℚ → Prop
  | found (p : Slots n) (hd : b.slot p=none) (nz : c p≠0) : DummyChoice b c (p.val:ℚ)
  | absent (h : ∀ p,b.slot p=none → c p=0) : DummyChoice b c (-1)

private def Coeffs (c : Slots n→ℚ) (m : Files) := ∀ i : Slots n,m.rat 35 i.val=c i

private theorem coords_result {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n} (f : ValueFunction n)
    (m : Files) (mat : InTable m b) (col : ColFile A h m) :
    let c := b.inv *ᵥ A h
    let z := coordinates.eval f m
    Coeffs c z ∧ DummyChoice b c (z.rat 36 0) := by
  classical
  let c := b.inv *ᵥ A h
  let a := (set 36 negOne).eval f m
  let out := (each 1 .augmented dotRow).eval f a
  have init : a.rat 36 0 = -1 := by simp [a,set,negOne,Kernel.eval,packFlag,Files.put,Address.val,Expr.value,RationalTape.Literal.value]
  have fr := (set 36 negOne).frame f m
  have ma : InTable a b := mat.frame fr (by unfold KeepsTable; decide)
  have ca : ColFile A h a := col.frame fr (by unfold KeepsCol; decide)
  have row (i : Slots n) := dot_row f (scan f 1 .augmented dotRow a i.val) i
    (ma.frame (scan_frame ..) (by unfold KeepsTable; decide))
    (ca.frame (scan_frame ..) (by unfold KeepsCol; decide)) (scan_control ..).1 (scan_control ..).2
  change Coeffs c out ∧ DummyChoice b c (out.rat 36 0)
  constructor
  · intro i
    let vals (k : ℕ) := if h : k<n+1 then c ⟨k,h⟩ else 0
    have res := sweep (f:=f) 1 .augmented dotRow a 35 (by decide) vals (fun k hk ↦ by
      simpa only [vals,dif_pos hk] using (row ⟨k,hk⟩).1) i.val
    exact res.trans ((if_pos i.isLt).trans (dif_pos i.isLt))
  · have r : out.rat 36 0=optId (latest (DummyOK b c) (n+1)) := last_scan f a 1 .augmented dotRow 36
      (by decide) (DummyOK b c) init (fun i hi ↦ (row ⟨i,hi⟩).2) (n+1) le_rfl
    have spec := latest_spec (DummyOK b c) (n+1)
    cases eq : latest (DummyOK b c) (n+1) with
    | none =>
      rw [eq] at spec r; rw [r]
      apply DummyChoice.absent
      exact fun i di ↦ by_contra fun nz ↦ spec i.val i.isLt ⟨i,rfl,di,nz⟩
    | some j =>
      rw [eq] at spec r
      obtain ⟨i,ij,hd,hc⟩ := spec.2.1
      rw [r]; simpa [optId,← ij] using (DummyChoice.found i hd hc : DummyChoice b c i.val)

private def ratioChoice (γ : ℚ) (cap : ℕ→ℚ) : ℕ → ℚ × Option ℕ
  | 0 => (γ,none)
  | i+1 => let old := ratioChoice γ cap i
           if cap i<old.1 then (cap i,some i) else old

private theorem ratio_spec (γ : ℚ) (cap : ℕ→ℚ) (k : ℕ) :
    let r := ratioChoice γ cap k
    r.1≤γ ∧ (∀ i < k,r.1≤cap i) ∧
    match r.2 with
    | none => r.1=γ
    | some i => i<k ∧ r.1=cap i ∧ r.1<γ := by
  induction k with
  | zero => simp [ratioChoice]
  | succ k ih =>
    rcases ih with ⟨bound,low,code⟩
    simp only [ratioChoice]
    split_ifs with e
    · exact ⟨e.le.trans bound,fun j hj ↦ (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj)).elim
        (fun lt ↦ e.le.trans (low j lt)) (fun eq ↦ eq ▸ le_rfl),Nat.lt_succ_self _,rfl,e.trans_le bound⟩
    · refine ⟨bound,fun j hj ↦ (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj)).elim
        (fun lt ↦ low j lt) (fun eq ↦ by subst j; exact le_of_not_gt e),?_⟩
      cases eq : (ratioChoice γ cap k).2 with
      | none => rw [eq] at code; exact code
      | some j => rw [eq] at code; exact ⟨Nat.lt_succ_of_lt code.1,code.2⟩

private def caps (b : Tableau n) (c : Slots n→ℚ) (γ : ℚ) (i : ℕ) :=
  if h : i<n+1 then Reduction.stepCap b.weight c γ ⟨i,h⟩ else γ

private theorem ratio_row {b : Tableau n} {c : Slots n→ℚ} (f : ValueFunction n) (m : Files)
    (i : Slots n) (γ : ℚ) (mat : InTable m b) (coeff : Coeffs c m) (ix' : m.index 1=i.val)
    (ri : m.rat 121 0=i.val) (lower : m.rat 37 0≤γ) :
    let z := ratioRow.eval f m
    let cap := Reduction.stepCap b.weight c γ i
    (z.rat 37 0,z.rat 36 0) =
      if cap<m.rat 37 0 then (cap,(i.val:ℚ)) else (m.rat 37 0,m.rat 36 0) := by
  classical
  by_cases neg : c i<0 <;> by_cases better : b.weight i / -c i<m.rat 37 0
  all_goals simp [ratioRow,whenK,iteK,cmds,cEntry,weight,reg,data,set,idx,zero,Expr.value,
    Kernel.eval,ix_val,Address.val,packFlag,Files.put,RationalTape.Literal.value,RationalTape.Test.value,RationalTape.FieldOp.value,
    ix',ri,coeff i,mat.weight i,neg,better,Reduction.stepCap]
  all_goals first | exact better.le.trans lower | exact fun h ↦ False.elim (lower.not_gt h)

private theorem ratio_prefix {b : Tableau n} {c : Slots n→ℚ} (f : ValueFunction n) (m : Files)
    (mat : InTable m b) (coeff : Coeffs c m) (γ : ℚ) (start : m.rat 37 0=γ) (none : m.rat 36 0= -1)
    (k : ℕ) (hk : k≤n+1) :
    let r := ratioChoice γ (caps b c γ) k
    let z := scan f 1 .augmented ratioRow m k
    (z.rat 37 0,z.rat 36 0)=(r.1,optId r.2) := by
  let R := ratioChoice γ (caps b c γ)
  let P (k : ℕ) (z : Files) := (z.rat 37 0,z.rat 36 0)=((R k).1,optId (R k).2)
  apply scan_ind (f:=f) (j:=1) (b:=.augmented) (p:=ratioRow) (m:=m) P _ _ hk
  · simp only [P,R,ratioChoice,optId,loop_r (by decide : 37≠121),loop_r (by decide : 36≠121),start,none]
  · intro i hi; dsimp only [P]; intro ih
    let v : Slots n := ⟨i,hi⟩
    let z := scan f 1 .augmented ratioRow m i
    have fr := scan_frame f 1 .augmented ratioRow m i
    have ctl := scan_control f 1 .augmented ratioRow m i
    have prev : z.rat 37 0=(R i).1 := congrArg Prod.fst ih
    have id : z.rat 36 0=optId (R i).2 := congrArg Prod.snd ih
    have rz := ratio_row f z v γ (mat.frame fr (by unfold KeepsTable; decide))
      (fun u ↦ (congrFun (fr.rat 35 (by decide)) _).trans (coeff u)) ctl.1 ctl.2
      (prev.trans_le (ratio_spec γ (caps b c γ) i).1)
    rw [loop_r (by decide : 37≠121),loop_r (by decide : 36≠121)]
    change ((ratioRow.eval f z).rat 37 0,(ratioRow.eval f z).rat 36 0)=_
    rw [rz,prev,id]
    change _=(((if caps b c γ i < (R i).1 then (caps b c γ i,some i) else R i)).1,
      optId ((if caps b c γ i < (R i).1 then (caps b c γ i,some i) else R i)).2)
    have cap : caps b c γ i=Reduction.stepCap b.weight c γ v := dif_pos hi
    rw [cap]
    by_cases e : Reduction.stepCap b.weight c γ v < (R i).1 <;> simp [e,optId,v]

private def optFin {k : ℕ} (v : Option (Fin k)) : ℚ := v.elim (-1) (fun i ↦ (i.val:ℚ))

private inductive Method (b : Tableau n) (c : Slots n→ℚ) (γ : ℚ) : Option (Slots n) → ℚ → Prop
  | dummy (p : Slots n) (hd : b.slot p=none) (nz : c p≠0) : Method b c γ (some p) 0
  | full (no : ∀ i,b.slot i=none → c i=0) (cap : ∀ i,γ≤Reduction.stepCap b.weight c γ i) :
      Method b c γ none γ
  | blocked (p : Slots n) (τ : ℚ) (no : ∀ i,b.slot i=none → c i=0)
      (hit : τ=Reduction.stepCap b.weight c γ p) (lt : τ<γ) (low : ∀ i,τ≤Reduction.stepCap b.weight c γ i) :
      Method b c γ (some p) τ

private def changed (b : Tableau n) (h : Labels n) (c : Slots n→ℚ) (γ τ : ℚ) (p : Option (Slots n)) :=
  p.elim (Reduction.absorb b c τ) (fun i ↦ Reduction.insertCol b h c i τ γ)

private theorem Method.update {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n} {γ τ : ℚ}
    {p : Option (Slots n)} (m : Method b (b.inv *ᵥ A h) γ p τ) :
    Reduction.Update A b h γ (changed b h (b.inv *ᵥ A h) γ τ p) := by
  cases m with
  | dummy p hd nz => exact .dummy p hd nz
  | full no cap => exact .full no cap
  | blocked p τ no hit lt low => exact .blocked p τ no hit lt low

private theorem Method.pivot_ne {b : Tableau n} {c : Slots n→ℚ} {p : Slots n} {τ γ : ℚ}
    (z : Method b c γ (some p) τ) : c p≠0 := by
  cases z with
  | dummy p hd nz => exact nz
  | blocked p τ no hit lt low => exact (Reduction.cap_hits hit lt).1.ne

private theorem ratio_absent {b : Tableau n} {c : Slots n→ℚ} (f : ValueFunction n) (m : Files)
    (h : Labels n) (γ : ℚ) (id : m.index 5=h.val) (wt : m.rat 23 h.val=γ)
    (none : m.rat 36 0= -1) (no : ∀ i,b.slot i=Option.none → c i=0) (mat : InTable m b)
    (coeff : Coeffs c m) :
    let z := ratioScan.eval f m
    ∃ p τ, Method b c γ p τ ∧ z.rat 36 0=optFin p ∧ z.rat 37 0=τ := by
  let pre := set 37 (rawWeight (ix 5))
  let a := pre.eval f m
  have fa : Frame pre m a := pre.frame f m
  have w : a.rat 37 0=γ := by simp [a,pre,set,reg,rawWeight,data,Kernel.eval,Expr.value,Address.val,
                                    ix_val,packFlag,Files.put,id,wt]
  let R := ratioChoice γ (caps b c γ) (n+1)
  let z := ratioScan.eval f m
  have run : (z.rat 37 0,z.rat 36 0)=(R.1,optId R.2) :=
    ratio_prefix f a (mat.frame fa (by unfold KeepsTable; decide))
      (fun i ↦ (congrFun (fa.rat 35 (by decide)) _).trans (coeff i)) γ w none (n+1) le_rfl
  have amount : z.rat 37 0=R.1 := congrArg Prod.fst run
  have idx' : z.rat 36 0=optId R.2 := congrArg Prod.snd run
  have spec := ratio_spec γ (caps b c γ) (n+1)
  obtain ⟨upper,lo,act⟩ := spec
  have low (i : Slots n) : R.1 ≤ Reduction.stepCap b.weight c γ i := (lo i.val i.isLt).trans_eq (dif_pos i.isLt)
  change (match R.2 with | Option.none => _ | some i => _) at act
  cases eq : R.2 with
  | none =>
    rw [eq] at act idx'
    exact ⟨Option.none,γ,.full no (fun i ↦ act ▸ low i),idx',amount.trans act⟩
  | some j =>
    rw [eq] at act idx'
    let p : Slots n := ⟨j,act.1⟩
    exact ⟨some p,R.1,.blocked p _ no (act.2.1.trans (dif_pos act.1)) act.2.2 low,idx',amount⟩

private theorem ratio_decision {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n} (f : ValueFunction n)
    (m : Files) (mat : InTable m b) (col : ColFile A h m) (γ : ℚ) (wt : m.rat 23 h.val=γ)
    (co : Coeffs (b.inv *ᵥ A h) m) (du : DummyChoice b (b.inv *ᵥ A h) (m.rat 36 0)) :
    let z := chooseRatio.eval f m
    ∃ p τ, Method b (b.inv *ᵥ A h) γ p τ ∧ z.rat 36 0=optFin p ∧ z.rat 37 0=τ := by
  generalize hm : m.rat 36 0=id at du
  cases du with
  | found p hd nz =>
    refine ⟨some p,0,.dummy p hd nz,?_⟩
    simp [chooseRatio,iteK,Kernel.eval,reg,zero,set,Expr.value,Address.val,RationalTape.Test.value,RationalTape.Literal.value,
      packFlag,Files.put,hm,optFin]
  | absent no =>
    have eq : chooseRatio.eval f m=ratioScan.eval f (packFlag m false) := by
      norm_num [chooseRatio,iteK,Kernel.eval,reg,zero,Expr.value,Address.val,RationalTape.Test.value,RationalTape.Literal.value,packFlag,hm]
    change ∃ p τ,_ ∧ (chooseRatio.eval f m).rat 36 0=_ ∧ (chooseRatio.eval f m).rat 37 0=_
    rw [eq]
    exact ratio_absent f (packFlag m false) h γ col.outer wt hm no ⟨mat.slot,mat.weight,mat.inv⟩ co

private theorem write_array (f : ValueFunction n) (m : Files) (j : ℕ) (b : Extent) (p : Kernel)
    (file : ℕ) (hf : file≠120+j) (vals : Fin (b.val n)→ℚ)
    (cell : ∀ i : Fin (b.val n),let z := scan f j b p m i.val
      ; z.rat file i.val=m.rat file i.val →
        (p.eval f z).rat file=Function.update (z.rat file) i.val (vals i)) (i : Fin (b.val n)) :
    ((each j b p).eval f m).rat file i.val=vals i := by
  have w := write_row f m j b p file 0 hf vals (fun v fresh ↦ by
    simpa only [Nat.zero_mul,Nat.zero_add] using cell v (by simpa using fresh 0)) (b.val n) le_rfl 0 i
  change (scan f j b p m (b.val n)).rat file i.val=_
  simpa only [Nat.zero_mul,Nat.zero_add,eq_self,i.isLt,and_self,ite_true] using w

private theorem raised {b : Tableau n} {c : Slots n→ℚ} (f : ValueFunction n) (m : Files)
    (mat : InTable m b) (co : Coeffs c m) (τ : ℚ) (ht : m.rat 37 0=τ) (i : Slots n) :
    ((each 1 .augmented raiseWeight).eval f m).rat 33 i.val=Reduction.adjusted b.weight c τ i := by
  apply write_array f m 1 .augmented raiseWeight 33 (by decide) (Reduction.adjusted b.weight c τ) _ i
  intro j; dsimp only; intro fresh
  let z := scan f 1 .augmented raiseWeight m j.val
  have fr := scan_frame f 1 .augmented raiseWeight m j.val
  have id : z.index 1=j.val := (scan_control ..).1
  have wt : z.rat 33 j.val=b.weight j := fresh.trans (mat.weight j)
  have cf : z.rat 35 j.val=c j := (congrFun (fr.rat _ (by decide)) _).trans (co j)
  have step : z.rat 37 0=τ := (congrFun (fr.rat _ (by decide)) _).trans ht
  change (raiseWeight.eval f z).rat 33=Function.update (z.rat 33) j.val _
  simp [raiseWeight,put,weight,cEntry,reg,data,Expr.value,Kernel.eval,Address.val,ix_val,id,
    packFlag,Files.put,RationalTape.FieldOp.value,wt,cf,step,Reduction.adjusted]

private def MatFile (m : Files) (T : Matrix (Slots n) (Slots n) ℚ) :=
  ∀ i j,m.rat 34 (i.val*(n+1)+j.val)=T i j

private def normalizedRow (T : Matrix (Slots n) (Slots n) ℚ) (c : Slots n→ℚ) (p : Slots n) :
    Matrix (Slots n) (Slots n) ℚ := fun i j ↦ if i=p then T i j / c p else T i j

private theorem normalized_matrix (f : ValueFunction n) (m : Files) (T : Matrix (Slots n) (Slots n) ℚ)
    (c : Slots n→ℚ) (p : Slots n) (mat : MatFile m T) (co : Coeffs c m)
    (nd : m.index 0=n) (id : m.index 6=p.val) :
    MatFile ((each 2 .augmented normEntry).eval f m) (normalizedRow T c p) := by
  intro x y
  have res := write_row f m 2 .augmented normEntry 34 p.val (by decide) (fun j ↦ T p j/c p)
    (fun j fresh ↦ by
      let z := scan f 2 .augmented normEntry m j.val
      have fr := scan_frame f 2 .augmented normEntry m j.val
      have a : z.index 0=n := (fr.idx _ (by decide)).trans nd
      have pi : z.index 6=p.val := (fr.idx _ (by decide)).trans id
      have jj : z.index 2=j.val := (scan_control ..).1
      have v : z.rat 34 (p.val*(n+1)+j.val)=T p j := (fresh p.val).trans (mat p j)
      have cf : z.rat 35 p.val=c p := (congrFun (fr.rat 35 (by decide)) _).trans (co p)
      change (normEntry.eval f z).rat 34=Function.update (z.rat 34) _ _
      simp [normEntry,put,invEntry,cEntry,augAt,grid_val,data,augDim,ix_val,nr,Expr.value,Address.val,
        Kernel.eval,packFlag,Files.put,RationalTape.FieldOp.value,a,pi,jj,v,cf]) (n+1) le_rfl x.val y
  exact res.trans (by by_cases eq : x=p <;> simp [normalizedRow,Extent.val,Fin.val_inj,eq,y.isLt,mat x y])

private def eliminatedRow (Q : Matrix (Slots n) (Slots n) ℚ) (c : Slots n→ℚ) (p : Slots n) :
    Matrix (Slots n) (Slots n) ℚ := fun i j ↦ if i=p then Q i j else Q i j-c i*Q p j

private theorem elim_one (f : ValueFunction n) (m : Files) (i p : Slots n) (c : Slots n→ℚ)
    (nd : m.index 0=n) (id : m.index 1=i.val) (ip : m.index 6=p.val) (ci : m.rat 35 i.val=c i)
    (ri : m.rat 121 0=i.val) (rp : m.rat 36 0=p.val) (x y : Slots n) :
    (elimRow.eval f m).rat 34 (x.val*(n+1)+y.val) =
      if x=i ∧ i≠p then m.rat 34 (i.val*(n+1)+y.val)-c i*m.rat 34 (p.val*(n+1)+y.val)
      else m.rat 34 (x.val*(n+1)+y.val) := by
  by_cases pi : i=p
  · simp [elimRow,unlessEq,iteK,Kernel.eval,idx,reg,Expr.value,Address.val,ri,rp,pi,RationalTape.Test.value,packFlag]
  let a := packFlag m false
  have run : elimRow.eval f m=(each 2 .augmented elimEntry).eval f a := by
    simp [elimRow,unlessEq,iteK,Kernel.eval,idx,reg,Expr.value,Address.val,ri,rp,Fin.val_inj,pi,RationalTape.Test.value,a,packFlag]
  rw [run]
  let value (j : Slots n) := m.rat 34 (i.val*(n+1)+j.val)-c i*m.rat 34 (p.val*(n+1)+j.val)
  have res := write_row f a 2 .augmented elimEntry 34 i.val (by decide) value (fun j fresh ↦ by
    let z := scan f 2 .augmented elimEntry a j.val
    have fr := scan_frame f 2 .augmented elimEntry a j.val
    have dn : z.index 0=n := (fr.idx _ (by decide)).trans nd
    have ii : z.index 1=i.val := (fr.idx _ (by decide)).trans id
    have pp : z.index 6=p.val := (fr.idx _ (by decide)).trans ip
    have jj : z.index 2=j.val := (scan_control ..).1
    have cc : z.rat 35 i.val=c i := (congrFun (fr.rat _ (by decide)) _).trans ci
    have vI : z.rat 34 (i.val*(n+1)+j.val)=m.rat 34 (i.val*(n+1)+j.val) := fresh i.val
    have vP : z.rat 34 (p.val*(n+1)+j.val)=m.rat 34 (p.val*(n+1)+j.val) := fresh p.val
    change (elimEntry.eval f z).rat 34=Function.update (z.rat 34) _ _
    simp [elimEntry,put,invEntry,cEntry,augAt,grid_val,data,augDim,ix_val,nr,Expr.value,Address.val,
      Kernel.eval,packFlag,Files.put,RationalTape.FieldOp.value,dn,ii,pp,jj,cc,vI,vP,value])
    (n+1) le_rfl x.val y
  exact res.trans (by by_cases e : x=i <;> simp [pi,e,Fin.val_inj,Extent.val,y.isLt,a,value,packFlag])

private theorem eliminated_matrix (f : ValueFunction n) (m : Files) (Q : Matrix (Slots n) (Slots n) ℚ)
    (c : Slots n→ℚ) (p : Slots n) (mat : MatFile m Q) (co : Coeffs c m)
    (nd : m.index 0=n) (id : m.index 6=p.val) (rp : m.rat 36 0=p.val) :
    MatFile ((each 1 .augmented elimRow).eval f m) (eliminatedRow Q c p) := by
  intro x y
  have res := write_rows f m 1 .augmented elimRow 34 (by decide) (eliminatedRow Q c p) (fun i old r u ↦ by
    let z := scan f 1 .augmented elimRow m i.val
    have fr := scan_frame f 1 .augmented elimRow m i.val
    have ctl := scan_control f 1 .augmented elimRow m i.val
    have cur : z.rat 34 (i.val*(n+1)+u.val)=Q i u := (old i u).trans (by simp [mat i u,Extent.val])
    have piv : z.rat 34 (p.val*(n+1)+u.val)=Q p u :=
      (old p u).trans (by simp [mat p u,eliminatedRow,Extent.val])
    have run := elim_one f z i p c ((fr.idx _ (by decide)).trans nd) ctl.1 ((fr.idx _ (by decide)).trans id)
      ((congrFun (fr.rat _ (by decide)) _).trans (co i)) ctl.2 ((congrFun (fr.rat _ (by decide)) _).trans rp) r u
    exact run.trans (by by_cases e : r=i <;> by_cases pi : i=p <;>
      simp [eliminatedRow,e,pi,cur,piv,Extent.val] <;> first | rfl | grind))
    (n+1) le_rfl x y
  exact res.trans (if_pos x.isLt)

private theorem set_incoming {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n}
    (f : ValueFunction n) (m : Files) (c : Slots n→ℚ) (p : Slots n) (τ γ : ℚ)
    (tab : InTable m (Reduction.absorb b c τ)) (col : ColFile A h m)
    (wt : m.rat 23 h.val=γ) (rp : m.rat 36 0=p.val) (step : m.rat 37 0=τ) :
    let z := setIncoming.eval f m
    z.index 6=p.val ∧ (∀ i : Slots n,z.rat 32 i.val=slotCode ((Reduction.insertCol b h c p τ γ).slot i)) ∧
      ∀ i : Slots n,z.rat 33 i.val=(Reduction.insertCol b h c p τ γ).weight i := by
  let a := (Kernel.fromReg 6 36).eval f m
  have pB : p.val≤2*(n+1) := by have := p.isLt; omega
  have pin : a.index 6=p.val := by simp [a,Kernel.eval,Files.setIdx,rp,min_eq_right pB]
  let q := put 33 (ix 6) (rawWeight (ix 5)-reg 37)
  let d := q.eval f a
  let v := put 32 (ix 6) (idx 5)
  have dr : d.rat 33=Function.update (m.rat 33) p.val (γ-τ) := by
    have at5 : a.index 5=h.val := (keepI f (.fromReg 6 36) m 5 (by decide)).trans col.outer
    simp [d,q,put,Kernel.eval,Expr.value,ix_val,reg,data,rawWeight,Address.val,packFlag,Files.put,
      pin,at5,show a.rat 23 h.val=γ from wt,show a.rat 37 0=τ from step,RationalTape.FieldOp.value,
      show a.rat 33=m.rat 33 from rfl]
  have pi := (keepI f q a 6 (by decide)).trans pin
  have di : d.index 6=p.val := pi
  have num : d.rat 125 0=h.val := (congrFun (keepR f q a 125 (by decide)) _).trans col.num
  have ds : d.rat 32=m.rat 32 := keepR f q a 32 (by decide)
  have slots : (v.eval f d).rat 32=Function.update (m.rat 32) p.val (h.val:ℚ) := by
    simp [v,put,idx,reg,Kernel.eval,Expr.value,Address.val,packFlag,Files.put,ix_val,di,ds,num]
  change (v.eval f d).index 6=_ ∧ _ ∧ _
  refine ⟨(keepI f v d 6 (by decide)).trans di,?_,?_⟩
  · intro i
    change (v.eval f d).rat 32 i.val=_
    by_cases eq : i=p <;> simp [slots,Reduction.insertCol,Fin.val_inj,eq,Function.update_apply,slotCode,
      show m.rat 32 i.val=slotCode (b.slot i) from tab.slot i]
  · intro i
    change (v.eval f d).rat 33 i.val=_
    rw [keepR f v d 33 (by decide),dr]
    by_cases eq : i=p <;> simp [Reduction.insertCol,Fin.val_inj,eq,Function.update_apply,
      show m.rat 33 i.val=Reduction.adjusted b.weight c τ i from tab.weight i]

private theorem update_inverse {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n}
    (f : ValueFunction n) (m : Files) (c : Slots n→ℚ) (p : Slots n) (τ γ : ℚ)
    (tab : InTable m (Reduction.absorb b c τ)) (col : ColFile A h m) (co : Coeffs c m)
    (wt : m.rat 23 h.val=γ) (rp : m.rat 36 0=p.val) (step : m.rat 37 0=τ) :
    InTable (updateInverse.eval f m) (Reduction.insertCol b h c p τ γ) := by
  let a := setIncoming.eval f m
  let norm := each 2 .augmented normEntry
  let z := norm.eval f a
  let elim := each 1 .augmented elimRow
  have fa : Frame setIncoming m a := setIncoming.frame f m
  have fz : Frame norm a z := norm.frame f a
  have fe := elim.frame f z
  obtain ⟨id,slots,wts⟩ := set_incoming f m c p τ γ tab col wt rp step
  have ma : MatFile a b.inv := fun i j ↦ (congrFun (fa.rat 34 (by decide)) _).trans (tab.inv i j)
  have ca : Coeffs c a := fun i ↦ (congrFun (fa.rat 35 (by decide)) _).trans (co i)
  have dn := (fa.idx 0 (by decide)).trans col.dim
  have nz := normalized_matrix f a b.inv c p ma ca dn id
  have em := eliminated_matrix f z _ c p nz (fun i ↦ (congrFun (fz.rat 35 (by decide)) _).trans (ca i))
    ((fz.idx 0 (by decide)).trans dn) ((fz.idx 6 (by decide)).trans id)
    ((congrFun (fz.rat 36 (by decide)) _).trans ((congrFun (fa.rat 36 (by decide)) _).trans rp))
  change InTable (elim.eval f z) _
  refine ⟨fun i ↦ (congrFun (fe.rat 32 (by decide)) _).trans ((congrFun (fz.rat 32 (by decide)) _).trans (slots i)),
    fun i ↦ (congrFun (fe.rat 33 (by decide)) _).trans ((congrFun (fz.rat 33 (by decide)) _).trans (wts i)),?_⟩
  intro i j
  exact (em i j).trans (by by_cases e : i=p <;>
    simp [eliminatedRow,normalizedRow,Reduction.insertCol,Reduction.inversePivot,e])

private theorem assimilated {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n} (f : ValueFunction n)
    (m : Files) (mat : InTable m b) (col : ColFile A h m) (γ : ℚ) (wt : m.rat 23 h.val=γ) :
    ∃ d, Reduction.Update A b h γ d ∧ InTable (assimilate.eval f m) d := by
  let a := coordinates.eval f m
  let z := chooseRatio.eval f a
  let lift := each 1 .augmented raiseWeight
  let v := lift.eval f z
  let c := b.inv *ᵥ A h
  have fa : Frame coordinates m a := coordinates.frame f m
  have fz : Frame chooseRatio a z := chooseRatio.frame f a
  have fv : Frame lift z v := lift.frame f z
  have ta := mat.frame fa (by unfold KeepsTable; decide)
  have tz := ta.frame fz (by unfold KeepsTable; decide)
  have ca := col.frame fa (by unfold KeepsCol; decide)
  have cz := ca.frame fz (by unfold KeepsCol; decide)
  have cv := cz.frame fv (by unfold KeepsCol; decide)
  obtain ⟨co,du⟩ := coords_result f m mat col
  have wta : a.rat 23 h.val=γ := (congrFun (fa.rat _ (by decide)) _).trans wt
  obtain ⟨p,τ,method,pr,tr⟩ := ratio_decision f a ta ca γ wta co du
  have coZ : Coeffs c z := fun i ↦ (congrFun (fz.rat _ (by decide)) _).trans (co i)
  have coV : Coeffs c v := fun i ↦ (congrFun (fv.rat _ (by decide)) _).trans (coZ i)
  have tv : InTable v (Reduction.absorb b c τ) :=
    ⟨fun i ↦ (congrFun (fv.rat _ (by decide)) _).trans (tz.slot i),raised f z tz coZ τ tr,
      fun i j ↦ (congrFun (fv.rat _ (by decide)) _).trans (tz.inv i j)⟩
  have id : v.rat 36 0=optFin p := (congrFun (fv.rat _ (by decide)) _).trans pr
  have tau : v.rat 37 0=τ := (congrFun (fv.rat _ (by decide)) _).trans tr
  have wV : v.rat 23 h.val=γ := (congrFun (fv.rat _ (by decide)) _).trans ((congrFun (fz.rat _ (by decide)) _).trans wta)
  refine ⟨changed b h c γ τ p,method.update,?_⟩
  change InTable ((whenK .le zero (reg 36) updateInverse).eval f v) _
  cases p with
  | none =>
    have eq : (whenK .le zero (reg 36) updateInverse).eval f v=packFlag v false := by
      norm_num [whenK,iteK,Kernel.eval,reg,zero,Expr.value,Address.val,RationalTape.Literal.value,RationalTape.Test.value,id,optFin,packFlag]
    rw [eq]; exact ⟨tv.slot,tv.weight,tv.inv⟩
  | some p =>
    have eq : (whenK .le zero (reg 36) updateInverse).eval f v=updateInverse.eval f (packFlag v true) := by
      simp [whenK,iteK,Kernel.eval,reg,zero,Expr.value,Address.val,RationalTape.Literal.value,RationalTape.Test.value,id,optFin,packFlag]
    rw [eq]
    exact update_inverse f (packFlag v true) c p τ γ ⟨tv.slot,tv.weight,tv.inv⟩
      ⟨cv.dim,cv.outer,cv.num,cv.cols⟩ coV wV id tau

private def partialPoint (A : Labels n→Slots n→ℚ) (γ : Labels n→ℚ) (k : ℕ) (u : Slots n) :=
  prefixSum (fun h ↦ γ h*A h u) k

private theorem partial_zero (A : Labels n→Slots n→ℚ) (γ : Labels n→ℚ) :
    partialPoint A γ 0=0 := by funext u; exact prefix_zero _

private theorem partial_succ (A : Labels n→Slots n→ℚ) (γ : Labels n→ℚ) (h : Labels n) :
    partialPoint A γ (h.val+1)=partialPoint A γ h.val+γ h • A h := by
  funext u; exact prefix_succ _ _ h.isLt

private theorem partial_full (A : Labels n→Slots n→ℚ) (γ : Labels n→ℚ) :
    partialPoint A γ (2*(n+1))=∑ h,γ h • A h := by
  funext u; simp [partialPoint,prefix_full,Finset.sum_apply]

private structure ValidTable (A : Labels n→Slots n→ℚ) (γ : Labels n→ℚ) (k : ℕ) (m : Files) where
  basis : Tableau n
  table : InTable m basis
  rep : Reduction.Represents A (partialPoint A γ k) basis
  pos : ∀ i h,basis.slot i=some h → 0<γ h

private theorem prefix_table {A : Labels n→Slots n→ℚ} {γ : Labels n→ℚ} (f : ValueFunction n)
    (m : Files) (nd : m.index 0=n) (cols : ∀ (h : Labels n) (u : Slots n),m.rat 21 (h.val*(n+1)+u.val)=A h u)
    (wt : ∀ h : Labels n,m.rat 23 h.val=γ h) (pos : ∀ h,0≤γ h) (init : InTable (n:=n) m Reduction.emptyBasis)
    (k : ℕ) (hk : k≤2*(n+1)) :
    Nonempty (ValidTable A γ k (scan f 5 .candidates addCandidate m k)) := by
  let P i z := Nonempty (ValidTable A γ i z)
  apply scan_ind (f:=f) (j:=5) (b:=.candidates) (p:=addCandidate) (m:=m) P _ _ hk
  · let z := loopStore m 5 125 0 (2*(n+1))
    have table : InTable z (Reduction.emptyBasis (I:=Slots n) (J:=Labels n)) :=
      ⟨fun i ↦ (congrFun (loop_r (by decide : 32≠125) ..) _).trans (init.slot i),
        fun i ↦ (congrFun (loop_r (by decide : 33≠125) ..) _).trans (init.weight i),
        fun i j ↦ (congrFun (loop_r (by decide : 34≠125) ..) _).trans (init.inv i j)⟩
    exact ⟨⟨_,table,by rw [partial_zero]; exact Reduction.empty_rep A,fun i h he ↦ by contradiction⟩⟩
  · intro i hi; dsimp only; rintro ⟨prior⟩
    let h : Labels n := ⟨i,hi⟩
    let a := scan f 5 .candidates addCandidate m i
    have fr := scan_frame f 5 .candidates addCandidate m i
    have ctl := scan_control f 5 .candidates addCandidate m i
    have wf : a.rat 23 i=γ h := (congrFun (fr.rat 23 (by decide)) _).trans (wt h)
    have col : ColFile A h a :=
      ⟨(fr.idx 0 (by decide)).trans nd,ctl.1,ctl.2,fun u ↦ (congrFun (fr.rat 21 (by decide)) _).trans (cols h u)⟩
    have finish (b : Tableau n) (tab : InTable (addCandidate.eval f a) b) (rep : Reduction.Represents A (partialPoint A γ (i+1)) b)
        (pos : ∀ r j,b.slot r=some j → 0<γ j) : P (i+1) (loopStore (addCandidate.eval f a) 5 125 (i+1) (2*(n+1))) :=
      ⟨⟨b,⟨fun r ↦ (congrFun (loop_r (by decide : 32≠125) ..) _).trans (tab.slot r),
        fun r ↦ (congrFun (loop_r (by decide : 33≠125) ..) _).trans (tab.weight r),
        fun r u ↦ (congrFun (loop_r (by decide : 34≠125) ..) _).trans (tab.inv r u)⟩,rep,pos⟩⟩
    have id : a.index 5=i := ctl.1
    by_cases yes : 0<γ h
    · have eq : addCandidate.eval f a=assimilate.eval f (packFlag a true) := by
        simp [addCandidate,whenK,iteK,Kernel.eval,zero,rawWeight,data,Expr.value,ix_val,id,wf,yes,
          RationalTape.Test.value,RationalTape.Literal.value,packFlag]
      obtain ⟨b,upd,table⟩ := assimilated f (packFlag a true) ⟨prior.table.slot,prior.table.weight,prior.table.inv⟩
        (b:=prior.basis) (A:=A) (h:=h) ⟨col.dim,col.outer,col.num,col.cols⟩ (γ h) wf
      apply finish b (eq ▸ table)
      · change Reduction.Represents A (partialPoint A γ (h.val+1)) b
        rw [partial_succ]; exact Reduction.update_rep prior.rep yes.le upd
      · intro r j hs
        exact (Reduction.update_old_or_new upd hs).elim (fun e ↦ e ▸ yes) (prior.pos r j)
    · have zero : γ h=0 := le_antisymm (le_of_not_gt yes) (pos h)
      have eq : addCandidate.eval f a=packFlag a false := by
        simp [addCandidate,whenK,iteK,Kernel.eval,rawWeight,data,Expr.value,ix_val,id,wf,yes,
          Caller.zero,RationalTape.Test.value,RationalTape.Literal.value,packFlag]
      apply finish prior.basis (by rw [eq]; exact ⟨prior.table.slot,prior.table.weight,prior.table.inv⟩) _ prior.pos
      change Reduction.Represents A (partialPoint A γ (h.val+1)) _
      simpa only [partial_succ,zero,zero_smul,add_zero] using prior.rep

private theorem reduced_table {F : IntegralOracle n} {raw : Mixture n} (f : ValueFunction n)
    (m : Files) (nd : m.index 0=n) (input : Incoming F raw m) (cw : ConvexWeights raw) :
    let z := reduceBasis.eval f m
    ∃ b : Tableau n, InTable z b ∧
      Reduction.Represents (fun h ↦ augQ F (input.order h)) (Fin.cons 1 (point (values F) raw)) b ∧
      (∀ i j,b.slot i=some j → input.order j∈raw.support) ∧ Reduces (values F) raw (Reduction.sumRows input.order b) := by
  let pre := each 1 .augmented emptyRow
  let a := pre.eval f m
  have fr : Frame pre m a := pre.frame f m
  let A := fun h ↦ augQ F (input.order h)
  obtain ⟨v⟩ := prefix_table (A:=A) (γ:=input.mass) f a ((fr.idx _ (by decide)).trans nd)
    (fun h u ↦ (congrFun (fr.rat _ (by decide)) _).trans (input.columns h u))
    (fun h ↦ (congrFun (fr.rat _ (by decide)) _).trans (input.weights h)) input.nonneg (empty_table f m nd) (2*(n+1)) le_rfl
  have vec : partialPoint A input.mass (2*(n+1))=Fin.cons 1 (point (values F) raw) :=
    (partial_full A input.mass).trans (input.vector cw)
  have rep := vec ▸ v.rep
  have hs := fun i j hj ↦ input.mem j (v.pos i j hj)
  exact ⟨v.basis,v.table,rep,hs,Reduction.output_reduces input.order v.basis rep hs⟩

private def tally (P : ℕ→Prop) : ℕ → ℕ
  | 0 => 0
  | i+1 => if P i then tally P i+1 else tally P i

private theorem tally_le (P : ℕ→Prop) (i : ℕ) : tally P i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tally]; split <;> omega

private theorem tally_mono (P : ℕ→Prop) : Monotone (tally P) := by
  apply monotone_nat_of_le_succ
  intro i; rw [tally]; split <;> omega

private theorem tally_strict (P : ℕ→Prop) {i j : ℕ} (hi : P i) (lt : i<j) : tally P i<tally P j := by
  have h := tally_mono P (show i+1≤j from lt)
  rw [tally,if_pos hi] at h; omega

private theorem tally_covers (P : ℕ→Prop) (k j : ℕ) (h : j<tally P k) :
    ∃ i < k,P i ∧ tally P i=j := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    by_cases hk : j<tally P k
    · obtain ⟨i,hi,p,t⟩ := ih hk; exact ⟨i,by omega,p,t⟩
    · by_cases hp : P k
      · rw [tally,if_pos hp] at h; exact ⟨k,by omega,hp,by omega⟩
      · rw [tally,if_neg hp] at h; contradiction

private def active (b : Tableau n) (k : ℕ) := ∃ i : Slots n,i.val=k ∧ 0<b.weight i

private theorem active_iff (b : Tableau n) (i : Slots n) : active b i.val ↔ 0<b.weight i := by
  constructor
  · rintro ⟨j,h,hp⟩; exact Fin.ext h ▸ hp
  · exact fun hp ↦ ⟨i,rfl,hp⟩

private def orderOf (o : Labels n→Order n) (b : Tableau n) (i : Slots n) :=
  (b.slot i).elim (Equiv.refl _) o

private theorem real_label {A : Labels n→Slots n→ℚ} {z : Slots n→ℚ} {b : Tableau n}
    (rep : Reduction.Represents A z b) (i : Slots n) (hi : 0<b.weight i) : ∃ h,b.slot i=some h := by
  cases e : b.slot i with
  | some h => exact ⟨h,rfl⟩
  | none => exact (hi.ne' (rep.2.2.2 i e)).elim

private theorem unique_order {F : IntegralOracle n} {o : Labels n→Order n} {z : Slots n→ℚ} {b : Tableau n}
    (rep : Reduction.Represents (fun h ↦ augQ F (o h)) z b) {i j : Slots n} {h k : Labels n}
    (hi : b.slot i=some h) (hj : b.slot j=some k) (same : o h=o k) : i=j := by
  apply (Reduction.basis_li rep).injective
  funext u; simp [Reduction.basisMat,hi,hj,same]

private theorem one_weight {F : IntegralOracle n} {o : Labels n→Order n} {z : Slots n→ℚ} {b : Tableau n}
    (rep : Reduction.Represents (fun h ↦ augQ F (o h)) z b) (i : Slots n) (h : Labels n) (id : b.slot i=some h) :
    Reduction.sumRows o b (o h)=b.weight i := by
  rw [Reduction.sumRows_apply,Finset.sum_eq_single i]
  · simp [id]
  · intro j _ ne
    cases e : b.slot j with
    | none => rfl
    | some k => simp [show o k≠o h from fun eq ↦ ne (unique_order rep e id eq)]
  · simp

private theorem compact_display {F : IntegralOracle n} {o : Labels n→Order n} {z : Slots n→ℚ} {b : Tableau n}
    (m : Files) (rep : Reduction.Represents (fun h ↦ augQ F (o h)) z b)
    (cnt : m.rat 1 0=tally (active b) (n+1))
    (rows : ∀ (i : Slots n) (h : Labels n),0<b.weight i → b.slot i=some h →
      m.rat 2 (tally (active b) i.val)=b.weight i ∧
        ∀ v : Fin n,m.rat 3 (tally (active b) i.val*n+v.val)=((o h v).val:ℚ))
    (pt : ∀ v,m.rat 4 v.val=point (values F) (Reduction.sumRows o b) v) :
    displays (values F) (Reduction.sumRows o b) (m.pack n) := by
  classical
  let w := Reduction.sumRows o b
  let I := {i : Slots n // 0<b.weight i}
  let count := tally (active b)
  let idx (i : I) : Fin (count (n+1)) := ⟨count i.val.val,tally_strict _ ((active_iff b _).mpr i.property) i.val.isLt⟩
  have inj : Function.Injective idx := by
    intro i j eq
    have e : count i.val.val=count j.val.val := congrArg Fin.val eq
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy i.val.val j.val.val with lt|h|gt
    · exact ((tally_strict _ ((active_iff b _).mpr i.property) lt).ne e).elim
    · exact h
    · exact ((tally_strict _ ((active_iff b _).mpr j.property) gt).ne e.symm).elim
  have sur : Function.Surjective idx := by
    intro v
    obtain ⟨r,hr,⟨i,ei,hp⟩,e⟩ := tally_covers (active b) (n+1) v.val v.isLt
    exact ⟨⟨i,hp⟩,Fin.ext ((congrArg count ei).trans e)⟩
  let num := Equiv.ofBijective idx ⟨inj,sur⟩
  have ins (i : I) : orderOf o b i.val∈w.support := by
    obtain ⟨h,he⟩ := real_label rep i.val i.property
    have eq := one_weight rep i.val h he
    apply Finsupp.mem_support_iff.mpr
    simpa [orderOf,he,w,eq] using i.property.ne'
  let ord (i : I) : w.support := ⟨orderOf o b i.val,ins i⟩
  have oi : Function.Injective ord := by
    intro i j eq
    obtain ⟨h,hi⟩ := real_label rep i.val i.property
    obtain ⟨k,hj⟩ := real_label rep j.val j.property
    have eq' : orderOf o b i.val = orderOf o b j.val := congrArg Subtype.val eq
    exact Subtype.ext (unique_order rep hi hj (by simpa [orderOf,hi,hj] using eq'))
  have os : Function.Surjective ord := by
    intro p
    obtain ⟨i,h,hi,he,nonzero⟩ := Reduction.row_of_mem o b p.property
    refine ⟨⟨i,(rep.2.2.1 i).lt_of_ne nonzero.symm⟩,Subtype.ext ?_⟩
    simpa [ord,orderOf,hi] using he
  let label := Equiv.ofBijective ord ⟨oi,os⟩
  let enum := num.symm.trans label
  have card : count (n+1)=w.support.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr enum
  let row := (finCongr card.symm).trans enum
  refine ⟨cnt.trans (congrArg Nat.cast card),pt,row,?_⟩
  intro j
  let t : Fin (count (n+1)) := (finCongr card.symm) j
  let i := num.symm t
  obtain ⟨h,hi⟩ := real_label rep i.val i.property
  have numEq : count i.val.val=j.val := congrArg Fin.val (num.apply_symm_apply t)
  have orderEq : (row j).val=o h := by
    change orderOf o b i.val=o h
    simp [orderOf,hi]
  obtain ⟨wts,rks⟩ := rows i.val h i.property hi
  change m.rat 2 j.val=w (row j).val ∧ ∀ v : Fin n,m.rat 3 (j.val*n+v.val)=(((row j).val v).val:ℚ)
  rw [orderEq,← numEq]
  exact ⟨wts.trans (one_weight rep _ _ hi).symm,rks⟩

private theorem copy_ranks (f : ValueFunction n) (m : Files) (r h : ℕ) (nd : m.index 0=n)
    (dest : m.index 10=r) (src : m.index 11=h) (x : ℕ) (v : Fin n) :
    ((each 2 .vertices copyRank).eval f m).rat 3 (x*n+v.val)=
      if x=r then m.rat 20 (h*n+v.val) else m.rat 3 (x*n+v.val) := by
  have res := write_row f m 2 .vertices copyRank 3 r (by decide) (fun j ↦ m.rat 20 (h*n+j.val)) (fun j fresh ↦ by
    let z := scan f 2 .vertices copyRank m j.val
    have fr := scan_frame f 2 .vertices copyRank m j.val
    have dn : z.index 0=n := (fr.idx _ (by decide)).trans nd
    have di : z.index 10=r := (fr.idx _ (by decide)).trans dest
    have so : z.index 11=h := (fr.idx _ (by decide)).trans src
    have ji : z.index 2=j.val := (scan_control ..).1
    have rx : z.rat 20=m.rat 20 := fr.rat _ (by decide)
    change (copyRank.eval f z).rat 3=Function.update (z.rat 3) _ _
    simp [copyRank,put,rawRank,rawAddr,grid_val,data,nr,Expr.value,ix_val,Kernel.eval,packFlag,Files.put,
      dn,di,so,ji,rx]) n le_rfl x v
  exact res.trans (by simp only [v.isLt,and_true])

private theorem open_row (f : ValueFunction n) (m : Files) (b : Tableau n) (i : Slots n)
    (h : Labels n) (r : ℕ) (hr : r≤2*(n+1)) (mat : InTable m b) (id : b.slot i=some h)
    (src : m.index 1=i.val) (cnt : m.rat 1 0=r) :
    let z := openRow.eval f m
    z.index 10=r ∧ z.index 11=h.val ∧ z.rat 2=Function.update (m.rat 2) r (b.weight i) := by
  let a := (Kernel.fromReg 10 1).eval f m
  let b' := (set 38 (slot (ix 1))).eval f a
  let c := (Kernel.fromReg 11 38).eval f b'
  have ri : a.index 10=r := by simp [a,Kernel.eval,Files.setIdx,cnt,min_eq_right hr]
  have si : a.index 1=i.val := (keepI f (.fromReg 10 1) m 1 (by decide)).trans src
  have sv : a.rat 32 i.val=h.val := (mat.slot i).trans (by simp [id,slotCode])
  have d : b'.rat 38 0=h.val := by
    simp [b',set,slot,data,Kernel.eval,Expr.value,Address.val,ix_val,packFlag,Files.put,si,sv]
  have hk : h.val≤2*(n+1) := h.isLt.le
  have sj : c.index 11=h.val := by simp [c,Kernel.eval,Files.setIdx,d,min_eq_right hk]
  have fr : Frame (cmds [.fromReg 10 1,set 38 (slot (ix 1)),.fromReg 11 38]) m c := Kernel.frame ..
  have ri' : c.index 10=r :=
    (keepI f (.fromReg 11 38) b' 10 (by decide)).trans ((keepI f (set 38 (slot (ix 1))) a 10 (by decide)).trans ri)
  have ic : c.index 1=i.val := (fr.idx 1 (by decide)).trans src
  let last := put 2 (ix 10) (weight (ix 1))
  change (last.eval f c).index 10=r ∧ (last.eval f c).index 11=h.val ∧ (last.eval f c).rat 2=_
  refine ⟨(keepI f last c 10 (by decide)).trans ri',(keepI f last c 11 (by decide)).trans sj,?_⟩
  simp [last,put,weight,data,Kernel.eval,Expr.value,Address.val,ix_val,packFlag,Files.put,ri',ic,
    fr.rat 2 (by decide),fr.rat 33 (by decide),mat.weight i]

private theorem published_row (f : ValueFunction n) (m : Files) (b : Tableau n) (i : Slots n)
    (h : Labels n) (r : ℕ) (hr : r≤2*(n+1)) (mat : InTable m b) (id : b.slot i=some h)
    (src : m.index 1=i.val) (cnt : m.rat 1 0=r) (nd : m.index 0=n) :
    let z := publishRow.eval f m
    z.rat 1 0=(r+1:ℕ) ∧ z.rat 2=Function.update (m.rat 2) r (b.weight i) ∧
      ∀ (x : ℕ) (v : Fin n),z.rat 3 (x*n+v.val) =
        if x=r then m.rat 20 (h.val*n+v.val) else m.rat 3 (x*n+v.val) := by
  let a := openRow.eval f m
  let loop := each 2 .vertices copyRank
  let z := loop.eval f a
  let bump := set 1 (reg 1+one)
  have fa : Frame openRow m a := openRow.frame f m
  have fz : Frame loop a z := loop.frame f a
  obtain ⟨di,so,wt⟩ := open_row f m b i h r hr mat id src cnt
  have old : z.rat 1 0=r := (congrFun (fz.rat 1 (by decide)) 0).trans ((congrFun (fa.rat 1 (by decide)) 0).trans cnt)
  change (bump.eval f z).rat 1 0=_ ∧ (bump.eval f z).rat 2=_ ∧ ∀ x v,(bump.eval f z).rat 3 _=_
  refine ⟨?_,(keepR f bump z 2 (by decide)).trans ((fz.rat 2 (by decide)).trans wt),?_⟩
  · simp [bump,set,reg,one,Kernel.eval,Expr.value,Address.val,packFlag,Files.put,old,RationalTape.FieldOp.value,RationalTape.Literal.value]
  · intro x v
    rw [keepR f bump z 3 (by decide)]
    exact (copy_ranks f a r h.val ((fa.idx _ (by decide)).trans nd) di so x v).trans
      (by rw [fa.rat 20 (by decide),fa.rat 3 (by decide)])

private structure PrintedSlots (b : Tableau n) (orders : Labels n→Order n) (k : ℕ) (z : Files) : Prop where
  cnt : z.rat 1 0=tally (active b) k
  rows : ∀ (i : Slots n) (h : Labels n),i.val<k → 0<b.weight i → b.slot i=some h →
    z.rat 2 (tally (active b) i.val)=b.weight i ∧
      ∀ v : Fin n,z.rat 3 (tally (active b) i.val*n+v.val)=((orders h v).val:ℚ)

private theorem PrintedSlots.frame {b : Tableau n} {o : Labels n→Order n} {k : ℕ} {m z : Files}
    (h : PrintedSlots b o k m) (a : z.rat 1=m.rat 1) (c : z.rat 2=m.rat 2) (d : z.rat 3=m.rat 3) :
    PrintedSlots b o k z := by
  constructor
  · rw [a]; exact h.cnt
  · intro i j hi hp hs; rw [c,d]; exact h.rows i j hi hp hs

private theorem compact_prefix {F : IntegralOracle n} {b : Tableau n} {orders : Labels n→Order n}
    {vec : Slots n→ℚ} (f : ValueFunction n) (m : Files) (mat : InTable m b)
    (rep : Reduction.Represents (fun h ↦ augQ F (orders h)) vec b)
    (ranks : ∀ (h : Labels n) (v : Fin n),m.rat 20 (h.val*n+v.val)=((orders h v).val:ℚ))
    (nd : m.index 0=n) (zero : m.rat 1 0=0) (k : ℕ) (hk : k≤n+1) :
    PrintedSlots b orders k (scan f 1 .augmented visitSlot m k) := by
  let P := fun k z ↦ PrintedSlots b orders k z
  apply scan_ind (f:=f) (j:=1) (b:=.augmented) (p:=visitSlot) (m:=m) P _ _ hk
  · have h : PrintedSlots b orders 0 m := ⟨zero,fun i _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
    exact h.frame (loop_r (by decide) ..) (loop_r (by decide) ..) (loop_r (by decide) ..)
  · intro j hj; dsimp only; intro prev
    let i : Slots n := ⟨j,hj⟩
    let z := scan f 1 .augmented visitSlot m j
    let r := tally (active b) j
    have fr := scan_frame f 1 .augmented visitSlot m j
    have tab : InTable z b := mat.frame fr (by unfold KeepsTable; decide)
    have id : z.index 1=i.val := (scan_control ..).1
    have ct : z.rat 1 0=r := prev.cnt
    have idx : i.val=j := rfl
    have wts : z.rat 33 j=b.weight i := tab.weight i
    have next : PrintedSlots b orders (j+1) (visitSlot.eval f z) := by
      by_cases pos : 0<b.weight i
      · obtain ⟨h,hi⟩ := real_label rep i pos
        have test : active b j := (active_iff ..).mpr pos
        have count : tally (active b) (j+1)=r+1 := if_pos test
        have eq : visitSlot.eval f z=publishRow.eval f (packFlag z true) := by
          simp [visitSlot,whenK,iteK,Kernel.eval,Caller.zero,weight,data,Expr.value,ix_val,id,idx,wts,pos,
            RationalTape.Literal.value,RationalTape.Test.value,packFlag]
        obtain ⟨cnt,ws,rs⟩ := published_row f (packFlag z true) b i h r
          ((tally_le _ j).trans (by change j<n+1 at hj; omega)) ⟨tab.slot,tab.weight,tab.inv⟩ hi id ct
          ((fr.idx 0 (by decide)).trans nd)
        rw [eq]
        refine ⟨cnt.trans (congrArg Nat.cast count.symm),?_⟩
        intro l a lt po sa
        by_cases same : l.val=j
        · obtain rfl := (Fin.ext same : l=i)
          have he : h=a := Option.some.inj (hi.symm.trans sa)
          subst a
          have w := congrFun ws r
          refine ⟨w.trans (Function.update_self ..),?_⟩
          intro v
          exact (rs r v).trans ((if_pos rfl).trans ((congrFun (fr.rat 20 (by decide)) _).trans (ranks h v)))
        · have lt' : l.val<j := by omega
          have ne : tally (active b) l.val≠r := (tally_strict _ ((active_iff ..).mpr po) lt').ne
          obtain ⟨pw,pr⟩ := prev.rows l a lt' po sa
          refine ⟨(congrFun ws _).trans ((Function.update_of_ne ne ..).trans pw),?_⟩
          intro v; exact (rs _ v).trans ((if_neg ne).trans (pr v))
      · have test : ¬active b j := mt (active_iff b i).mp pos
        have count : tally (active b) (j+1)=r := if_neg test
        have eq : visitSlot.eval f z=packFlag z false := by
          simp [visitSlot,whenK,iteK,Kernel.eval,Caller.zero,weight,data,Expr.value,ix_val,id,idx,wts,pos,
            RationalTape.Literal.value,RationalTape.Test.value,packFlag]
        rw [eq]; refine ⟨ct.trans (congrArg Nat.cast count.symm),?_⟩
        intro l a lt po sa
        have ne : l.val≠j := fun e ↦ pos ((Fin.ext e : l=i) ▸ po)
        exact prev.rows l a (by omega) po sa
    exact next.frame (loop_r (by decide) ..) (loop_r (by decide) ..) (loop_r (by decide) ..)

private theorem compacted {F : IntegralOracle n} {b : Tableau n} {orders : Labels n→Order n}
    {vec : Slots n→ℚ} (f : ValueFunction n) (m : Files) (mat : InTable m b)
    (rep : Reduction.Represents (fun h ↦ augQ F (orders h)) vec b)
    (ranks : ∀ (h : Labels n) (v : Fin n),m.rat 20 (h.val*n+v.val)=((orders h v).val:ℚ))
    (nd : m.index 0=n) : PrintedSlots b orders (n+1) (compact.eval f m) := by
  let a := (set 1 zero).eval f m
  have fr : Frame (set 1 zero) m a := Kernel.frame ..
  exact compact_prefix f a (mat.frame fr (by unfold KeepsTable; decide)) rep
    (fun h v ↦ (congrFun (fr.rat _ (by decide)) _).trans (ranks h v)) ((fr.idx _ (by decide)).trans nd)
    (by simp [a,set,zero,Kernel.eval,Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put]) (n+1) le_rfl

private theorem moved_point (f : ValueFunction n) (m : Files) (s t : Fin n) (a d : ℚ)
    (si : m.index 7=s.val) (ti : m.index 8=t.val) (ne : s≠t)
    (ma : m.rat 30 0=a) (de : m.rat 29 0=d) (v : Fin n) :
    (movePoint.eval f m).rat 4 v.val=m.rat 4 v.val+a*d*direction s t v := by
  by_cases vt : v=t <;> by_cases vs : v=s <;>
    simp [movePoint,cmds,put,coord,data,reg,Kernel.eval,Expr.value,Address.val,ix_val,packFlag,
      Files.put,Function.update_apply,si,ti,ma,de,Fin.val_inj,vt,vs,ne,Ne.symm ne,direction,RationalTape.FieldOp.value] <;>
      first | ring | grind

private theorem raw_direction {f : ValueFunction n} {w : Mixture n} {s t : Fin n} {o : Order n}
    {e : Exchange n} (he : Triangular f o s t e) (a : ℚ) (u : Fin n) :
    point f (redistribute w o s t e a) u=point f w u+a*e.delta*direction s t u := by
  rw [← point_eval,redistribute_eval,point_eval]
  have h := he.2.2.2.2 u
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,he.2.2.2.1,one_mul] at h
  linear_combination a*h

private theorem finished_step {w : Mixture n} (F : IntegralOracle n) (m : Files) (cw : ConvexWeights w)
    (pre : BeforeReduction F w m) :
    let g := normalize (values F)
    let z := showBasis.eval (values F) (reduceBasis.eval (values F) m)
    ∃ next, Iteration g w next ∧ displays g next (z.pack n) ∧ ConvexWeights next ∧ next.support.card≤max 1 n := by
  let f := values F
  let g := normalize f
  let a := moveMass g w pre.o pre.t pre.ex
  let raw := redistribute w pre.o pre.s pre.t pre.ex a
  let b := reduceBasis.eval f m
  let c := compact.eval f b
  let z := movePoint.eval f c
  have fb : Frame reduceBasis m b := reduceBasis.frame f m
  have fc : Frame compact b c := compact.frame f b
  have fz : Frame movePoint c z := movePoint.frame f c
  obtain ⟨cr,it⟩ := pivot_step cw pre.pivot pre.triangular
  obtain ⟨tab,bt,rep,sub,red⟩ := reduced_table f m pre.view.dim pre.input cr
  let next := Reduction.sumRows pre.input.order tab
  have nr : Reduces g raw next := by simpa only [values_shifted] using red
  have cp := compacted f b bt rep (fun h v ↦ (congrFun (fb.rat _ (by decide)) _).trans (pre.input.ranks h v))
    ((fb.idx _ (by decide)).trans pre.view.dim)
  have pub : PrintedSlots tab pre.input.order (n+1) z := cp.frame
    (fz.rat _ (by decide)) (fz.rat _ (by decide)) (fz.rat _ (by decide))
  have src : c.index 7=pre.s.val := (fc.idx 7 (by decide)).trans ((fb.idx 7 (by decide)).trans pre.view.src)
  have dst : c.index 8=pre.t.val := (fc.idx 8 (by decide)).trans ((fb.idx 8 (by decide)).trans pre.view.dst)
  have mass : c.rat 30 0=a := (congrFun (fc.rat 30 (by decide)) _).trans
    ((congrFun (fb.rat 30 (by decide)) _).trans pre.amount)
  have del : c.rat 29 0=pre.ex.delta := (congrFun (fc.rat 29 (by decide)) _).trans
    ((congrFun (fb.rat 29 (by decide)) _).trans pre.delta)
  have pt (v : Fin n) : z.rat 4 v.val=point g next v := by
    have e := moved_point f c pre.s pre.t a pre.ex.delta src dst
      (fun h ↦ pre.pivot.2.2.2.2.2.2.2.1.ne (congrArg pre.o h)) mass del v
    have old : c.rat 4 v.val=point g w v := (congrFun (fc.rat 4 (by decide)) _).trans
      ((congrFun (fb.rat 4 (by decide)) _).trans (pre.pt v))
    exact e.trans ((congrArg (·+_) old).trans
      ((raw_direction pre.triangular a v).symm.trans (congrFun nr.2.2.1 v).symm))
  refine ⟨next,it next nr,?_,nr.1,nr.2.2.2.2⟩
  have pp (v : Fin n) : z.rat 4 v.val=point (values (shifted F)) next v := by rw [values_shifted]; exact pt v
  have d := compact_display z rep pub.cnt (fun i h po sl ↦ pub.rows i h i.isLt po sl) pp
  rw [values_shifted] at d; exact d

private structure Live (g : ValueFunction n) (w : Mixture n) (m : Files) where
  t : Fin n
  label : ∀ v : Fin n,m.rat 12 v.val=distance g w v
  edges : ∀ u v : Fin n,m.rat 11 (u.val*n+v.val)=indicator (Arc w u v)
  treg : m.rat 14 0=t.val
  dreg : m.rat 15 0=distance g w t
  neg : point g w t<0
  reach : distance g w t<n
  best : ∀ v,point g w v<0 → distance g w v<n → distance g w v<distance g w t ∨
    (distance g w v=distance g w t ∧ v≤t)

private theorem step_result {w : Mixture n} (F : IntegralOracle n) (m : Files)
    (live : Live (normalize (values F)) w m) (hs : Submodular (normalize (values F)))
    (cw : ConvexWeights w) (small : w.support.card≤max 1 n)
    (disp : displays (normalize (values F)) w (m.pack n)) (nd : m.index 0=n) (dr : m.rat 5 0=n) :
    let g := normalize (values F)
    let z := stepPhase.eval (values F) m
    ∃ next,Iteration g w next ∧ displays g next (z.pack n) ∧ ConvexWeights next ∧ next.support.card≤max 1 n := by
  let f := values F
  let a := predecessors.eval f m
  let b := candidates.eval f a
  let c := greedyColumns.eval f b
  let d := exchange.eval f c
  have fa : Frame predecessors m a := predecessors.frame f m
  obtain ⟨choice⟩ := choose_pivot f m nd disp small live.edges live.label live.t live.treg live.dreg live.neg live.reach live.best
  have small' : w.support.card≤n := small.trans (max_le (by have := live.t.isLt; omega) le_rfl)
  obtain ⟨⟨p⟩,cm⟩ := prepare_result F a choice (frame_display fa disp (by decide) (by decide) (by decide) (by decide))
    ((fa.idx 0 (by decide)).trans nd) ((congrFun (fa.rat 5 (by decide)) _).trans dr) small'
  obtain ⟨before⟩ := exchanged F c p hs choice.pivot cw (Nat.le_succ_of_le small') cm
  exact finished_step F d cw before

private def startFiles (F : IntegralOracle n) := setup.eval (values F) (initialFiles F)
private def tested (F : IntegralOracle n) (m : Files) := testPhase.eval (values F) m
private def advanceFiles (F : IntegralOracle n) (m : Files) := tested F (stepPhase.eval (values F) m)

private def StartW (n : ℕ) : Mixture n := Finsupp.single (Equiv.refl _) 1

private def Good (n : ℕ) (m : Files) := Dimensions n m ∧ Room n tmpReg m ∧ m.index 0=n ∧ m.tags=[]

private theorem good_frame {f : ValueFunction n} {p : Kernel} (v : p.valid tmpReg) (keep : RetainsDims p)
    (fix : 0∉p.iWrites) (quiet : p.tagsWritten=false) {m : Files} (h : Good n m) : Good n (p.eval f m) :=
  ⟨(p.frame f m).dims keep h.1,p.room f v m h.2.1,((p.frame f m).idx _ fix).trans h.2.2.1,
    ((p.frame f m).tags quiet).trans h.2.2.2⟩

private theorem initial_room (F : IntegralOracle n) : Room n tmpReg (initialFiles F) := by
  let m := initialFiles F
  change Room n tmpReg m
  constructor
  · intro i hi; change (m.rat i 0)=0
    have he : 7 < i := by change 200 ≤ i at hi; omega
    obtain ⟨j,hj⟩ : ∃ j,i=j+8 := ⟨i-8,by omega⟩
    subst i; simp [m,initialFiles,rewound,scanned,scalar]
  · intro j; simp [m,initialFiles]; split <;> omega

private theorem initial_good (F : IntegralOracle n) : Good n (startFiles F) := by
  let m := initialFiles F
  have dn : m.rat 5 0=n := by simp [m,initialFiles,rewound,scanned,scalar]
  have room := initial_room F
  refine ⟨?_,setup.room (values F) (by decide) m room,?_,?_⟩
  · constructor
    · intro b
      cases b <;> simp [startFiles,setup,cmds,set,reg,Kernel.eval,Expr.value,RationalTape.FieldOp.value,
        one,RationalTape.Literal.value,Address.val,packFlag,Files.put,Extent.reg,Extent.val,
        show (initialFiles F).rat 5 0=n from dn] <;> ring
    · simp [startFiles,setup,cmds,set,reg,Kernel.eval,Expr.value,one,RationalTape.Literal.value,
        Address.val,packFlag,Files.put]
  · exact (keepI (values F) setup m 0 (by decide)).trans (by simp [m,initialFiles])
  · exact (setup.frame (values F) m).tags (by decide)

private structure Snapshot (F : IntegralOracle n) where
  m : Files
  w : Mixture n
  good : Good n m
  display : displays (normalize (values F)) w (m.pack n)
  convex : ConvexWeights w
  small : w.support.card≤max 1 n
  label : ∀ v : Fin n,m.rat 12 v.val=distance (normalize (values F)) w v
  halt : m.flag=false → Terminal (normalize (values F)) w
  live : m.flag=true → Nonempty (Live (normalize (values F)) w m)

private def snapshot (F : IntegralOracle n) (m : Files) (w : Mixture n) (good : Good n m)
    (showing : displays (normalize (values F)) w (m.pack n)) (cw : ConvexWeights w) (small : w.support.card≤max 1 n) :
    Snapshot F := by
  let g := normalize (values F)
  let z := tested F m
  have res := test_result (values F) m good.2.2.1 (good.1.1 .vertices) showing small
  have lab := res.1
  have edge := res.2.1
  have info := res.2.2
  refine ⟨z,w,good_frame test_valid.1 test_dims (by decide) (by decide) good,
    frame_display (testPhase.frame (values F) m) showing (by decide) (by decide) (by decide) (by decide),
    cw,small,lab,?_,?_⟩
  · intro e; rcases info with h|h
    · exact h.2
    · exact False.elim (Bool.noConfusion (e.symm.trans h.1))
  · intro e; rcases info with h|h
    · exact False.elim (Bool.noConfusion (e.symm.trans h.1))
    · obtain ⟨t,reg,dl,neg,rch,max⟩ := h.2
      exact ⟨⟨t,lab,edge,reg,dl,neg,rch,max⟩⟩

private def firstSnap (F : IntegralOracle n) : Snapshot F :=
  snapshot F (startFiles F) (StartW n) (initial_good F)
    (frame_display (setup.frame (values F) (initialFiles F)) (initialFiles_display F)
      (by decide) (by decide) (by decide) (by decide))
    (init_convex _) (by simp [StartW,Finsupp.support_single_ne_zero _ (one_ne_zero : (1:ℚ)≠0)])

private theorem first_state (F : IntegralOracle n) :
    (firstSnap F).m=tested F (startFiles F) ∧ (firstSnap F).w=StartW n := by
  constructor <;> rfl

private theorem snapshot_next (F : IntegralOracle n) (hs : Submodular (normalize (values F)))
    (s : Snapshot F) (on : s.m.flag=true) :
    ∃ z : Snapshot F,z.m=advanceFiles F s.m ∧ Iteration (normalize (values F)) s.w z.w := by
  obtain ⟨l⟩ := s.live on
  obtain ⟨w,it,disp,cw,small⟩ := step_result F s.m l hs s.convex s.small s.display s.good.2.2.1 (s.good.1.1 .vertices)
  have hg := good_frame (f:=values F) step_valid.1 step_dims (by decide) (by decide) s.good
  exact ⟨snapshot F _ w hg disp cw small,rfl,it⟩

private theorem Snapshot.nonterminal {F : IntegralOracle n} (s : Snapshot F) (on : s.m.flag=true) :
    ¬ Terminal (normalize (values F)) s.w := by
  obtain ⟨l⟩ := s.live on
  intro ht
  have eq := (Finset.mem_filter.mp (ht l.t l.neg)).2
  exact l.reach.ne eq

private def successor (F : IntegralOracle n) (hs : Submodular (normalize (values F))) (s : Snapshot F) :=
  if h : s.m.flag=true then (snapshot_next F hs s h).choose else s

private def stateAt (F : IntegralOracle n) (hs : Submodular (normalize (values F))) : ℕ→Snapshot F
  | 0 => firstSnap F
  | i+1 => successor F hs (stateAt F hs i)

private structure History (F : IntegralOracle n) (K : ℕ) (k : ℕ) where
  snap : ℕ → Snapshot F
  D : Fin (k+1)→ℕ
  bound : k≤20*(n+1)^5
  first : (snap 0).m=tested F (startFiles F)
  one : (snap 0).w=StartW n
  done : (snap k).m.flag=false
  on : ∀ i < k,(snap i).m.flag=true
  next : ∀ i < k,(snap (i+1)).m=advanceFiles F (snap i).m
  iter : ∀ i < k,Iteration (normalize (values F)) (snap i).w (snap (i+1)).w
  denOne : D 0=1
  den : ∀ i,CommonDenominator (normalize (values F)) (snap i.val).w (D i) ∧
    (D i).size ≤ 1+i.val*increment 54 K n
  grow : ∀ i : Fin k,∃ q : ℕ,0<q ∧ D i.succ=D i.castSucc*q ∧ q.size ≤ increment 54 K n ∧
    (D i.succ).size≤(D i.castSucc).size+increment 54 K n

private theorem normalized_sub {f : ValueFunction n} (hs : Submodular f) : Submodular (normalize f) := by
  intro A B; unfold normalize; linarith [hs A B]

private theorem history_exists {F : IntegralOracle n} {K : ℕ} (hs : Submodular (values F)) (hf : LinearlyBounded K F) :
    ∃ k,Nonempty (History F K k) := by
  let g := normalize (values F)
  let hsub := normalized_sub hs
  let s := stateAt F hsub
  have sel (i : ℕ) (on : (s i).m.flag=true) :
      (s (i+1)).m=advanceFiles F (s i).m ∧ Iteration g (s i).w (s (i+1)).w := by
    have eq : s (i+1)=(snapshot_next F hsub (s i) on).choose := dif_pos on
    rw [eq]; exact (snapshot_next F hsub (s i) on).choose_spec
  have flag (i : ℕ) (hn : ¬Terminal g (s i).w) : (s i).m.flag=true := by
    cases h : (s i).m.flag <;> first | rfl | exact False.elim (hn ((s i).halt h))
  obtain ⟨k,bound,endk,early⟩ := first_terminal (fun i ↦ (s i).w) (first_state F).2
    (fun i hi ↦ (sel i (flag i hi)).2)
  have running (i : ℕ) (hi : i<k) := flag i (early i hi)
  have stop : (s k).m.flag=false := by cases e : (s k).m.flag <;> first | rfl | exact False.elim ((s k).nonterminal e endk)
  have it (i : ℕ) (hi : i<k) := (sel i (running i hi)).2
  obtain ⟨D,one,den,grow⟩ := denominator_history hf (fun i : Fin (k+1) ↦ (s i.val).w) _ (first_state F).2
    (fun i ↦ it i.val i.isLt)
  exact ⟨k,⟨⟨s,D,bound,(first_state F).1,(first_state F).2,stop,running,fun i hi ↦ (sel i (running i hi)).1,
    it,one,den,grow⟩⟩⟩

private def limit (c n : ℕ) : Cost := ⟨c*(n+1)^5,c*(n+1)^3,c*(n+1)^2⟩

private theorem Cost.trans {c d e : Cost} (h : c.dom d) (g : d.dom e) : c.dom e :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

private theorem limit_join (a b : ℕ) (n : ℕ) :
    ((limit a n).join (limit b n)).dom (limit (1+a+b) n) := by
  dsimp [limit,Cost.join,Cost.dom]
  have : 1≤(n+1)^5 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega

private theorem limit_widen {a b : ℕ} (h : a≤b) (n : ℕ) : (limit a n).dom (limit b n) :=
  ⟨Nat.mul_le_mul_right _ h,Nat.mul_le_mul_right _ h,Nat.mul_le_mul_right _ h⟩

private def coeff (p : Kernel) := p.envelope.work.coef+p.envelope.arith.coef+p.envelope.calls.coef

private theorem limited (p : Kernel) (n : ℕ) (deg : p.envelope.work.deg≤5 ∧ p.envelope.arith.deg≤3 ∧
    (p.envelope.calls.deg≤2 ∨ p.envelope.calls.coef=0)) : (p.fee n).dom (limit (coeff p) n) := by
  apply Cost.trans (p.encloses n)
  have bound (a : Power) (d : ℕ) (hd : a.deg≤d) (c : ℕ) (hc : a.coef≤c) : a.eval n≤c*(n+1)^d :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)
  refine ⟨bound _ _ deg.1 _ (by unfold coeff; omega),bound _ _ deg.2.1 _ (by unfold coeff; omega),
    ?_⟩
  rcases deg.2.2 with h|h
  · exact bound _ _ h _ (by unfold coeff; omega)
  · change p.envelope.calls.eval n ≤ _
    simp [Power.eval,h]

private def setup_degrees : setup.envelope.work.deg≤5 ∧ setup.envelope.arith.deg≤3 ∧ (setup.envelope.calls.deg≤2 ∨ setup.envelope.calls.coef=0) := by decide
private def scale := 120+coeff setup+2*coeff testPhase+coeff stepPhase+coeff output

private theorem Run.bits {f : ValueFunction n} {B T : ℕ} {c p s z} (h : Run f B c p s z) (le : B≤T) :
    Run f T c p s z := by
  obtain ⟨t,run,pay⟩ := h
  exact ⟨t,run,pay.steps,pay.arith,pay.calls,fun e he q hq ↦ (pay.writes e he q hq).trans le⟩

private theorem Run.limited {f : ValueFunction n} {B : ℕ} {c d p s z}
    (h : Run f B c p s z) (dom : c.dom d) : Run f B d p s z := h.mono dom.1 dom.2.1 dom.2.2

private theorem bound_head {F : IntegralOracle n} {K B : ℕ} (hf : LinearlyBounded K F) (hb : initWidth K n≤B)
    (setRun : Run (values F) B (setup.fee n) (code setup) ((initialFiles F).pack n) ((startFiles F).pack n))
    (testRun : Run (values F) B (testPhase.fee n) (code testPhase) ((startFiles F).pack n) ((tested F (startFiles F)).pack n)) :
    Run (values F) B (limit scale n) startCode (initial [n] []) ((tested F (startFiles F)).pack n) := by
  have init := Run.bits (initialization_run hf) hb
  have rewind := Run.bits (rewind_run F K) hb
  have a := init.seq rewind
  have d : (Cost.join ⟨(n+30)*(n+2),2*n,n+1⟩ ⟨20*n+3,2*n+1,0⟩).dom (limit 110 n) := by
    dsimp [Cost.dom,Cost.join,limit]; refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
  have rt := (Run.limited setRun (limited _ n setup_degrees)).seq (Run.limited testRun (limited _ n test_degrees))
  apply Run.limited ((Run.limited a d).seq (Run.limited rt (limit_join ..)))
  exact Cost.trans (limit_join ..) (limit_widen (by unfold scale; omega) n)

private theorem bound_cycle {F : IntegralOracle n} {B : ℕ} {m : Files}
    (stepRun : Run (values F) B (stepPhase.fee n) (code stepPhase) (m.pack n) ((stepPhase.eval (values F) m).pack n))
    (testRun : Run (values F) B (testPhase.fee n) (code testPhase) ((stepPhase.eval (values F) m).pack n)
      ((advanceFiles F m).pack n)) : Run (values F) B (limit scale n) cycleCode (m.pack n) ((advanceFiles F m).pack n) := by
  apply Run.limited ((Run.limited stepRun (limited _ n ⟨step_degrees.1,step_degrees.2.1,Or.inl step_degrees.2.2⟩)).seq (Run.limited testRun (limited _ n test_degrees)))
  exact Cost.trans (limit_join ..) (limit_widen (by unfold scale; omega) n)

private def plusCost (a b : Cost) : Cost := ⟨a.steps+b.steps,a.arith+b.arith,a.calls+b.calls⟩
private def timesCost (k : ℕ) (c : Cost) : Cost := ⟨k*c.steps,k*c.arith,k*c.calls⟩

private theorem paid_append {B c d} {t u : Trace} (a : Paid B c t) (b : Paid B d u) :
    Paid B (plusCost c d) (t++u) := by
  refine ⟨by simpa [plusCost] using Nat.add_le_add a.steps b.steps,
    by simpa [arithmetic,plusCost] using Nat.add_le_add a.arith b.arith,
    by simpa [entries,plusCost] using Nat.add_le_add a.calls b.calls,?_⟩
  intro e he q hq
  exact (List.mem_append.mp he).elim (fun h ↦ a.writes e h q hq) (fun h ↦ b.writes e h q hq)

private theorem paid_dom {B c d} {t : Trace} (a : Paid B c t) (h : c.dom d) : Paid B d t :=
  ⟨a.steps.trans h.1,a.arith.trans h.2.1,a.calls.trans h.2.2,a.writes⟩

private def tickE : Event := .base .tick
private theorem paid_tick (B : ℕ) : Paid B ⟨1,0,0⟩ [tickE] :=
  ⟨le_rfl,le_rfl,le_rfl,by intro e he q hq; simp only [List.mem_singleton] at he; subst e; exact nomatch hq⟩

private def front (F : IntegralOracle n) := tested F (startFiles F)
private def park : Stack ℕ := [some (.loop cycleCode),some (code output)]

private def pathTrace (u : Trace) (v : ℕ→Trace) : ℕ → Trace
  | 0 => u
  | i+1 => pathTrace u v i ++ v i

private theorem path_suffix (u : Trace) (v : ℕ→Trace) {i k : ℕ} (h : i≤k) :
    ∃ w,pathTrace u v k=pathTrace u v i++w := by
  induction k,h using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm⟩
  | succ k hk ih =>
    obtain ⟨w,eq⟩ := ih
    exact ⟨w++v k,by rw [pathTrace,eq,List.append_assoc]⟩

private structure CutRun (F : IntegralOracle n) (B : ℕ) {K k : ℕ} (hist : History F K k) where
  full : Trace
  clock : Fin (k+1)→ℕ
  runs : Runs none (valueCall (values F)) program (initial [n] []) full ((output.eval (values F) (hist.snap k).m).pack n)
  paid : Paid B (timesCost (k+2) (limit (scale+2) n)) full
  strict : StrictMono clock
  front : Paid B (limit (scale+2) n) (full.take (clock 0))
  back : Paid B (limit (scale+2) n) (full.drop (clock (Fin.last k)))
  fitClock : ∀ i,clock i≤full.length
  atClock : ∀ i,Reach none (valueCall (values F)) [some program] (initial [n] []) (full.take (clock i))
    park ((hist.snap i.val).m.pack n)
  middle : ∀ i : Fin k,Paid B (limit (scale+2) n) ((full.drop (clock i.castSucc)).take (clock i.succ-clock i.castSucc))

private theorem assemble {F : IntegralOracle n} {B K k : ℕ} (hist : History F K k)
    (head : Run (values F) B (limit scale n) startCode (initial [n] []) ((front F).pack n))
    (round : ∀ i < k,Run (values F) B (limit scale n) cycleCode ((hist.snap i).m.pack n) ((hist.snap (i+1)).m.pack n))
    (tail : Run (values F) B (limit scale n) (code output) ((hist.snap k).m.pack n)
      ((output.eval (values F) (hist.snap k).m).pack n)) : Nonempty (CutRun F B hist) := by
  classical
  let f := values F
  let store (i : ℕ) := (hist.snap i).m.pack n
  let out := (output.eval f (hist.snap k).m).pack n
  let fee := limit (scale+2) n
  obtain ⟨pre,hp,paidP⟩ := head
  obtain ⟨post,ht,paidT⟩ := tail
  let beginT := tickE::(pre++[tickE])
  let endT := tickE::post
  have hp' : Reach none (valueCall f) [some program] (initial [n] []) beginT park (store 0) := by
    have cont := hp [some (.seq (.loop cycleCode) (code output))]
    dsimp only [store]; rw [hist.first]
    exact .next rfl (reach_trans cont (.next rfl (.refl ..)))
  have halt : (store k).flag=false := hist.done
  have ht' : Reach none (valueCall f) park (store k) endT [] out := .next (by simp [park,step,halt,tickE,store]) (ht [])
  let raw (i : ℕ) := if h : i<k then (round i h).choose else []
  let segment (i : ℕ) := tickE::raw i
  have seg (i : ℕ) (h : i<k) : Reach none (valueCall f) park (store i) (segment i) park (store (i+1)) ∧
      Paid B (limit scale n).tick (segment i) := by
    obtain ⟨reach,pay⟩ := (round i h).choose_spec
    have on : (store i).flag=true := hist.on i h
    simp only [segment,raw,dif_pos h]
    exact ⟨.next (by simp [park,step,on,tickE,store]) (reach park),pay.tick⟩
  have tickFee : (limit scale n).tick.dom fee := by
    dsimp [Cost.tick,Cost.dom,limit,fee]; refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
  have beginP : Paid B fee beginT := by
    apply paid_dom (Paid.tick (paid_append paidP (paid_tick B)))
    dsimp [Cost.dom,Cost.tick,plusCost,fee,limit]; refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
  have endP : Paid B fee endT := paid_dom paidT.tick tickFee
  let preT := pathTrace beginT segment
  let trace := preT k++endT
  let clock (i : Fin (k+1)) := (preT i.val).length
  have walk (i : ℕ) (hi : i≤k) : Reach none (valueCall f) [some program] (initial [n] []) (preT i) park (store i) ∧
      Paid B (timesCost (i+1) fee) (preT i) := by
    induction i with
    | zero => exact ⟨hp',by simpa [timesCost,preT,pathTrace] using beginP⟩
    | succ i ih =>
      obtain ⟨pr,pf⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨r,q⟩ := seg i hi
      refine ⟨reach_trans pr r,?_⟩
      exact paid_dom (paid_append pf (paid_dom q tickFee)) (by dsimp [plusCost,timesCost,Cost.dom]; refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega)
  have extend (i : ℕ) (h : i≤k) : ∃ l,trace=preT i++l := by
    obtain ⟨l,eq⟩ := path_suffix beginT segment h
    exact ⟨l++endT,by simp only [trace,preT,eq,List.append_assoc]⟩
  have take (i : ℕ) (h : i≤k) : trace.take (preT i).length=preT i := by
    obtain ⟨l,e⟩ := extend i h; rw [e,List.take_left]
  have all := walk k le_rfl
  refine ⟨⟨trace,clock,reach_trans all.1 ht',paid_dom (paid_append all.2 endP) ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change (plusCost (timesCost (k+1) fee) fee).dom (timesCost (k+2) fee)
    dsimp [Cost.dom,plusCost,timesCost]; refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change (preT i.val).length < (preT i.val++segment i.val).length
    simp [segment]
  · change Paid B fee (trace.take (preT 0).length)
    rw [take 0 (Nat.zero_le _)]; exact beginP
  · change Paid B fee ((preT k++endT).drop (preT k).length)
    rw [List.drop_left]; exact endP
  · intro i; obtain ⟨l,e⟩ := extend i.val (Nat.le_of_lt_succ i.isLt)
    simp [clock,e]
  · intro i; change Reach _ _ _ _ (trace.take (preT i.val).length) _ _
    rw [take _ (Nat.le_of_lt_succ i.isLt)]; exact (walk _ (Nat.le_of_lt_succ i.isLt)).1
  · intro i
    obtain ⟨l,e⟩ := extend (i.val+1) i.isLt
    change trace=(preT i.val++segment i.val)++l at e
    change Paid B fee ((trace.drop (preT i.val).length).take
      ((preT i.val++segment i.val).length-(preT i.val).length))
    rw [e,List.append_assoc,List.drop_left,List.length_append,Nat.add_sub_cancel_left,List.take_left]
    exact paid_dom (seg i.val i.isLt).2 tickFee

private theorem minimization_from_cuts (b e : ℕ)
    (exec : ∀ (n K : ℕ) (F : IntegralOracle n), Submodular (values F) → LinearlyBounded K F →
      ∀ k (hist : History F K k), Nonempty (CutRun F (b*(n+(K+1).size+2)^e) hist)) :
    SchrijverMinimization := by
  let c := 54+22*(scale+2)+b
  let d := max 10 e
  refine ⟨program,c,d,?_⟩
  intro n K F
  dsimp only
  intro hs hf
  obtain ⟨k,⟨h⟩⟩ := history_exists hs hf
  obtain ⟨r⟩ := exec n K F hs hf k h
  let s := h.snap k
  let g := normalize (values F)
  let X := unreachable g s.w
  let B := c*(n+(K+1).size+2)^d
  have widen : b*(n+(K+1).size+2)^e ≤ B :=
    Nat.mul_le_mul (by dsimp [c]; omega) (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  have two : 2 ≤ B := by
    have pos := Nat.one_le_pow d (n+(K+1).size+2) (by omega)
    dsimp [B,c]; nlinarith
  have fits : Fits (initial [n] []) B := by
    constructor
    · intro j i
      simpa [initial,RationalTape.initial,RationalTape.ratSize,Nat.size_one] using two
    · simp [initial,RationalTape.initial]
  have writes : WritesFit r.full B := fun a ha q hq ↦ (r.paid.writes a ha q hq).trans widen
  have bk : k+2 ≤ 22*(n+1)^5 := by
    have := h.bound; have := Nat.one_le_pow 5 (n+1) (by omega); omega
  have charge (t : ℕ) : (k+2)*((scale+2)*(n+1)^t) ≤ c*(n+1)^(5+t) := calc
    _ ≤ (22*(n+1)^5)*((scale+2)*(n+1)^t) := Nat.mul_le_mul_right _ bk
    _ = (22*(scale+2))*(n+1)^(5+t) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [c]; omega)
  have base : 54≤c := by dsimp [c]; omega
  have inc : increment 54 K n ≤ increment c K n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ base)
  have phase {u : Trace} (p : Paid (b*(n+(K+1).size+2)^e) (limit (scale+2) n) u) :
      phaseCost c n u := by
    have dom := limit_widen (a:=scale+2) (b:=c) (by dsimp [c]; omega) n
    exact ⟨p.arith.trans dom.2.1,p.calls.trans dom.2.2⟩
  have halt := s.halt h.done
  have opt := (terminalOptimality n g (s.w) (normalized_sub hs) (sub_self _) s.convex halt).2.2
  refine ⟨r.full,_,X,r.runs,⟨r.paid.steps.trans ((charge 5).trans ?_),fits,writes⟩,
    r.paid.arith.trans (charge 3),r.paid.calls.trans (charge 2),
    output_result (values F) s.m (s.good.1.1 .vertices) s.label s.good.2.2.2,?_,?_,
    linked_of_run r.runs fits writes⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  · intro A
    have z := opt A
    change (F X:ℚ)-F ∅ ≤ F A-F ∅ at z
    exact_mod_cast (show (F X:ℚ) ≤ F A by linarith)
  · refine ⟨k,fun i ↦ (h.snap i.val).w,r.clock,h.D,h.bound.trans (Nat.mul_le_mul_right _ (by omega)),
      r.strict,⟨_,h.one⟩,h.denOne,halt,rfl,phase r.front,phase r.back,?_,?_⟩
    · intro i
      refine ⟨r.fitClock i,(h.den i).1,(h.den i).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ inc) 1),
        park,_,r.atClock i,(h.snap i.val).display⟩
    · intro i
      obtain ⟨q,hq,eq,h1,h2⟩ := h.grow i
      exact ⟨h.iter _ i.isLt,phase (r.middle i),q,hq,eq,h1.trans inc,h2.trans (Nat.add_le_add_left inc _)⟩

/-! Bit bounds for the sequential implementation. Integer sums can acquire
one bit per addition. Reading or copying a rational does not increase its
size. The remaining rational assignments are bounded using their geometric
meaning at the corresponding loop prefix. -/

private def wholeFile (j : ℕ) : Bool :=
  j ∈ ([0,1,3,5,8,9,10,11,12,13,14,15,16,17,18,20,21,22,26,28] : List ℕ) || 120 ≤ j

private def IntegralQ (q : ℚ) := ∃ z : ℤ,q=z
private def IntCells (m : Files) := ∀ j,wholeFile j=true → ∀ i,IntegralQ (m.rat j i)

private theorem IntCells.put {m : Files} {j a : ℕ} {q : ℚ} (h : IntCells m)
    (hw : wholeFile j=true → IntegralQ q) : IntCells (m.put j a q) := by
  intro k hk i
  by_cases eq : k=j
  · subst k; by_cases ia : i=a
    · subst i; rw [put_here]; exact hw hk
    · simp [Files.put,ia]; exact h _ hk _
  · rw [put_other _ eq]; exact h _ hk _

private def wholeExpr : Expr → Bool
  | .lit _ => true
  | .read j _ => wholeFile j
  | .field .add a b | .field .sub a b => wholeExpr a && wholeExpr b
  | _ => false

private theorem both_true {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by simpa using h

private theorem wholeExpr_sound (m : Files) (h : IntCells m) (x : Expr) (hx : wholeExpr x=true) :
    IntegralQ (x.value m) := by
  induction x with
  | lit l => cases l <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨-1,rfl⟩
  | read j a => exact h j hx _
  | field op a b ia ib =>
    cases op <;> simp only [wholeExpr,Bool.and_eq_true,Bool.false_eq_true] at hx
    · obtain ⟨u,hu⟩ := ia hx.1; obtain ⟨v,hv⟩ := ib hx.2
      exact ⟨u+v,by simp only [Expr.value,RationalTape.FieldOp.value,hu,hv,Int.cast_add]⟩
    · obtain ⟨u,hu⟩ := ia hx.1; obtain ⟨v,hv⟩ := ib hx.2
      exact ⟨u-v,by simp only [Expr.value,RationalTape.FieldOp.value,hu,hv,Int.cast_sub]⟩
    all_goals contradiction

private def typed : Kernel → Bool
  | .assign j _ x => !wholeFile j || wholeExpr x
  | .seq p q | .branch p q => typed p && typed q
  | .range _ _ _ p => typed p
  | _ => true

private theorem int_loop {m : Files} (h : IntCells m) (idx ri i N : ℕ) : IntCells (loopStore m idx ri i N) :=
  IntCells.put (m:=m.setIdx idx i false) h (fun _ ↦ ⟨i,by simp⟩)

private theorem typed_result (F : IntegralOracle n) (p : Kernel) (hp : typed p=true)
    (m : Files) (h : IntCells m) : IntCells (p.eval (values F) m) := by
  induction p generalizing m with
  | assign j a x => exact h.put fun hj ↦ wholeExpr_sound _ h x (by simpa [typed,hj] using hp)
  | value => exact h.put fun _ ↦ ⟨_,rfl⟩
  | skip | compare | flag | mask | tag | fromReg => exact h
  | seq p q ip iq =>
    obtain ⟨h1,h2⟩ := both_true hp
    exact iq h2 _ (ip h1 _ h)
  | branch p q ip iq =>
    obtain ⟨h1,h2⟩ := both_true hp
    cases e : m.flag <;> simp [Kernel.eval,e] <;> first | exact iq h2 _ h | exact ip h1 _ h
  | range idx ri b p ih =>
    have all (i : ℕ) : IntCells (states (p.eval (values F)) m idx ri (b.val n) i) := by
      induction i with
      | zero => exact int_loop h _ _ _ _
      | succ i hi => exact int_loop (ih hp _ hi) _ _ _ _
    exact all _

private def noDiv : Expr → Bool
  | .field .div .. => false
  | .field _ a b => noDiv a && noDiv b
  | _ => true

private theorem defined_of_noDiv (m : Files) (x : Expr) (hx : noDiv x=true) : x.defined m := by
  induction x with
  | lit | read => trivial
  | field op a b ia ib =>
    cases op <;> simp [noDiv] at hx <;> exact ⟨ia hx.1,ib hx.2,by simp⟩

private def cheap : Expr → Bool
  | .lit _ | .read .. => true
  | .field op a b => wholeExpr (.field op a b)

private def height : Expr → ℕ
  | .lit _ | .read .. => 0
  | .field _ a b => 1+max (height a) (height b)

private theorem abs_add_bits (u v : ℤ) : max (u+v).natAbs.size (u-v).natAbs.size ≤
    max u.natAbs.size v.natAbs.size + 1 := by
  let M := max u.natAbs.size v.natAbs.size
  have a : u.natAbs < 2^M := Nat.size_le.mp (le_max_left ..)
  have b : v.natAbs < 2^M := Nat.size_le.mp (le_max_right ..)
  apply max_le <;> apply Nat.size_le.mpr <;> change _ < 2^(M+1) <;> rw [pow_succ]
  · have := Int.natAbs_add_le u v; omega
  · have := Int.natAbs_sub_le u v; omega

private theorem integer_sum_bits {x y : ℚ} (ix : IntegralQ x) (iy : IntegralQ y) (H : ℕ)
    (hx : RationalTape.ratSize x ≤ H) (hy : RationalTape.ratSize y ≤ H) :
    RationalTape.ratSize (x+y) ≤ H+1 ∧ RationalTape.ratSize (x-y) ≤ H+1 := by
  obtain ⟨u,rfl⟩ := ix; obtain ⟨v,rfl⟩ := iy
  rw [← Int.cast_add,← Int.cast_sub]
  have z := abs_add_bits u v
  simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast,Nat.size_one] at *
  omega

private theorem cheap_of_whole (x : Expr) (h : wholeExpr x=true) : cheap x=true := by cases x <;> first | rfl | exact h

private theorem cheap_bounded {m : Files} (hi : IntCells m) {H : ℕ} (hh : 3≤H) (hfit : FitsCells H m)
    (x : Expr) (h : cheap x=true) : x.defined m ∧ RationalTape.ratSize (x.value m) ≤ H+height x := by
  induction x with
  | lit l => cases l <;> refine ⟨trivial,?_⟩ <;> apply le_trans _ hh <;> norm_num [Expr.value,RationalTape.ratSize,RationalTape.Literal.value]
  | read j a => exact ⟨trivial,hfit j _⟩
  | field op a b ia ib =>
    have aux (wa : wholeExpr a=true) (wb : wholeExpr b=true) :=
      integer_sum_bits (wholeExpr_sound m hi a wa) (wholeExpr_sound m hi b wb)
        (H+max (height a) (height b))
        ((ia (cheap_of_whole a wa)).2.trans (Nat.add_le_add_left (le_max_left ..) _))
        ((ib (cheap_of_whole b wb)).2.trans (Nat.add_le_add_left (le_max_right ..) _))
    cases op <;> simp only [cheap,wholeExpr,Bool.and_eq_true,Bool.false_eq_true] at h
    · exact ⟨⟨(ia (cheap_of_whole _ h.1)).1,(ib (cheap_of_whole _ h.2)).1,by simp⟩,
        (aux h.1 h.2).1.trans (by dsimp [height]; omega)⟩
    · exact ⟨⟨(ia (cheap_of_whole _ h.1)).1,(ib (cheap_of_whole _ h.2)).1,by simp⟩,
        (aux h.1 h.2).2.trans (by dsimp [height]; omega)⟩
    all_goals contradiction

private def certify (f : ValueFunction n) (R : ℕ) : Kernel → Files → Prop
  | .assign _ _ x,m => cheap x=false → x.defined m ∧ RationalTape.ratSize (x.value m) ≤ R
  | .compare _ x y,m => x.defined m ∧ y.defined m
  | .fromReg _ j,m => ∃ N ≤ 2*(n+1), m.rat j 0=N
  | .seq p q,m => certify f R p m ∧ certify f R q (p.eval f m)
  | .branch p q,m => if m.flag then certify f R p m else certify f R q m
  | .range idx ri b p,m => ∀ i < b.val n,certify f R p (states (p.eval f) m idx ri (b.val n) i)
  | _,_ => True

private def automatic : Kernel → Bool
  | .assign _ _ x => cheap x
  | .compare _ x y => noDiv x && noDiv y
  | .fromReg .. => false
  | .seq p q | .branch p q => automatic p && automatic q
  | .range _ _ _ p => automatic p
  | _ => true

private theorem auto_cert (f : ValueFunction n) (R : ℕ) (p : Kernel) (hp : automatic p=true)
    (m : Files) : certify f R p m := by
  induction p generalizing m with
  | skip | tag | mask | flag | value => trivial
  | fromReg => contradiction
  | assign j a x => intro h; change cheap x=true at hp; simp_all
  | compare op x y => exact ⟨defined_of_noDiv _ _ (both_true hp).1,
      defined_of_noDiv _ _ (both_true hp).2⟩
  | seq p q ip iq => exact ⟨ip (both_true hp).1 _,iq (both_true hp).2 _⟩
  | branch p q ip iq =>
    cases h : m.flag <;> simp [certify,h] <;> first | exact ip (both_true hp).1 _ | exact iq (both_true hp).2 _
  | range idx ri b p ih => exact fun _ _ ↦ ih hp _

private def credit : Kernel → Power
  | .assign _ _ x => constP (height x)
  | .seq p q | .branch p q => (credit p).plus (credit q)
  | .range _ _ _ p => dimP.mul (credit p)
  | _ => constP 0

private theorem FitsCells.mono {m : Files} {H T : ℕ} (h : FitsCells H m) (l : H≤T) :
    FitsCells T m := fun j k ↦ (h j k).trans l

private theorem writes_mono (f : ValueFunction n) {H T : ℕ} (l : H≤T) (p : Kernel) (m : Files)
    (h : p.writesOK f H m) : p.writesOK f T m := by
  induction p generalizing m with
  | assign => exact ⟨h.1,h.2.trans l⟩
  | value => exact h.trans l
  | seq p q ip iq => exact ⟨ip _ h.1,iq _ h.2⟩
  | branch p q ip iq =>
    cases e : m.flag <;> simp only [Kernel.writesOK,e,Bool.false_eq_true,↓reduceIte] at h ⊢
    · exact iq _ h
    · exact ip _ h
  | range _ _ _ _ ih => exact fun i hi ↦ ih _ (h i hi)
  | _ => exact h

private theorem certified_writes (F : IntegralOracle n) {R : ℕ} (base : 3≤R)
    (natfit : ∀ i ≤ 2*(n+1), RationalTape.ratSize (i:ℚ) ≤ R) (valfit : ∀ A,RationalTape.ratSize (values F A) ≤ R)
    (p : Kernel) (pTy : typed p=true) (m : Files) (ints : IntCells m) (cert : certify (values F) R p m)
    (H : ℕ) (rh : R≤H) (fit : FitsCells H m) :
    p.writesOK (values F) (H+(credit p).eval n) m := by
  let f := values F
  have nf {T : ℕ} (h : R≤T) : ∀ i ≤ 2*(n+1),RationalTape.ratSize (i:ℚ) ≤ T := fun i hi ↦ (natfit i hi).trans h
  induction p generalizing m H with
  | assign j a x =>
    cases e : cheap x with
    | true => simpa [Kernel.writesOK,credit,constP,Power.eval] using cheap_bounded ints (base.trans rh) fit x e
    | false => exact ⟨(cert e).1,(cert e).2.trans (rh.trans (Nat.le_add_right ..))⟩
  | value => exact (valfit _).trans (rh.trans (Nat.le_add_right ..))
  | skip | compare | flag | fromReg | mask | tag => exact cert
  | seq p q ip iq =>
    obtain ⟨ta,tb⟩ := both_true pTy
    let P := (credit p).eval n
    let Q := (credit q).eval n
    have cap : P+Q≤(credit (.seq p q)).eval n := Power.add_le .. 
    have a := ip ta m ints cert.1 H rh fit
    have rh' : R≤H+P := rh.trans (Nat.le_add_right ..)
    have after := p.fit_result f (nf rh') m (FitsCells.mono fit (Nat.le_add_right ..)) a
    have b := iq tb _ (typed_result F p ta m ints) cert.2 (H+P) rh' after
    exact ⟨writes_mono _ (by omega : H+P≤H+(credit (.seq p q)).eval n) _ _ a,
      writes_mono _ (by omega : H+P+Q≤H+(credit (.seq p q)).eval n) _ _ b⟩
  | branch p q ip iq =>
    obtain ⟨ta,tb⟩ := both_true pTy
    have cap : (credit p).eval n+(credit q).eval n ≤ (credit (.branch p q)).eval n := Power.add_le ..
    cases z : m.flag <;> simp only [certify,Kernel.writesOK,z,Bool.false_eq_true,↓reduceIte] at cert ⊢
    · exact writes_mono _ (by omega) _ _ (iq tb m ints cert H rh fit)
    · exact writes_mono _ (by omega) _ _ (ip ta m ints cert H rh fit)
  | range idx ri b p ih =>
    let N := b.val n
    let P := (credit p).eval n
    let z := states (p.eval f) m idx ri N
    have bound : N*P ≤ (credit (.range idx ri b p)).eval n := by
      change N*P ≤ (dimP.mul (credit p)).eval n
      rw [← Power.mul_eq]; simpa [N,P,dimP,Power.eval] using Nat.mul_le_mul_right P (b.le n)
    have inv (i : ℕ) (hi : i ≤ N) : IntCells (z i) ∧ FitsCells (H+i*P) (z i) := by
      induction i with
      | zero => exact ⟨int_loop ints _ _ _ _,FitsCells.put (m:=m.setIdx idx 0 false)
          (FitsCells.mono fit (Nat.le_add_right ..)) (nf (rh.trans (Nat.le_add_right ..)) 0 (Nat.zero_le _))⟩
      | succ i ii =>
        have lt : i<N := hi
        obtain ⟨it,ft⟩ := ii lt.le
        have rh' : R≤H+i*P := rh.trans (Nat.le_add_right ..)
        have ok := ih pTy (z i) it (cert i lt) _ rh' ft
        have le : H+i*P+P = H+(i+1)*P := by ring
        have rh'' : R≤H+(i+1)*P := rh.trans (Nat.le_add_right ..)
        rw [le] at ok
        have last := p.fit_result f (nf rh'') _ (FitsCells.mono ft (by omega)) ok
        exact ⟨int_loop (typed_result F p pTy _ it) _ _ _ _,
          FitsCells.put (m:=(p.eval f (z i)).setIdx idx (i+1) false) last (nf rh'' _ (hi.trans (b.le n)))⟩
    intro i hi
    obtain ⟨it,ft⟩ := inv i hi.le
    have ok := ih pTy _ it (cert i hi) _ (rh.trans (Nat.le_add_right ..)) ft
    have mul := Nat.mul_le_mul_right P (show i+1≤N from hi)
    exact writes_mono _ (by rw [Nat.add_mul,one_mul] at mul; omega : H+i*P+P≤H+(credit (.range idx ri b p)).eval n) _ _ ok

private def unit (n K : ℕ) := 256*(n+(K+1).size+2)
private abbrev width (n K d : ℕ) := (unit n K)^d
private def FitsAt (n K d : ℕ) (x : ℚ) := RationalTape.ratSize x ≤ width n K d

private theorem unit_floor (n K : ℕ) : 32*(n+2) ≤ unit n K := by unfold unit; omega
private theorem width_pos (n K d : ℕ) : 1 ≤ width n K d := Nat.one_le_pow _ _ (by have := unit_floor n K; omega)
private theorem width_le (n K : ℕ) {d e : ℕ} (h : d≤e) : width n K d ≤ width n K e :=
  Nat.pow_le_pow_right (by have := unit_floor n K; omega) h

private theorem FitsAt.up {n K d e : ℕ} {x : ℚ} (hx : FitsAt n K d x) (h : d≤e) : FitsAt n K e x :=
  hx.trans (width_le n K h)

private theorem tiny_num (n K : ℕ) : FitsAt n K 1 0 ∧ FitsAt n K 1 1 ∧ FitsAt n K 1 (-1) := by
  have := unit_floor n K
  norm_num [FitsAt,RationalTape.ratSize,Nat.size_one] <;> omega

private theorem small_op {n K d : ℕ} {a b : ℚ} (ha : FitsAt n K d a) (hb : FitsAt n K d b)
    (op : RationalTape.FieldOp) (defi : op=.div → b≠0) : FitsAt n K (d+1) (op.value a b) := by
  have h := size_field a b op defi
  have u := unit_floor n K
  have u' : 16≤unit n K := by omega
  have pos := width_pos n K d
  change RationalTape.ratSize _ ≤ unit n K^(d+1)
  rw [pow_succ]
  exact h.trans (by have lo := Nat.mul_le_mul_left (width n K d) u'; change _ ≤ width n K d*unit n K; dsimp [FitsAt] at ha hb; omega)

private theorem FitsAt.add {n K d : ℕ} {a b : ℚ} (ha : FitsAt n K d a) (hb : FitsAt n K d b) :
    FitsAt n K (d+1) (a+b) := small_op ha hb .add (by simp)
private theorem FitsAt.sub {n K d : ℕ} {a b : ℚ} (ha : FitsAt n K d a) (hb : FitsAt n K d b) :
    FitsAt n K (d+1) (a-b) := small_op ha hb .sub (by simp)
private theorem FitsAt.mul {n K d : ℕ} {a b : ℚ} (ha : FitsAt n K d a) (hb : FitsAt n K d b) :
    FitsAt n K (d+1) (a*b) := small_op ha hb .mul (by simp)
private theorem FitsAt.div {n K d : ℕ} {a b : ℚ} (ha : FitsAt n K d a) (hb : FitsAt n K d b) (hn : b≠0) :
    FitsAt n K (d+1) (a/b) := small_op ha hb .div (fun _ ↦ hn)
private theorem FitsAt.neg {n K d : ℕ} {a : ℚ} (ha : FitsAt n K d a) : FitsAt n K d (-a) := by
  simpa [FitsAt,RationalTape.ratSize] using ha

private theorem sum_bits {ι : Type*} (S : Finset ι) (a : ι → ℚ) :
    RationalTape.ratSize (∑ i ∈ S,a i) ≤ max 2 (2*∑ i ∈ S,(RationalTape.ratSize (a i)+3)) := by
  classical
  let l := S.toList.map fun i ↦ (a i,(1:ℚ))
  have h := RationalTape.sizeBounds.2.2 l l (List.Sublist.refl _)
  simpa [l,RationalTape.sumProducts,List.map_map,Function.comp_def,Finset.sum_map_toList,
    show RationalTape.ratSize 1=3 by decide] using h

private theorem small_sum {ι : Type*} {n K d : ℕ} (S : Finset ι) (a : ι → ℚ)
    (hc : S.card ≤ 2*(n+1)) (h : ∀ i ∈ S,FitsAt n K d (a i)) :
    FitsAt n K (d+1) (∑ i ∈ S,a i) := by
  have pos := width_pos n K d
  have z := Finset.sum_le_sum (s:=S) (g:=fun _ ↦ width n K d+3) (fun i hi ↦ Nat.add_le_add_right (h i hi) 3)
  rw [Finset.sum_const,nsmul_eq_mul] at z
  apply (sum_bits S a).trans
  change max _ _ ≤ unit n K^(d+1)
  rw [pow_succ]
  have u := unit_floor n K
  have charge := Nat.mul_le_mul_right (width n K d) (show 8*S.card ≤ unit n K by omega)
  have extra := Nat.mul_le_mul_left (3*S.card) pos
  rw [mul_comm (width n K d)]
  apply max_le <;> nlinarith only [z,charge,extra,pos,u,Nat.mul_le_mul_right (unit n K) pos]

private theorem small_prefix {n K d N : ℕ} (a : Fin N → ℚ) (k : ℕ) (hn : N≤2*(n+1))
    (h : ∀ i,FitsAt n K d (a i)) : FitsAt n K (d+1) (prefixSum a k) := by
  apply small_sum _ _ _ (fun i _ ↦ h i)
  exact (Finset.card_le_univ _).trans (by simpa using hn)

private theorem size_self (k : ℕ) : k.size ≤ k := Nat.size_le.mpr (Nat.lt_two_pow_self)

private theorem init_bound (n K : ℕ) : initWidth (2*K) n ≤ unit n K ∧ initWidth K n ≤ unit n K := by
  have a := Nat.size_mul_le (2*(2*K+1)) (n+1)
  have b := Nat.size_mul_le 2 (2*K+1)
  have c := Nat.size_le_size (show 2*K+1≤2*(K+1) by omega)
  have d := Nat.size_mul_le 2 (K+1)
  have e := Nat.size_mul_le (2*(K+1)) (n+1)
  have u := size_self (n+1)
  have two : (2:ℕ).size=2 := rfl
  dsimp [initWidth,unit]; omega

private theorem minor_bound (n K : ℕ) : increment 54 K n ≤ width n K 2 := by
  have hn := size_self (n+2)
  have hK := (Nat.size_le_size (show K+2≤2*(K+1) by omega)).trans (Nat.size_mul_le ..)
  have two : (2:ℕ).size=2 := rfl
  unfold increment width; rw [pow_two]
  exact Nat.mul_le_mul (by unfold unit; omega) (by unfold unit; omega)

private theorem shifted_minor (n K : ℕ) : 2*increment 12 (2*K) n+4 ≤ width n K 3 := by
  have m := (shifted_inc n K).trans (minor_bound n K)
  have l : increment 12 (2*K) n ≤ increment 27 (2*K) n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have p := width_pos n K 2
  have u := unit_floor n K
  have lo := Nat.mul_le_mul_left (width n K 2) (show 6≤unit n K by omega)
  change _ ≤ width n K 2 * unit n K
  omega

private theorem checkpoint_den {F : IntegralOracle n} {K k : ℕ} (h : History F K k) (i : Fin (k+1)) :
    (h.D i).size ≤ width n K 8 := by
  have u := unit_floor n K
  have e := Nat.pow_le_pow_left (show 20*(n+1)≤unit n K by omega) 5
  have v : i.val ≤ width n K 5 := calc
    _ ≤ k := Nat.le_of_lt_succ i.isLt
    _ ≤ 20*(n+1)^5 := h.bound
    _ ≤ (20*(n+1))^5 := by rw [mul_pow]; gcongr <;> decide
    _ ≤ _ := e
  have g := Nat.mul_le_mul v (minor_bound n K)
  have prod : width n K 5*width n K 2 = width n K 7 := (pow_add _ 5 2).symm
  rw [prod] at g
  have one := width_pos n K 7
  have twice := Nat.mul_le_mul_left (width n K 7) (show 2≤unit n K by omega)
  have old := (h.den i).2
  change _ ≤ width n K 7*unit n K
  omega

private theorem weight_small {n K d : ℕ} {w : Mixture n} {D : ℕ} {g : ValueFunction n}
    (cw : ConvexWeights w) (den : CommonDenominator g w D) (sz : D.size ≤ width n K d) (o : Order n) :
    FitsAt n K (d+1) (w o) := by
  by_cases ho : o ∈ w.support
  · have le : w o ≤ 1 := cw.2 ▸ Finset.single_le_sum (fun i _ ↦ coeff_nonneg cw i) ho
    have hnum : (w o).num.natAbs ≤ (w o).den := by
      have a := Rat.num_le_denom_iff.mpr le
      have b := Rat.num_nonneg.mpr (coeff_nonneg cw o)
      have c := Int.natCast_natAbs (w o).num
      rw [abs_of_nonneg b] at c
      exact_mod_cast c.le.trans a
    have hden := Nat.size_le_size (Nat.le_of_dvd den.1 (den.2.1 o ho))
    have := Nat.size_le_size hnum
    have u := unit_floor n K
    have mul := Nat.mul_le_mul_left (width n K d) (show 3≤unit n K by omega)
    have pos := width_pos n K d
    change 1+_+_ ≤ width n K d*unit n K; omega
  · rw [Finsupp.notMem_support_iff.mp ho]; exact (tiny_num n K).1.up (by omega)

private theorem aug_small {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F) (o : Order n) (v : Fin (n+1)) :
    FitsAt n K 1 (augQ (shifted F) o v) := by
  have a := Nat.size_le_size (aug_bound (shifted_bound hf) o v)
  have b := (init_bound n K).1
  simp only [FitsAt,RationalTape.ratSize,augQ,Rat.num_intCast,Rat.den_intCast,Nat.size_one,pow_one]
  unfold initWidth at b; omega

private theorem greedy_small {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F) (o : Order n) (v : Fin n) :
    FitsAt n K 1 (greedy (normalize (values F)) o v) := by rw [← values_shifted,← augQ_succ]; exact aug_small hf o _

private theorem kappa_minor {F : IntegralOracle n} {K : ℕ} (hF : LinearlyBounded K F)
    (hg : Submodular (normalize (values F))) {o : Order n} {s t : Fin n} (hst : o s<o t)
    {κ : Fin n→ℚ} (sol : SolvesRows (normalize (values F)) o s t κ)
    (v : Fin n) (hv : v∈interval o s t) : FitsAt n K 3 (κ v) := by
  rw [← values_shifted] at hg sol
  obtain ⟨d,z,hd,ds,zs,eq⟩ := exchange_minors (shifted_bound hF) hst (movedOrder o s t) κ
    (fun u hu ↦ (moved_props hg u hu).2.2.2) (fun u hu ↦ (sol u hu).1) (fun u hu ↦ (sol u hu).2.2)
  let j : ↥(interval o s t) := ⟨v,hv⟩
  have hn : (d:ℚ)≠0 := Int.cast_ne_zero.mpr hd
  have zsize := zs j
  have e : κ v=(z j:ℚ)/(d:ℚ) := (eq_div_iff hn).mpr (eq j).symm
  rw [e]
  apply (RationalTape.ratSize_div _ _ hn).trans
  apply le_trans _ (shifted_minor n K)
  simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast,Nat.size_one]; omega

private theorem point_small {F : IntegralOracle n} {K : ℕ} {w : Mixture n} (hf : LinearlyBounded K F)
    (wt : ∀ o,FitsAt n K 9 (w o)) (card : w.support.card≤n+1) (v : Fin n) :
    FitsAt n K 11 (point (normalize (values F)) w v) := by
  apply small_sum _ _ (by omega : w.support.card≤2*(n+1))
  intro o _
  exact (wt o).mul ((greedy_small hf o v).up (by decide))

private def radius (n K : ℕ) := width n K 40

private abbrev Ready (f : ValueFunction n) (K : ℕ) (p : Kernel) (m : Files) := certify f (radius n K) p m

private theorem FitsAt.allow {n K d : ℕ} {x : ℚ} (h : FitsAt n K d x) (hd : d≤40) :
    RationalTape.ratSize x ≤ radius n K := h.up hd

private theorem cert_if (f : ValueFunction n) (R : ℕ) (m : Files) (op : RationalTape.Test) (x y : Expr) (p q : Kernel)
    (hx : noDiv x=true) (hy : noDiv y=true) :
    certify f R (iteK op x y p q) m ↔
      (if op.value (x.value m) (y.value m) then certify f R p (packFlag m true)
       else certify f R q (packFlag m false)) := by
  cases z : op.value (x.value m) (y.value m) <;>
    simp [iteK,certify,Kernel.eval,packFlag,z,defined_of_noDiv m x hx,defined_of_noDiv m y hy]

private theorem cert_when (f : ValueFunction n) (R : ℕ) (m : Files) (op : RationalTape.Test) (x y : Expr) (p : Kernel)
    (hx : noDiv x=true) (hy : noDiv y=true)
    (yes : op.value (x.value m) (y.value m)=true → certify f R p (packFlag m true)) :
    certify f R (whenK op x y p) m := by
  rw [whenK,cert_if _ _ _ _ _ _ _ _ hx hy]
  split
  · exact yes ‹_›
  · trivial

private theorem cert_notEq (f : ValueFunction n) (R : ℕ) (m : Files) (x y : Expr) (p : Kernel)
    (hx : noDiv x=true) (hy : noDiv y=true)
    (yes : x.value m≠y.value m → certify f R p (packFlag m false)) :
    certify f R (unlessEq x y p) m := by
  rw [unlessEq,cert_if _ _ _ _ _ _ _ _ hx hy]
  split
  · trivial
  · rename_i h; exact yes (by simpa [RationalTape.Test.value] using h)

private theorem assigned (f : ValueFunction n) (m : Files) (j : ℕ) (a : Address) (x : Expr) (H : ℕ)
    (hd : x.defined m) (h : RationalTape.ratSize ((put j a x).eval f m |>.rat j (a.val m.ctrl)) ≤ H) :
    certify f H (put j a x) m := by
  exact fun _ ↦ ⟨hd,by simpa [put,Kernel.eval,packFlag] using h⟩

private inductive Guarded (j : ℕ) (a : Address) : Kernel → Prop where
  | skip : Guarded j a .skip
  | write (x : Expr) (hx : noDiv x=true) : Guarded j a (put j a x)
  | test {p q : Kernel} (op : RationalTape.Test) (x y : Expr) (hx : noDiv x=true) (hy : noDiv y=true)
      (yes : Guarded j a p) (no : Guarded j a q) : Guarded j a (iteK op x y p q)

private theorem Guarded.check {j : ℕ} {a : Address} {p : Kernel} (g : Guarded j a p)
    (f : ValueFunction n) (m : Files) (H : ℕ)
    (h : RationalTape.ratSize ((p.eval f m).rat j (a.val m.ctrl)) ≤ H) :
    certify f H p m := by
  induction g generalizing m with
  | skip => trivial
  | write x hx => exact assigned f m j a x H (defined_of_noDiv _ _ hx) h
  | test op x y hx hy ys ns iy ineg =>
    rw [cert_if _ _ _ _ _ _ _ _ hx hy]
    rw [eval_if] at h
    cases e : op.value (x.value m) (y.value m) <;>
      simp only [e,show ∀ (m : Files) b,(packFlag m b).flag=b from fun _ _ ↦ rfl,
        Bool.false_eq_true,ite_false,ite_true] at h ⊢
    · exact ineg _ h
    · exact iy _ h

private theorem next_cell (f : ValueFunction n) (j : ℕ) (b : Extent) (p : Kernel) (m : Files)
    (k file pos : ℕ) (h : file≠120+j) :
    (p.eval f (scan f j b p m k)).rat file pos=(scan f j b p m (k+1)).rat file pos :=
  (congrFun (loop_r h _ _) pos).symm

private theorem once_cell (f : ValueFunction n) (j : ℕ) (b : Extent) (p : Kernel) (m : Files)
    (k : Fin (b.val n)) (file pos : ℕ) (hf : file≠120+j)
    (others : ∀ i < b.val n, i≠k.val → let z := scan f j b p m i
      ; (p.eval f z).rat file pos=z.rat file pos) :
    (p.eval f (scan f j b p m k.val)).rat file pos=((each j b p).eval f m).rat file pos := by
  let val := (p.eval f (scan f j b p m k.val)).rat file pos
  have r := file_scan (f:=f) j b p m file pos hf (·=k.val) val (fun i hi ↦ by
    dsimp only
    by_cases e : i=k.val
    · subst i; rw [if_pos rfl]
    · rw [if_neg e]; exact others i hi e)
  rw [r,if_pos ⟨_,k.isLt,rfl⟩]

private theorem check_array (f : ValueFunction n) (H : ℕ) (j : ℕ) (b : Extent) (m : Files)
    (file : ℕ) (a : Address) (x : Expr) (hf : file≠120+j)
    (key : Fin (b.val n)→ℕ) (inj : Function.Injective key)
    (addr : ∀ i : Fin (b.val n),let z := scan f j b (put file a x) m i.val; a.val z.ctrl=key i)
    (hd : ∀ i : Fin (b.val n),x.defined (scan f j b (put file a x) m i.val))
    (bound : ∀ i : Fin (b.val n),RationalTape.ratSize (((each j b (put file a x)).eval f m).rat file (key i)) ≤ H) :
    certify f H (each j b (put file a x)) m := by
  intro k hk
  let i : Fin (b.val n) := ⟨k,hk⟩
  let p := put file a x
  let z := scan f j b p m k
  apply assigned f z file a x H (hd i)
  have eq : a.val z.ctrl=key i := addr i
  rw [eq,once_cell f j b p m i file (key i) hf]
  · exact bound i
  · intro l hl other
    let v : Fin (b.val n) := ⟨l,hl⟩
    have ne : key i≠key v := fun e ↦ other (congrArg Fin.val (inj e.symm))
    dsimp only
    let y := scan f j b (put file a x) m l
    have av : a.val y.ctrl=key v := addr v
    change (y.put file (a.val y.ctrl) (x.value y)).rat file (key i)=y.rat file (key i)
    rw [put_at,av,if_neg ne]

private theorem predecessor_cert {g : ValueFunction n} {w : Mixture n} (f : ValueFunction n) (R : ℕ)
    (m : Files) (live : Live g w m) (c : Chosen g w (predecessors.eval f m)) (small : w.support.card≤n+1) :
    certify f R predecessors m := by
  let a := predScan.eval f m
  have sr : a.rat 16 0=c.s.val := (congrFun (keepR f orderScan a 16 (by decide)) 0).symm.trans c.sReg
  have lim : ∀ i : Fin n,i.val≤2*(n+1) := fun i ↦ by have := i.isLt; omega
  refine ⟨⟨⟨live.t.val,lim _,live.treg⟩, auto_cert _ _ (set 16 negOne) (by decide) _,
    auto_cert _ _ (each 1 .vertices predCell) (by decide) _,⟨c.s.val,lim _,sr⟩,trivial⟩,?_⟩
  let z := orderScan.eval f a
  have rb : z.index 9 < w.support.card := c.rowBound
  exact ⟨auto_cert _ _ (set 17 negOne) (by decide) _,auto_cert _ _ (set 18 zero) (by decide) _,
    auto_cert _ _ (each 3 .vertices orderCell) (by decide) _,⟨z.index 9,by omega,c.oReg⟩,trivial⟩

private theorem back_add_small {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    {o : Order n} {s t : Fin n} {κ : Fin n→ℚ}
    (ks : ∀ u∈interval o s t,FitsAt n K 3 (κ u)) (v u : Fin n) :
    FitsAt n K 4 (backAdd (normalize (values F)) o s t v κ u) := by
  unfold backAdd
  split
  · rename_i h
    exact ((ks u h.1).mul (((greedy_small hf _ _).sub (greedy_small hf _ _)).up (by decide))).neg
  · exact (tiny_num n K).1.up (by decide)

private theorem cert_back_row {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    {o : Order n} {s t : Fin n} (f : ValueFunction n) (m : Files) {κ : Fin n→ℚ}
    (sol : SolvesRows (normalize (values F)) o s t κ) (ks : ∀ u∈interval o s t,FitsAt n K 3 (κ u))
    (v : Fin n) (inI : v∈interval o s t) (view : View n o s t m) (diff : Diffs (normalize (values F)) o s t m)
    (hv : m.index 2=v.val) (ri : m.rat 122 0=v.val) (ready : ∀ u∈interval o s t, o v<o u → m.rat 24 u.val=κ u) :
    Ready f K backRow m := by
  let a := backStart.eval f m
  let loop := each 1 .vertices backTerm
  let b := loop.eval f a
  have fa : Frame backStart m a := Kernel.frame ..
  have fb : Frame loop a b := Kernel.frame ..
  have va := view.frame fa (by unfold KeepsView; decide)
  have da := diff.frame fa (by decide)
  have ix' : a.index 2=v.val := (fa.idx _ (by decide)).trans hv
  have bx : b.index 2=v.val := (fb.idx _ (by decide)).trans ix'
  have db := da.frame fb (by decide)
  have vb := va.frame fb (by unfold KeepsView; decide)
  have diag : (changeAt (ix 2) (ix 2)).value b≠0 := by
    simp only [changeAt,data,Expr.value,grid_val,nr,ix_val,bx,vb.dim,db v v]
    exact (sol v inI).1.ne'
  have guarded : Guarded 31 .zero backTerm := by
    unfold backTerm onInterval whenK set
    repeat' first | apply Guarded.test <;> try decide | apply Guarded.write _ (by decide) | exact Guarded.skip
  have sums (k : ℕ) (hk : k≤n) : FitsAt n K 6 ((scan f 1 .vertices backTerm a k).rat 31 0) := by
    rw [back_prefix f a κ v va da ix' (fun u hu hl ↦ (congrFun (fa.rat 24 (by decide)) _).trans (ready u hu hl)) k hk,
      show a.rat 31 0=rowRhs t v from back_start f m t v ri view.tnum]
    have rhs : FitsAt n K 1 (rowRhs t v) := by unfold rowRhs; split <;> first | exact (tiny_num n K).2.1 | exact (tiny_num n K).1
    exact (rhs.up (by decide)).add (small_prefix _ _ (by omega) (back_add_small hf ks v))
  refine ⟨auto_cert _ _ backStart (by decide) _,?_,?_,trivial⟩
  · intro i hi
    apply guarded.check
    change RationalTape.ratSize ((backTerm.eval f (scan f 1 .vertices backTerm a i)).rat 31 0) ≤ _
    rw [next_cell f 1 .vertices backTerm a i 31 0 (by decide)]
    exact (sums (i+1) hi).allow (by decide)
  · apply assigned f b 24 (ix 2) (reg 31 / changeAt (ix 2) (ix 2)) _ ⟨trivial,trivial,fun _ ↦ diag⟩
    change RationalTape.ratSize ((backRow.eval f m).rat 24 ((ix 2).val b.ctrl)) ≤ _
    rw [ix_val,bx,back_row f m sol v inI view diff hv ri ready,Function.update_self]
    exact (ks v inI).allow (by decide)

private theorem cert_interval (f : ValueFunction n) (R : ℕ) (m : Files) {o : Order n} {s t : Fin n}
    (v : Fin n) (view : View n o s t m) (j : ℕ) (hj : m.index j=v.val) (p : Kernel)
    (yes : v∈interval o s t → certify f R p (packFlag m true)) :
    certify f R (onInterval (ix j) p) m := by
  apply cert_when _ _ _ _ _ _ _ rfl rfl
  intro a
  apply cert_when _ _ _ _ _ _ _ rfl rfl
  intro b
  apply yes
  apply interval_mem.mpr
  constructor
  · simpa [oldRank,rank,data,Expr.value,grid_val,nr,ix_val,view.dim,hj,view.src,view.ranks,RationalTape.Test.value] using a
  · simpa [oldRank,rank,data,Expr.value,grid_val,nr,ix_val,packFlag,view.dim,hj,view.dst,view.ranks,RationalTape.Test.value] using b

private theorem cert_back {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    {o : Order n} {s t : Fin n} (f : ValueFunction n) (m : Files) {κ : Fin n→ℚ}
    (sol : SolvesRows (normalize (values F)) o s t κ) (ks : ∀ u∈interval o s t,FitsAt n K 3 (κ u))
    (view : View n o s t m) (diff : Diffs (normalize (values F)) o s t m)
    (zeroK : ∀ v : Fin n,m.rat 24 v.val=0) :
    Ready f K (each 4 .vertices backRound) m := by
  intro k hk i hi
  let a := scan f 4 .vertices backRound m k
  let z := scan f 2 .vertices backVisit a i
  let v : Fin n := ⟨i,hi⟩
  have fa := scan_frame f 4 .vertices backRound m k
  have fz := scan_frame f 2 .vertices backVisit a i
  have va := view.frame fa (by unfold KeepsView; decide)
  have vz := va.frame fz (by unfold KeepsView; decide)
  have da := diff.frame fa (by decide)
  have dz := da.frame fz (by decide)
  have rank : a.rat 124 0=k := (scan_control ..).2
  have rz : z.rat 124 0=k := (congrFun (fz.rat 124 (by decide)) _).trans rank
  have info := back_round f a sol k va da rank (back_prefix_ranks f m sol view diff zeroK k hk.le) i hi.le
  have id : z.index 2=v.val := (scan_control ..).1
  have ri : z.rat 122 0=v.val := (scan_control ..).2
  apply cert_interval f _ z v vz 2 id
  intro hv
  apply cert_when _ _ _ _ _ _ _ (by decide) (by decide)
  intro eq
  have vzdim : z.index 0=n := vz.dim
  have vzrank : z.rat 3 (z.index 9*n+v.val)=((o v).val:ℚ) := vz.ranks v
  have vznum : z.rat 5 0=n := vz.dnum
  have cmp : ((o v).val:ℚ)=(n:ℚ)-1-k := by
    simpa [oldRank,Caller.rank,data,Expr.value,grid_val,nr,ix_val,packFlag,vzdim,id,vzrank,reg,idx,one,Address.val,
      RationalTape.Literal.value,RationalTape.Test.value,rz,vznum] using eq
  have hit : n=k+1+(o v).val := by exact_mod_cast (show (n:ℚ)=(k:ℚ)+1+(o v).val by linarith)
  apply cert_back_row hf f (packFlag z true) sol ks v hv (view_flag vz _) dz id ri
  intro u hu later
  have big : (o v).val < (o u).val := later
  exact (info u).trans (if_pos ⟨hu,.inl (by omega)⟩)

private theorem restricted_small {n K : ℕ} {o : Order n} {s t : Fin n} {κ : Fin n→ℚ}
    (hs : ∀ u∈interval o s t,FitsAt n K 3 (κ u)) (v : Fin n) : FitsAt n K 3 (restrictedK o s t κ v) := by
  unfold restrictedK; split
  · exact hs _ ‹_›
  · exact (tiny_num n K).1.up (by decide)

private theorem total_small {n K : ℕ} {o : Order n} {s t : Fin n} {κ : Fin n→ℚ}
    (hs : ∀ u∈interval o s t,FitsAt n K 3 (κ u)) : FitsAt n K 4 (totalK o s t κ) := by
  apply small_sum _ _ _ hs
  have h : (interval o s t).card≤n := by simpa using (interval o s t).card_le_univ
  omega

private def ExSmall (K : ℕ) (e : Exchange n) :=
  FitsAt n K 5 e.delta ∧ ∀ v,FitsAt n K 6 (e.share v)

private theorem positive_small {n K : ℕ} {o : Order n} {s t : Fin n} {κ : Fin n→ℚ}
    (hs : ∀ u∈interval o s t,FitsAt n K 3 (κ u)) (pos : 0<totalK o s t κ) :
    ExSmall K (positiveEx o s t κ) := by
  have d : FitsAt n K 5 (1/totalK o s t κ) := ((tiny_num n K).2.1.up (by decide)).div (total_small hs) pos.ne'
  exact ⟨d,fun v ↦ d.mul ((restricted_small hs v).up (by decide))⟩

private theorem cert_positive {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    {o : Order n} {s t : Fin n} (f : ValueFunction n) (m : Files) {κ : Fin n→ℚ}
    (sol : SolvesRows (normalize (values F)) o s t κ) (ks : ∀ u∈interval o s t,FitsAt n K 3 (κ u))
    (view : View n o s t m) (diff : Diffs (normalize (values F)) o s t m)
    (zeroK : ∀ v : Fin n,m.rat 24 v.val=0) (hst : o s<o t) :
    Ready f K positiveSolve m := by
  let p := each 4 .vertices backRound
  let a := p.eval f m
  let b := (set 31 zero).eval f a
  let c := (each 2 .vertices sumKappa).eval f b
  let d := (set 29 (one / reg 31)).eval f c
  have key (v : Fin n) : b.rat 24 v.val=restrictedK o s t κ v :=
    (congrFun (keepR f (set 31 zero) a 24 (by decide)) v.val).trans (back_result f m sol view diff zeroK v)
  have start : b.rat 31 0=0 := by simp [b,set,Kernel.eval,zero,Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put]
  have sums (k : ℕ) (hk : k≤n) := (kappa_sum f b _ key k hk).trans (by rw [start,zero_add])
  have total : c.rat 31 0=totalK o s t κ := (sums n le_rfl).trans (by rw [prefix_full,sum_restricted])
  have pos := total_pos hst sol
  have small := positive_small ks pos
  have sols := pos_solved f m sol view diff zeroK
  refine ⟨cert_back hf f m sol ks view diff zeroK,auto_cert _ _ (set 31 zero) (by decide) _,?_,?_,?_,trivial⟩
  · intro i hi
    apply (Guarded.write (j:=31) (a:=.zero) (reg 31+kappa (ix 2)) (by decide)).check
    change RationalTape.ratSize ((sumKappa.eval f (scan f 2 .vertices sumKappa b i)).rat 31 0) ≤ _
    rw [next_cell f 2 .vertices sumKappa b i 31 0 (by decide),sums _ hi]
    exact (small_prefix _ _ (by omega) (restricted_small ks)).allow (by decide)
  · refine assigned f c 29 .zero (one / reg 31) _ ⟨trivial,trivial,fun _ ↦ ?_⟩ ?_
    · change c.rat 31 0≠0; rw [total]; exact pos.ne'
    · change RationalTape.ratSize (d.rat 29 0) ≤ _
      have eq : d.rat 29 0=1/totalK o s t κ := by simp [d,set,one,reg,Kernel.eval,Expr.value,Address.val,RationalTape.Literal.value,packFlag,Files.put,total]
      rw [eq]; exact small.1.allow (by decide)
  · apply check_array f _ 2 .vertices d 25 (ix 2) _ (by decide) (fun i ↦ i.val) Fin.val_injective
    · intro i; dsimp only; rw [ix_val]; exact (scan_control ..).1
    · intro i; exact defined_of_noDiv _ _ (by decide)
    · intro i; change RationalTape.ratSize ((positiveSolve.eval f m).rat 25 i.val) ≤ _
      rw [sols.2 i]; exact (small.2 i).allow (by decide)

private def ShareSizes (n K : ℕ) (m : Files) :=
  FitsAt n K 5 (m.rat 29 0) ∧ ∀ v : Fin n,FitsAt n K 6 (m.rat 25 v.val)

private theorem written_shares {n K : ℕ} {e : Exchange n} {m : Files}
    (h : Solved e m) (s : ExSmall K e) : ShareSizes n K m := by
  refine ⟨h.1 ▸ s.1,fun v ↦ h.2 v ▸ s.2 v⟩

private theorem cert_solve {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    (hs : Submodular (normalize (values F))) {o : Order n} {s t : Fin n} (f : ValueFunction n) (m : Files)
    (view : View n o s t m) (hst : o s<o t) (diff : Diffs (normalize (values F)) o s t m)
    (both : ∀ v : Fin n,m.rat 24 v.val=0 ∧ m.rat 25 v.val=0)
    (row : m.rat 28 0=optId (latest (ZeroAt (normalize (values F)) o s t) n)) :
    Ready f K solve m ∧ ShareSizes n K (solve.eval f m) := by
  classical
  let g := normalize (values F)
  have spec := latest_spec (ZeroAt g o s t) n
  change m.rat 28 0=optId (latest (ZeroAt g o s t) n) at row
  change certify f _ (iteK .le zero (reg 28) zeroSolve positiveSolve) m ∧ _
  rw [cert_if _ _ _ _ _ _ _ _ (by decide) (by decide)]
  cases e : latest (ZeroAt g o s t) n with
  | none =>
    rw [e] at row spec
    have no (v : Fin n) (hv : v∈interval o s t) : 0<movedDiff g o s t v v :=
      (moved_props hs v hv).2.1.lt_of_ne fun he ↦ spec v.val v.isLt ⟨v,rfl,hv,he.symm⟩
    obtain ⟨κ,hκ⟩ := triangular_solve o t (movedDiff g o s t) (interval o s t) no
      (fun v hv ↦ (moved_props hs v hv).2.2.1)
    have sol : SolvesRows g o s t κ := fun v hv ↦ ⟨no v hv,hκ v hv⟩
    have ks := kappa_minor hf hs hst sol
    have flag : RationalTape.Test.le.value (zero.value m) ((reg 28).value m)=false := by
      norm_num [reg,zero,Expr.value,Address.val,RationalTape.Test.value,RationalTape.Literal.value,row,optId]
    have eq : solve.eval f m=positiveSolve.eval f (packFlag m false) := by
      rw [solve,eval_if]; simp [flag,packFlag]
    rw [flag,eq]
    exact ⟨cert_positive hf f _ sol ks (view_flag view false) diff (fun v ↦ (both v).1) hst,
      written_shares (pos_solved f _ sol (view_flag view false) diff (fun v ↦ (both v).1)) (positive_small ks (total_pos hst sol))⟩
  | some i =>
    rw [e] at row spec
    obtain ⟨v,vi,hv,hz⟩ := spec.2.1
    have id : m.rat 28 0=v.val := by simpa only [optId,vi] using row
    have flag : RationalTape.Test.le.value (zero.value m) ((reg 28).value m)=true := by
      simp [reg,zero,Expr.value,Address.val,RationalTape.Test.value,RationalTape.Literal.value,id]
    have eq : solve.eval f m=zeroSolve.eval f (packFlag m true) := by rw [solve,eval_if]; simp [flag,packFlag]
    rw [flag,eq]
    refine ⟨auto_cert _ _ zeroSolve (by decide) _,written_shares
      (zero_solved f (packFlag m true) o s t v id (fun u ↦ (both u).2)) ?_⟩
    refine ⟨(tiny_num n K).1.up (by decide),?_⟩
    intro u; change FitsAt _ _ _ (if u=v then 1 else 0)
    split <;> first | exact (tiny_num n K).1.up (by decide) | exact (tiny_num n K).2.1.up (by decide)

private theorem cert_choose {g : ValueFunction n} {w : Mixture n} {e : Exchange n} {o : Order n} {s t : Fin n}
    (f : ValueFunction n) (m : Files) (K : ℕ) (view : View n o s t m) (sol : Solved e m)
    (hw : m.rat 2 (m.index 9)=w o) (pt : m.rat 4 t.val=point g w t) (sh : ShareSizes n K m)
    (wo : FitsAt n K 9 (w o)) (px : FitsAt n K 11 (point g w t)) :
    Ready f K chooseMass m ∧ FitsAt n K 12 ((chooseMass.eval f m).rat 30 0) := by
  have ds : FitsAt n K 5 e.delta := sol.1 ▸ sh.1
  have ratio (hn : e.delta≠0) : FitsAt n K 12 (-point g w t/e.delta) :=
    px.neg.div (ds.up (by decide)) hn
  constructor
  · let pre := set 30 (data 2 (ix 9))
    let a := pre.eval f m
    have da : a.rat 29 0=e.delta := (congrFun (keepR f pre m _ (by decide)) _).trans sol.1
    have id : a.index 8=t.val := (keepI f pre m _ (by decide)).trans view.dst
    have val : a.rat 4 t.val=point g w t := (congrFun (keepR f pre m _ (by decide)) _).trans pt
    refine ⟨auto_cert _ _ pre (by decide) _,?_,trivial⟩
    apply cert_notEq _ _ a _ _ _ (by decide) (by decide)
    intro nz
    have ne : e.delta≠0 := by simpa [reg,zero,Expr.value,Address.val,da,RationalTape.Literal.value] using nz
    refine ⟨?_,auto_cert _ _ (whenK .lt (reg 31) (reg 30) (set 30 (reg 31))) (by decide) _,trivial⟩
    intro _
    refine ⟨⟨defined_of_noDiv _ _ (by decide),trivial,fun _ ↦ ?_⟩,?_⟩
    · change a.rat 29 0≠0; exact da ▸ ne
    · simp only [div_expr,sub_expr,zero,coord,data,reg,Expr.value,RationalTape.Literal.value,Address.val,ix_val,packFlag,
        da,id,val,zero_sub]
      exact (ratio ne).allow (by decide)
  · rw [chosen_mass f m view sol hw pt]
    unfold moveMass; split
    · exact wo.up (by decide)
    · rename_i hn
      by_cases lt : w o≤ -point g w t/e.delta
      · rw [min_eq_left lt]; exact wo.up (by decide)
      · rw [min_eq_right (le_of_not_ge lt)]; exact ratio hn

private theorem cert_mass (f : ValueFunction n) (m : Files) (K : ℕ) (sh : ShareSizes n K m)
    (wo : FitsAt n K 9 (m.rat 2 (m.index 9))) (ma : FitsAt n K 12 (m.rat 30 0))
    (old : ∀ h : Labels n,FitsAt n K 9 (m.rat 23 h.val)) :
    Ready f K writeMass m ∧ ∀ h : Labels n,FitsAt n K 13 ((writeMass.eval f m).rat 23 h.val) := by
  have left := (wo.up (show 9≤12 by decide)).sub ma
  have full (h : Labels n) : FitsAt n K 13 ((writeMass.eval f m).rat 23 h.val) := by
    rw [mass_writes]
    split
    · rename_i hit
      obtain ⟨i,hi,eq⟩ := hit
      rw [show h.val/2=i by omega]
      exact ma.mul ((sh.2 ⟨i,hi⟩).up (by decide))
    · split
      · exact left
      · exact (old h).up (by decide)
  refine ⟨⟨?_,?_,trivial⟩,full⟩
  · intro _
    exact ⟨defined_of_noDiv _ _ (by decide),by simpa only [sub_expr,reg,data,Expr.value,Address.val,ix_val] using left.allow (by decide)⟩
  · let pre := put 23 (twice (ix 9)) (data 2 (ix 9)-reg 30)
    let a := pre.eval f m
    let key (i : Fin n) := i.val+i.val+1
    apply check_array f _ 2 .vertices a 23 (oddRow (ix 2)) _ (by decide) key
      (fun i j h ↦ Fin.ext (by dsimp [key] at h; omega))
    · intro i; let z := scan f 2 .vertices oddMass a i.val
      have hi : z.index 2=i.val := (scan_control ..).1
      change (oddRow (ix 2)).val z.ctrl=key i
      simp only [oddRow,twice,Address.val,ix_val,key,hi]
    · intro i; exact defined_of_noDiv _ _ (by decide)
    · intro i
      let h : Labels n := ⟨key i,by have lt : i.val<n := i.isLt; dsimp [key]; omega⟩
      exact (full h).allow (by decide)

private theorem batch_weights_small {g : ValueFunction n} {w : Mixture n} {o : Order n} {s t : Fin n}
    {m : Files} {K : ℕ} (p : Batch g w m s t o) (wt : ∀ u,FitsAt n K 9 (w u)) (h : Labels n) :
    FitsAt n K 9 (m.rat 23 h.val) := by
  obtain ⟨i,e⟩ := (lanes (n+1)).surjective h
  cases i with
  | inl i =>
    change evenId i=h at e; subst h
    change FitsAt _ _ _ (m.rat 23 (i.val+i.val))
    rw [p.leftWeight _ i.isLt]; split
    · exact wt _
    · exact (tiny_num n K).1.up (by decide)
  | inr i =>
    change oddId i=h at e; subst h
    change FitsAt _ _ _ (m.rat 23 (i.val+i.val+1))
    rw [p.rightWeight _ i.isLt]; exact (tiny_num n K).1.up (by decide)

private def ExchangeSizes (n K : ℕ) (m : Files) := FitsAt n K 5 (m.rat 29 0) ∧ FitsAt n K 12 (m.rat 30 0) ∧
  ∀ h : Labels n,FitsAt n K 13 (m.rat 23 h.val)

private theorem cert_exchange {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    {w : Mixture n} {o : Order n} {s t : Fin n} (m : Files)
    (p : Prepared (shifted F) (normalize (values F)) w o s t m)
    (hs : Submodular (normalize (values F))) (hst : o s<o t)
    (cm : ColMatch (normalize (values F)) o s t m) (wt : ∀ u,FitsAt n K 9 (w u))
    (pt : FitsAt n K 11 (point (normalize (values F)) w t)) :
    Ready (values F) K exchange m ∧ ExchangeSizes n K (exchange.eval (values F) m) := by
  let f := values F
  let a := differences.eval f m
  let b := solve.eval f a
  let c := chooseMass.eval f b
  let z := writeMass.eval f c
  have fa : Frame differences m a := differences.frame f m
  have fb : Frame solve a b := solve.frame f a
  have fc : Frame chooseMass b c := chooseMass.frame f b
  have fz : Frame writeMass c z := writeMass.frame f c
  have pa := p.frame fa (by unfold KeepsPrepared KeepsView; decide)
  have pb := pa.frame fb (by unfold KeepsPrepared KeepsView; decide)
  have pc := pb.frame fc (by unfold KeepsPrepared KeepsView; decide)
  obtain ⟨df,zeros,which⟩ := diffs_result f m p.view cm
  obtain ⟨cs,sh⟩ := cert_solve hf hs f a pa.view hst df zeros which
  obtain ⟨e⟩ := solve_result hs f a pa.view hst df zeros which
  obtain ⟨cc,sz⟩ := cert_choose f b K pb.view e.tapes pb.wt (pb.pt t) sh (wt o) pt
  have sc : ShareSizes n K c := ⟨by rw [fc.rat 29 (by decide)]; exact sh.1,
    fun v ↦ by rw [fc.rat 25 (by decide)]; exact sh.2 v⟩
  have woo : FitsAt n K 9 (c.rat 2 (c.index 9)) := pc.wt ▸ wt o
  obtain ⟨cz,weights⟩ := cert_mass f c K sc woo sz (batch_weights_small pc.batch wt)
  exact ⟨⟨auto_cert _ _ differences (by decide) _,cs,cc,cz,trivial⟩,
    ⟨by change FitsAt _ _ _ (z.rat 29 0); rw [fz.rat 29 (by decide)]; exact sc.1,
     by change FitsAt _ _ _ (z.rat 30 0); rw [fz.rat 30 (by decide)]; exact sz,weights⟩⟩

private def TableSizes (K : ℕ) (b : Tableau n) :=
  (∀ i j,FitsAt n K 3 (b.inv i j)) ∧ ∀ i,FitsAt n K 17 (b.weight i)

private theorem small_matVec {K d : ℕ} {a : Matrix (Slots n) (Slots n) ℚ} {x : Slots n→ℚ}
    (ha : ∀ i j,FitsAt n K d (a i j)) (hx : ∀ i,FitsAt n K d (x i)) (i : Slots n) :
    FitsAt n K (d+2) ((a *ᵥ x) i) := by
  apply small_sum Finset.univ (fun j ↦ a i j*x j) (by simp)
  exact fun j _ ↦ (ha i j).mul (hx j)

private theorem prefix_sizes {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    (orders : Labels n→Order n) (γ : Labels n→ℚ) (sz : ∀ h,FitsAt n K 13 (γ h))
    {k : ℕ} {m : Files} (v : ValidTable (fun h ↦ augQ (shifted F) (orders h)) γ k m) :
    TableSizes K v.basis := by
  let A (h : Labels n) := augQ (shifted F) (orders h)
  let Z (h : Labels n) := aug (shifted F) (orders h)
  have rep : Reduction.Represents (fun h i ↦ (Z h i:ℚ)) (partialPoint A γ k) v.basis := v.rep
  have bound (h : Labels n) (i : Slots n) : (Z h i).natAbs≤(n+1)*(2*(2*K+1)*(n+1))^2 := by
    apply (aug_bound (shifted_bound hf) (orders h) i).trans
    let M := 2*(2*K+1)*(n+1)
    have hp : 1≤M := Nat.succ_le_of_lt (by dsimp [M]; positivity)
    change M≤(n+1)*M^2
    exact (by simpa using Nat.mul_le_mul_left M hp : M≤M*M).trans
      (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega))
  have inv (i j) : FitsAt n K 3 (v.basis.inv i j) :=
    (Reduction.inv_size (by simp : Fintype.card (Slots n) ≤ n+1) bound rep i j).trans (shifted_minor n K)
  have hpoint (i : Slots n) : FitsAt n K 15 (partialPoint A γ k i) := by
    apply small_prefix _ _ (Nat.le_refl _)
    intro h; exact (sz h).mul ((aug_small hf (orders h) i).up (by decide))
  exact ⟨inv,fun i ↦ by rw [v.rep.2.1]; exact small_matVec (fun r j ↦ (inv r j).up (by decide)) hpoint i⟩

private theorem cert_dots {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n} (f : ValueFunction n)
    {K : ℕ} (m : Files) (mat : InTable m b) (col : ColFile A h m) (sz : TableSizes K b)
    (asize : ∀ u,FitsAt n K 1 (A h u)) : Ready f K coordinates m := by
  let a := (set 36 negOne).eval f m
  have fa := (set 36 negOne).frame f m
  have ma : InTable a b := mat.frame fa (by unfold KeepsTable; decide)
  have ca : ColFile A h a := col.frame fa (by unfold KeepsCol; decide)
  refine ⟨auto_cert _ _ (set 36 negOne) (by decide) _,?_,trivial⟩
  intro i hi
  let v : Slots n := ⟨i,hi⟩
  let z := scan f 1 .augmented dotRow a i
  let pre := put 35 (ix 1) zero
  let u := pre.eval f z
  have fz := scan_frame f 1 .augmented dotRow a i
  have fu : Frame pre z u := pre.frame f z
  have tab := (ma.frame fz (by unfold KeepsTable; decide)).frame fu (by unfold KeepsTable; decide)
  have cols := (ca.frame fz (by unfold KeepsCol; decide)).frame fu (by unfold KeepsCol; decide)
  have id : z.index 1=v.val := (scan_control ..).1
  have uid : u.index 1=v.val := (fu.idx _ (by decide)).trans id
  have start : u.rat 35 v.val=0 := by simp [u,pre,put,Kernel.eval,packFlag,zero,Expr.value,RationalTape.Literal.value,ix_val,id]
  refine ⟨auto_cert _ _ pre (by decide) _,?_,auto_cert _ _ testDummy (by decide) _,trivial⟩
  intro j hj
  let y := scan f 2 .augmented dotTerm u j
  have yi : y.index 1=v.val := (scanI f 2 .augmented dotTerm u j 1 (by decide)).trans uid
  apply assigned f y 35 (ix 1) (cEntry (ix 1)+invEntry (ix 1) (ix 2)*column (ix 5) (ix 2)) _ (defined_of_noDiv _ _ (by decide))
  change RationalTape.ratSize ((dotTerm.eval f y).rat 35 ((ix 1).val y.ctrl)) ≤ _
  rw [ix_val,yi,next_cell f 2 .augmented dotTerm u j 35 v.val (by decide),dot_prefix f u v tab cols uid _ hj,start,zero_add]
  exact (small_prefix _ _ (by omega : n+1≤2*(n+1)) (fun r ↦ (sz.1 v r).mul ((asize r).up (by decide)))).allow (by decide)

private theorem cert_ratios {b : Tableau n} {c : Slots n→ℚ} (f : ValueFunction n) {K : ℕ} (m : Files)
    (mat : InTable m b) (co : Coeffs c m) (sz : TableSizes K b) (cs : ∀ i,FitsAt n K 5 (c i)) :
    Ready f K chooseRatio m := by
  change certify f _ (iteK _ _ _ _ _) m
  rw [cert_if _ _ _ _ _ _ _ _ (by decide) (by decide)]
  split
  · exact auto_cert _ _ (set 37 zero) (by decide) _
  · let pre := set 37 (rawWeight (ix 5))
    let a := pre.eval f (packFlag m false)
    have fa : Frame pre (packFlag m false) a := Kernel.frame ..
    have ma : InTable a b := (show InTable (packFlag m false) b from ⟨mat.slot,mat.weight,mat.inv⟩).frame fa (by unfold KeepsTable; decide)
    have ca : Coeffs c a := fun i ↦ (congrFun (fa.rat 35 (by decide)) _).trans (co i)
    refine ⟨auto_cert _ _ pre (by decide) _,?_,trivial⟩
    intro j hj
    let i : Slots n := ⟨j,hj⟩
    let z := scan f 1 .augmented ratioRow a j
    have fz := scan_frame f 1 .augmented ratioRow a j
    have id : z.index 1=i.val := (scan_control ..).1
    have wi : z.rat 33 i.val=b.weight i := (congrFun (fz.rat 33 (by decide)) _).trans (ma.weight i)
    have ci : z.rat 35 i.val=c i := (congrFun (fz.rat 35 (by decide)) _).trans (ca i)
    apply cert_when _ _ z _ _ _ _ (by decide) (by decide)
    intro cond
    have neg : c i<0 := by simpa [cEntry,zero,data,Expr.value,ix_val,id,ci,RationalTape.Literal.value,RationalTape.Test.value] using cond
    refine ⟨?_,auto_cert _ _ (whenK .lt (reg 38) (reg 37) (cmds [set 36 (idx 1),set 37 (reg 38)])) (by decide) _,trivial⟩
    intro _
    have ne : -c i≠0 := neg_ne_zero.mpr neg.ne
    have div := (sz.2 i).div ((cs i).neg.up (by decide)) ne
    refine ⟨⟨trivial,defined_of_noDiv _ _ (by decide),fun _ ↦ ?_⟩,?_⟩
    · simpa [zero,cEntry,data,Expr.value,ix_val,packFlag,id,ci,RationalTape.Literal.value] using ne
    · simpa only [div_expr,sub_expr,zero,cEntry,weight,data,Expr.value,ix_val,packFlag,id,ci,wi,RationalTape.Literal.value,zero_sub]
        using div.allow (by decide)

private theorem method_small {n K : ℕ} {b : Tableau n} {c : Slots n→ℚ} {γ τ : ℚ} {p : Option (Slots n)}
    (m : Method b c γ p τ) (sz : TableSizes K b) (cs : ∀ i,FitsAt n K 5 (c i))
    (gs : FitsAt n K 13 γ) : FitsAt n K 18 τ := by
  cases m with
  | dummy => exact (tiny_num n K).1.up (by decide)
  | full => exact gs.up (by decide)
  | blocked p τ no hit lt low =>
    have neg := (Reduction.cap_hits hit lt).1
    rw [Reduction.stepCap,if_pos neg] at hit
    rcases min_cases γ (b.weight p / -c p) with h|h <;> rw [h.1] at hit
    · exact (lt.ne hit).elim
    · rw [hit]; exact (sz.2 p).div ((cs p).neg.up (by decide)) (neg_ne_zero.mpr neg.ne)

private theorem cert_raise {b : Tableau n} {c : Slots n→ℚ} (f : ValueFunction n) {K : ℕ} (m : Files)
    (mat : InTable m b) (co : Coeffs c m) (τ : ℚ) (ht : m.rat 37 0=τ) (sz : TableSizes K b)
    (cs : ∀ i,FitsAt n K 5 (c i)) (ts : FitsAt n K 18 τ) : Ready f K (each 1 .augmented raiseWeight) m := by
  apply check_array f _ 1 .augmented m 33 (ix 1) _ (by decide) (fun i ↦ i.val) Fin.val_injective
  · intro i; dsimp only; rw [ix_val]; exact (scan_control ..).1
  · intro i; exact defined_of_noDiv _ _ (by decide)
  · intro i; change RationalTape.ratSize (((each 1 .augmented raiseWeight).eval f m).rat 33 i.val) ≤ _
    rw [raised f m mat co τ ht i]
    exact (((sz.2 i).up (show 17≤19 by decide)).add (ts.mul ((cs i).up (by decide)))).allow (by decide)

private theorem cert_normalize (f : ValueFunction n) {K : ℕ} (m : Files) (T : Matrix (Slots n) (Slots n) ℚ)
    (c : Slots n→ℚ) (p : Slots n) (mat : MatFile m T) (co : Coeffs c m) (nd : m.index 0=n) (id : m.index 6=p.val)
    (ts : ∀ i j,FitsAt n K 3 (T i j)) (cs : ∀ i,FitsAt n K 5 (c i)) (nz : c p≠0) :
    Ready f K (each 2 .augmented normEntry) m := by
  let key (j : Slots n) := p.val*(n+1)+j.val
  apply check_array f _ 2 .augmented m 34 (augAt (ix 6) (ix 2)) (invEntry (ix 6) (ix 2) / cEntry (ix 6)) (by decide)
    key (fun i j e ↦ Fin.ext (Nat.add_left_cancel e))
  · intro i; let z := scan f 2 .augmented normEntry m i.val
    have dn : z.index 0=n := (scanI _ _ _ _ _ _ _ (by decide)).trans nd
    have ip : z.index 6=p.val := (scanI _ _ _ _ _ _ _ (by decide)).trans id
    have ix' : z.index 2=i.val := (scan_control ..).1
    change (augAt (ix 6) (ix 2)).val z.ctrl=key i
    simp [augAt,grid_val,ix_val,augDim,nr,Address.val,dn,ip,ix',key]
  · intro i; let z := scan f 2 .augmented normEntry m i.val
    have ip : z.index 6=p.val := (scanI _ _ _ _ _ _ _ (by decide)).trans id
    have cp : z.rat 35 p.val=c p := (congrFun (scanR f 2 .augmented normEntry m i.val 35 (by decide)) _).trans (co p)
    refine ⟨trivial,trivial,fun _ ↦ ?_⟩
    change (cEntry (ix 6)).value z≠0
    simpa [cEntry,data,Expr.value,ix_val,ip,cp] using nz
  · intro i
    change RationalTape.ratSize (((each 2 .augmented normEntry).eval f m).rat 34 (p.val*(n+1)+i.val))≤_
    rw [normalized_matrix f m T c p mat co nd id p i]
    simp only [normalizedRow,ite_true]
    exact (((ts _ _).up (by decide)).div (cs p) nz).allow (by decide)

private theorem cert_eliminate (f : ValueFunction n) {K : ℕ} (m : Files) (Q : Matrix (Slots n) (Slots n) ℚ)
    (c : Slots n→ℚ) (p : Slots n) (mat : MatFile m Q) (co : Coeffs c m)
    (nd : m.index 0=n) (id : m.index 6=p.val) (rp : m.rat 36 0=p.val)
    (qs : ∀ i j,FitsAt n K 6 (Q i j)) (cs : ∀ i,FitsAt n K 5 (c i)) :
    Ready f K (each 1 .augmented elimRow) m := by
  intro k hk
  let i : Slots n := ⟨k,hk⟩
  let z := scan f 1 .augmented elimRow m k
  have fz := scan_frame f 1 .augmented elimRow m k
  have zi : z.index 1=i.val := (scan_control ..).1
  have zv : z.rat 121 0=i.val := (scan_control ..).2
  have zn : z.index 0=n := (fz.idx _ (by decide)).trans nd
  have zr : z.rat 36 0=p.val := (congrFun (fz.rat 36 (by decide)) _).trans rp
  apply cert_notEq _ _ z _ _ _ (by decide) (by decide)
  intro miss
  let a := packFlag z false
  have ne : i≠p := by simpa [idx,reg,Expr.value,Address.val,zv,zr,Fin.val_inj] using miss
  have run : elimRow.eval f z=(each 2 .augmented elimEntry).eval f a := by
    simp [elimRow,unlessEq,eval_if,idx,reg,Expr.value,Address.val,zv,zr,Fin.val_inj,ne,RationalTape.Test.value,a,packFlag]
  let key (u : Slots n) := i.val*(n+1)+u.val
  apply check_array f _ 2 .augmented a 34 (augAt (ix 1) (ix 2))
    (invEntry (ix 1) (ix 2)-cEntry (ix 1)*invEntry (ix 6) (ix 2)) (by decide)
    key (fun _ _ e ↦ Fin.ext (Nat.add_left_cancel e))
  · intro u; let y := scan f 2 .augmented elimEntry a u.val
    have dn : y.index 0=n := (scanI f 2 .augmented elimEntry a u.val 0 (by decide)).trans zn
    have row : y.index 1=i.val := (scanI f 2 .augmented elimEntry a u.val 1 (by decide)).trans zi
    have col : y.index 2=u.val := (scan_control ..).1
    change (augAt (ix 1) (ix 2)).val y.ctrl=key u
    simp [augAt,grid_val,ix_val,augDim,nr,Address.val,dn,row,col,key]
  · exact fun _ ↦ defined_of_noDiv _ _ (by decide)
  · intro u
    change RationalTape.ratSize (((each 2 .augmented elimEntry).eval f a).rat 34 (key u))≤_
    rw [← run]
    have same := once_cell f 1 .augmented elimRow m i 34 (key u) (by decide) (fun l hl diff ↦ by
      let j : Slots n := ⟨l,hl⟩
      let y := scan f 1 .augmented elimRow m l
      have fr := scan_frame f 1 .augmented elimRow m l
      have neq : i≠j := fun e ↦ diff (congrArg Fin.val e.symm)
      have res := elim_one f y j p c ((fr.idx _ (by decide)).trans nd) (scan_control ..).1
        ((fr.idx _ (by decide)).trans id) ((congrFun (fr.rat _ (by decide)) _).trans (co j))
        (scan_control ..).2 ((congrFun (fr.rat _ (by decide)) _).trans rp) i u
      exact res.trans (if_neg (fun e ↦ neq e.1)))
    change (elimRow.eval f z).rat 34 (key u)=_ at same
    rw [same]
    change RationalTape.ratSize (((each 1 .augmented elimRow).eval f m).rat 34 (i.val*(n+1)+u.val))≤_
    rw [eliminated_matrix f m Q c p mat co nd id rp i u]
    simp only [eliminatedRow,if_neg ne]
    exact (((qs i u).up (show 6≤7 by decide)).sub (((cs i).up (by decide)).mul (qs p u))).allow (by decide)

private theorem cert_update {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n} (f : ValueFunction n)
    {K : ℕ} (m : Files) (c : Slots n→ℚ) (p : Slots n) (τ γ : ℚ)
    (tab : InTable m (Reduction.absorb b c τ)) (col : ColFile A h m) (co : Coeffs c m)
    (wt : m.rat 23 h.val=γ) (rp : m.rat 36 0=p.val) (step : m.rat 37 0=τ)
    (sz : TableSizes K b) (cs : ∀ i,FitsAt n K 5 (c i)) (ts : FitsAt n K 18 τ) (gs : FitsAt n K 13 γ)
    (nz : c p≠0) : Ready f K updateInverse m := by
  let a := setIncoming.eval f m
  let norm := each 2 .augmented normEntry
  let z := norm.eval f a
  have fa : Frame setIncoming m a := Kernel.frame ..
  have fz : Frame norm a z := Kernel.frame ..
  have ma : MatFile a b.inv := fun i j ↦ (congrFun (fa.rat 34 (by decide)) _).trans (tab.inv i j)
  have ca : Coeffs c a := fun i ↦ (congrFun (fa.rat 35 (by decide)) _).trans (co i)
  have dn := (fa.idx 0 (by decide)).trans col.dim
  have id := (set_incoming f m c p τ γ tab col wt rp step).1
  have normed := normalized_matrix f a b.inv c p ma ca dn id
  have ns (i j : Slots n) : FitsAt n K 6 (normalizedRow b.inv c p i j) := by
    unfold normalizedRow; split
    · exact ((sz.1 _ _).up (by decide)).div (cs p) nz
    · exact (sz.1 _ _).up (by decide)
  refine ⟨?_,cert_normalize f a b.inv c p ma ca dn id sz.1 cs nz,
    cert_eliminate f z _ c p normed (fun i ↦ (congrFun (fz.rat 35 (by decide)) _).trans (ca i))
      ((fz.idx _ (by decide)).trans dn) ((fz.idx _ (by decide)).trans id)
      ((congrFun (fz.rat 36 (by decide)) _).trans ((congrFun (fa.rat 36 (by decide)) _).trans rp)) ns cs,trivial⟩
  let y := (Kernel.fromReg 6 36).eval f m
  have outer : y.index 5=h.val := (keepI f (.fromReg 6 36) m 5 (by decide)).trans col.outer
  refine ⟨⟨p.val,by have := p.isLt; omega,rp⟩,?_,auto_cert _ _ (put 32 (ix 6) (idx 5)) (by decide) _,trivial⟩
  intro _
  refine ⟨defined_of_noDiv _ _ (by decide),?_⟩
  change RationalTape.ratSize ((rawWeight (ix 5)-reg 37).value y) ≤ _
  simp only [sub_expr,rawWeight,reg,data,Expr.value,Address.val,ix_val,outer,show y.rat 23 h.val=γ from wt,
    show y.rat 37 0=τ from step]
  exact ((gs.up (by decide)).sub ts).allow (by decide)

private theorem cert_assimilate {A : Labels n→Slots n→ℚ} {h : Labels n} {b : Tableau n}
    (f : ValueFunction n) {K : ℕ} (m : Files) (mat : InTable m b) (col : ColFile A h m) (γ : ℚ)
    (wt : m.rat 23 h.val=γ) (sz : TableSizes K b) (asize : ∀ u,FitsAt n K 1 (A h u)) (gs : FitsAt n K 13 γ) :
    Ready f K assimilate m := by
  let a := coordinates.eval f m
  let z := chooseRatio.eval f a
  let lift := each 1 .augmented raiseWeight
  let v := lift.eval f z
  let c := b.inv *ᵥ A h
  have cs (i) : FitsAt n K 5 (c i) := small_matVec sz.1 (fun j ↦ (asize j).up (by decide)) i
  have fa : Frame coordinates m a := Kernel.frame ..
  have fz : Frame chooseRatio a z := Kernel.frame ..
  have fv : Frame lift z v := Kernel.frame ..
  have ta := mat.frame fa (by unfold KeepsTable; decide)
  have tz := ta.frame fz (by unfold KeepsTable; decide)
  have ca := col.frame fa (by unfold KeepsCol; decide)
  have cz := ca.frame fz (by unfold KeepsCol; decide)
  have cv := cz.frame fv (by unfold KeepsCol; decide)
  obtain ⟨co,du⟩ := coords_result f m mat col
  have wta : a.rat 23 h.val=γ := (congrFun (fa.rat _ (by decide)) _).trans wt
  obtain ⟨p,τ,method,pr,tr⟩ := ratio_decision f a ta ca γ wta co du
  have ts := method_small method sz cs gs
  have coZ : Coeffs c z := fun i ↦ (congrFun (fz.rat _ (by decide)) _).trans (co i)
  have coV : Coeffs c v := fun i ↦ (congrFun (fv.rat _ (by decide)) _).trans (coZ i)
  have tv : InTable v (Reduction.absorb b c τ) :=
    ⟨fun i ↦ (congrFun (fv.rat _ (by decide)) _).trans (tz.slot i),raised f z tz coZ τ tr,
      fun i j ↦ (congrFun (fv.rat _ (by decide)) _).trans (tz.inv i j)⟩
  have id : v.rat 36 0=optFin p := (congrFun (fv.rat _ (by decide)) _).trans pr
  have tau : v.rat 37 0=τ := (congrFun (fv.rat _ (by decide)) _).trans tr
  have wV : v.rat 23 h.val=γ := (congrFun (fv.rat _ (by decide)) _).trans ((congrFun (fz.rat _ (by decide)) _).trans wta)
  refine ⟨cert_dots f m mat col sz asize,cert_ratios f a ta co sz cs,cert_raise f z tz coZ τ tr sz cs ts,?_,trivial⟩
  apply cert_when _ _ v _ _ _ _ (by decide) (by decide)
  intro go
  cases p with
  | none => norm_num [zero,reg,Expr.value,Address.val,RationalTape.Literal.value,RationalTape.Test.value,id,optFin] at go
  | some p =>
    exact cert_update f (packFlag v true) c p τ γ ⟨tv.slot,tv.weight,tv.inv⟩
      ⟨cv.dim,cv.outer,cv.num,cv.cols⟩ coV wV id tau sz cs ts gs method.pivot_ne

private theorem cert_reduce {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F) {raw : Mixture n}
    (f : ValueFunction n) (m : Files) (nd : m.index 0=n) (input : Incoming (shifted F) raw m)
    (weights : ∀ h : Labels n,FitsAt n K 13 (m.rat 23 h.val)) : Ready f K reduceBasis m := by
  let pre := each 1 .augmented emptyRow
  let a := pre.eval f m
  have fa : Frame pre m a := Kernel.frame ..
  let A := fun h ↦ augQ (shifted F) (input.order h)
  have dn : a.index 0=n := (fa.idx _ (by decide)).trans nd
  have vs (h : Labels n) : FitsAt n K 13 (input.mass h) := input.weights h ▸ weights h
  have cols (h : Labels n) (u : Slots n) : a.rat 21 (h.val*(n+1)+u.val)=A h u :=
    (congrFun (fa.rat _ (by decide)) _).trans (input.columns h u)
  have wt (h : Labels n) : a.rat 23 h.val=input.mass h := (congrFun (fa.rat _ (by decide)) _).trans (input.weights h)
  refine ⟨auto_cert _ _ pre (by decide) _,?_,trivial⟩
  intro i hi
  let h : Labels n := ⟨i,hi⟩
  let z := scan f 5 .candidates addCandidate a i
  have fr := scan_frame f 5 .candidates addCandidate a i
  obtain ⟨v⟩ := prefix_table f a dn cols wt input.nonneg (empty_table f m nd) i hi.le
  have sz := prefix_sizes hf input.order input.mass vs v
  have col : ColFile A h z := ⟨(fr.idx _ (by decide)).trans dn,(scan_control ..).1,(scan_control ..).2,
    fun u ↦ (congrFun (fr.rat _ (by decide)) _).trans (cols h u)⟩
  have zw : z.rat 23 h.val=input.mass h := (congrFun (fr.rat _ (by decide)) _).trans (wt h)
  apply cert_when _ _ z _ _ _ _ (by decide) (by decide)
  intro _
  exact cert_assimilate f (packFlag z true) ⟨v.table.slot,v.table.weight,v.table.inv⟩
    ⟨col.dim,col.outer,col.num,col.cols⟩ (input.mass h) zw sz (fun u ↦ aug_small hf (input.order h) u) (vs h)

private theorem cert_publish (f : ValueFunction n) (K : ℕ) (m : Files) (b : Tableau n) (i : Slots n)
    (h : Labels n) (r : ℕ) (hr : r≤2*(n+1)) (tab : InTable m b) (sl : b.slot i=some h)
    (ix' : m.index 1=i.val) (cnt : m.rat 1 0=r) : Ready f K publishRow m := by
  let y := (Kernel.fromReg 10 1).eval f m
  let z := (set 38 (slot (ix 1))).eval f y
  have id : y.index 1=i.val := (keepI f (.fromReg 10 1) m _ (by decide)).trans ix'
  have slot' : y.rat 32 i.val=h.val := (tab.slot i).trans (by simp [sl,slotCode])
  have src : z.rat 38 0=h.val := by
    simp [z,set,slot,data,Expr.value,Kernel.eval,packFlag,Address.val,ix_val,id,slot']
  refine ⟨⟨⟨r,hr,cnt⟩,auto_cert _ _ (set 38 (slot (ix 1))) (by decide) _,⟨h.val,h.isLt.le,src⟩,
    auto_cert _ _ (put 2 (ix 10) (weight (ix 1))) (by decide) _,trivial⟩,
    auto_cert _ _ (each 2 .vertices copyRank) (by decide) _,auto_cert _ _ (set 1 (reg 1+one)) (by decide) _,trivial⟩

private theorem cert_compact {F : IntegralOracle n} {b : Tableau n} {orders : Labels n→Order n}
    {vec : Slots n→ℚ} (f : ValueFunction n) (K : ℕ) (m : Files) (mat : InTable m b)
    (rep : Reduction.Represents (fun h ↦ augQ F (orders h)) vec b)
    (ranks : ∀ (h : Labels n) (v : Fin n),m.rat 20 (h.val*n+v.val)=((orders h v).val:ℚ))
    (nd : m.index 0=n) : Ready f K compact m := by
  let pre := set 1 zero
  let a := pre.eval f m
  have fa : Frame pre m a := Kernel.frame ..
  have ma := mat.frame fa (by unfold KeepsTable; decide)
  have cnt : a.rat 1 0=0 := by simp [a,pre,set,zero,Expr.value,Kernel.eval,packFlag,Address.val,RationalTape.Literal.value]
  refine ⟨auto_cert _ _ pre (by decide) _,?_,trivial⟩
  intro k hk
  let i : Slots n := ⟨k,hk⟩
  let z := scan f 1 .augmented visitSlot a k
  have fr := scan_frame f 1 .augmented visitSlot a k
  have tab : InTable z b := ma.frame fr (by unfold KeepsTable; decide)
  have id : z.index 1=i.val := (scan_control ..).1
  have prev := compact_prefix f a ma rep (fun h v ↦ (congrFun (fa.rat _ (by decide)) _).trans (ranks h v))
    ((fa.idx _ (by decide)).trans nd) cnt k hk.le
  have wi := tab.weight i
  apply cert_when _ _ z _ _ _ _ (by decide) (by decide)
  intro go
  have pos : 0<b.weight i := by simpa [zero,weight,data,Expr.value,ix_val,id,wi,RationalTape.Test.value,RationalTape.Literal.value] using go
  obtain ⟨h,sl⟩ := real_label rep i pos
  exact cert_publish f K (packFlag z true) b i h _ ((tally_le _ k).trans (by change k<n+1 at hk; omega))
    ⟨tab.slot,tab.weight,tab.inv⟩ sl id prev.cnt

private theorem cert_move (f : ValueFunction n) (m : Files) (K : ℕ) (s t : Fin n) (si : m.index 7=s.val)
    (ti : m.index 8=t.val) (ne : s≠t) (pt : ∀ v : Fin n,FitsAt n K 11 (m.rat 4 v.val))
    (ma : FitsAt n K 12 (m.rat 30 0)) (ds : FitsAt n K 5 (m.rat 29 0)) :
    Ready f K movePoint m := by
  let pre := put 4 (ix 8) (coord (ix 8)+reg 30*reg 29)
  let a := pre.eval f m
  have fa : Frame pre m a := Kernel.frame ..
  have delta := ma.mul (ds.up (by decide))
  have xs : a.rat 4 s.val=m.rat 4 s.val := by
    simp [a,pre,put,Kernel.eval,packFlag,put_at,ix_val,ti,Fin.val_inj,ne]
  have id : a.index 7=s.val := (fa.idx _ (by decide)).trans si
  have ca : a.rat 30=m.rat 30 := fa.rat _ (by decide)
  have cd : a.rat 29=m.rat 29 := fa.rat _ (by decide)
  refine ⟨?_,?_,trivial⟩
  · intro _; refine ⟨defined_of_noDiv _ _ (by decide),?_⟩
    simp only [add_expr,mul_expr,reg,coord,data,Expr.value,ix_val,Address.val,ti]
    exact (((pt t).up (by decide)).add delta).allow (by decide)
  · intro _; refine ⟨defined_of_noDiv _ _ (by decide),?_⟩
    change RationalTape.ratSize ((coord (ix 7)-reg 30*reg 29).value a)≤_
    simp only [sub_expr,mul_expr,reg,coord,data,Expr.value,ix_val,Address.val,id,xs,ca,cd]
    exact (((pt s).up (by decide)).sub delta).allow (by decide)

private theorem certify_finish {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F) {w : Mixture n}
    (m : Files) (cw : ConvexWeights w) (pre : BeforeReduction F w m) (sz : ExchangeSizes n K m)
    (pointSz : ∀ v : Fin n,FitsAt n K 11 (point (normalize (values F)) w v)) :
    Ready (values F) K reduceBasis m ∧ Ready (values F) K showBasis (reduceBasis.eval (values F) m) := by
  let f := values F
  let b := reduceBasis.eval f m
  let c := compact.eval f b
  have fb : Frame reduceBasis m b := Kernel.frame ..
  have fc : Frame compact b c := Kernel.frame ..
  obtain ⟨cr,it⟩ := pivot_step cw pre.pivot pre.triangular
  obtain ⟨tab,bt,rep,sub,red⟩ := reduced_table f m pre.view.dim pre.input cr
  have compactOK := cert_compact f K b bt rep (fun h v ↦ (congrFun (fb.rat _ (by decide)) _).trans (pre.input.ranks h v))
    ((fb.idx _ (by decide)).trans pre.view.dim)
  have src : c.index 7=pre.s.val := (fc.idx 7 (by decide)).trans ((fb.idx 7 (by decide)).trans pre.view.src)
  have dst : c.index 8=pre.t.val := (fc.idx 8 (by decide)).trans ((fb.idx 8 (by decide)).trans pre.view.dst)
  have frame (j : ℕ) (q : j∉compact.rWrites) (r : j∉reduceBasis.rWrites) : c.rat j=m.rat j :=
    (fc.rat _ q).trans (fb.rat _ r)
  have ne : pre.s≠pre.t := fun e ↦ pre.pivot.2.2.2.2.2.2.2.1.ne (congrArg pre.o e)
  exact ⟨cert_reduce hf f m pre.view.dim pre.input sz.2.2,compactOK,cert_move f c K pre.s pre.t src dst ne
    (fun v ↦ by rw [frame 4 (by decide) (by decide),pre.pt v]; exact pointSz v)
    (by rw [frame 30 (by decide) (by decide)]; exact sz.2.1)
    (by rw [frame 29 (by decide) (by decide)]; exact sz.1)⟩

private theorem certify_step {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F)
    (hs : Submodular (normalize (values F))) (snap : Snapshot F) (on : snap.m.flag=true)
    (wt : ∀ o,FitsAt n K 9 (snap.w o)) : Ready (values F) K stepPhase snap.m := by
  let f := values F
  let m := snap.m
  let w := snap.w
  let a := predecessors.eval f m
  let b := candidates.eval f a
  let c := greedyColumns.eval f b
  let d := exchange.eval f c
  have fa : Frame predecessors m a := Kernel.frame ..
  obtain ⟨live⟩ := snap.live on
  have nd : m.index 0=n := snap.good.2.2.1
  have dr : m.rat 5 0=n := snap.good.1.1 .vertices
  obtain ⟨choice⟩ := choose_pivot f m nd snap.display snap.small live.edges live.label live.t live.treg live.dreg live.neg live.reach live.best
  have card : w.support.card≤n := snap.small.trans (max_le (by have := live.t.isLt; omega) le_rfl)
  have small := Nat.le_succ_of_le card
  have ps := point_small hf wt small
  obtain ⟨⟨p⟩,cm⟩ := prepare_result F a choice (frame_display fa snap.display (by decide) (by decide) (by decide) (by decide))
    ((fa.idx 0 (by decide)).trans nd) ((congrFun (fa.rat 5 (by decide)) _).trans dr) card
  obtain ⟨ex,sizes⟩ := cert_exchange hf c p hs choice.pivot.2.2.2.2.2.2.2.1 cm wt (ps choice.t)
  obtain ⟨before⟩ := exchanged F c p hs choice.pivot snap.convex small cm
  obtain ⟨reduce,emit⟩ := certify_finish hf d snap.convex before sizes ps
  exact ⟨predecessor_cert f _ m live choice small,auto_cert _ _ candidates (by decide) _,
    auto_cert _ _ greedyColumns (by decide) _,ex,reduce,emit,trivial⟩

private theorem initial_ints (F : IntegralOracle n) : IntCells (initialFiles F) := by
  have z : IntegralQ 0 := ⟨0,rfl⟩
  have one' : IntegralQ 1 := ⟨1,rfl⟩
  have nat (i : ℕ) : IntegralQ (i:ℚ) := ⟨i,by simp⟩
  have val (i : ℕ) : IntegralQ (prefixVal F i) := ⟨_,rfl⟩
  have diff (i : ℕ) : IntegralQ (prefixVal F (i+1)-prefixVal F i) :=
    ⟨F (prefixSet n (i+1))-F (prefixSet n i),by simp [prefixVal]⟩
  intro j _ i
  rcases j with _|_|_|_|_|_|_|_|j <;> simp only [initialFiles,rewound,scanned,scalar] <;>
    split_ifs <;> first | exact z | exact one' | exact nat _ | exact val _ | exact diff _

private theorem initial_fit {F : IntegralOracle n} {K : ℕ} (hf : LinearlyBounded K F) :
    FitsCells (initWidth K n) (initialFiles F) := by
  have z : RationalTape.ratSize 0≤ initWidth K n := by norm_num [RationalTape.ratSize,initWidth] <;> omega
  have one' : RationalTape.ratSize 1≤ initWidth K n := by norm_num [RationalTape.ratSize,initWidth] <;> omega
  intro j i
  rcases j with _|_|_|_|_|_|_|_|j <;> simp only [initialFiles,rewound,scanned,scalar] <;>
    split_ifs <;> first | exact z | exact one' | apply index_size <;> omega | exact prefix_size hf _ | exact diff_size hf _

private def creditCoef := (credit setup).coef+(credit testPhase).coef+(credit stepPhase).coef+(credit output).coef
private def factorCap := setup.factor+testPhase.factor+stepPhase.factor+output.factor
private def grant (n : ℕ) := creditCoef*(n+1)^5

private def Profile (p : Kernel) := p.valid tmpReg ∧ typed p=true ∧ p.factor≤factorCap ∧
  (credit p).coef≤creditCoef ∧ (credit p).deg≤5

private instance (p : Kernel) : Decidable (Profile p) := by unfold Profile; infer_instance

set_option maxRecDepth 8192 in
private theorem setup_profile : Profile setup := by decide
set_option maxRecDepth 8192 in
private theorem test_profile : Profile testPhase := by decide
set_option maxRecDepth 8192 in
private theorem step_profile : Profile stepPhase := by decide
set_option maxRecDepth 8192 in
private theorem output_profile : Profile output := by decide

private theorem init_radius (n K : ℕ) : initWidth K n ≤ radius n K :=
  (init_bound n K).2.trans (by simpa [radius] using width_le n K (show 1≤40 by decide))

private theorem rad_three (n K : ℕ) : 3≤radius n K :=
  (show 3≤ initWidth K n by unfold initWidth; omega).trans (init_radius n K)

private theorem rad_nat (n K : ℕ) : ∀ i ≤ 2*(n+1),RationalTape.ratSize (i:ℚ) ≤ radius n K := by
  intro i hi
  apply le_trans _ (init_radius n K)
  have h : i.size≤(2*(K+1)*(n+1)).size := Nat.size_le_size (hi.trans (by nlinarith))
  simp [RationalTape.ratSize,Nat.size_one,initWidth]; omega

private def Bank (H : ℕ) (m : Files) := FitsCells H m ∧ IntCells m

private theorem phase_run {F : IntegralOracle n} {K B H : ℕ} (hf : LinearlyBounded K F)
    (p : Kernel) (profile : Profile p) (m : Files) (room : Room n tmpReg m)
    (safe : (∀ i≤2*(n+1),RationalTape.ratSize (i:ℚ)≤B) → p.legal (values F) B m → p.safe (values F) B m)
    (ready : Ready (values F) K p m) (rh : radius n K≤H) (bank : Bank H m) (budget : factorCap*(H+grant n+1)≤B) :
    Run (values F) B (p.fee n) (code p) (m.pack n) ((p.eval (values F) m).pack n) ∧
      Bank (H+grant n) (p.eval (values F) m) := by
  obtain ⟨valid,ty,factor,coef,depth⟩ := profile
  let f := values F
  have natfit := rad_nat n K
  have valfit (A) := (prefix_size hf A).trans (init_radius n K)
  have ok := certified_writes F (rad_three n K) natfit valfit p ty m bank.2 ready H rh bank.1
  have uc : (credit p).eval n≤grant n := Nat.mul_le_mul coef (Nat.pow_le_pow_right (by omega) depth)
  have writes := writes_mono f (Nat.add_le_add_left uc H) p m ok
  have hfit := FitsCells.mono bank.1 (Nat.le_add_right H (grant n))
  have rcap := rh.trans (Nat.le_add_right H (grant n))
  have bounded (i : ℕ) (hi : i≤2*(n+1)) := (natfit _ hi).trans rcap
  have fac := (Nat.mul_le_mul_right (H+grant n+1) factor).trans budget
  have le : H+grant n≤B := by
    have pos := p.factor_pos
    have low := Nat.mul_le_mul_right (H+grant n+1) pos
    omega
  have legal := p.legal_bound f bounded fac m hfit writes
  exact ⟨p.run f (by have := rad_three n K; omega) valid m room
      (safe (fun i hi ↦ (bounded i hi).trans le) legal),
    p.fit_result f bounded m hfit writes,typed_result F p ty m bank.2⟩

private theorem regular_run {F : IntegralOracle n} {K B H : ℕ} (hf : LinearlyBounded K F)
    (p : Kernel) (profile : Profile p) (disc : p.disciplined) (pres : RetainsDims p)
    (m : Files) (good : Good n m) (ready : Ready (values F) K p m) (rh : radius n K≤H)
    (bank : Bank H m) (budget : factorCap*(H+grant n+1)≤B) :
    Run (values F) B (p.fee n) (code p) (m.pack n) ((p.eval (values F) m).pack n) ∧
      Bank (H+grant n) (p.eval (values F) m) :=
  phase_run hf p profile m good.2.1 (fun sz ↦ p.safe_of_legal (values F) sz pres disc m good.1) ready rh bank budget

private def bitCoef := factorCap*(256^40+43*creditCoef+1)

private theorem bank_budget (n K k : ℕ) (bound : k≤20*(n+1)^5) :
    factorCap*(radius n K+(2*k+3)*grant n+1) ≤ bitCoef*(n+(K+1).size+2)^40 := by
  let S := n+(K+1).size+2
  have base : 1≤S := by dsimp [S]; omega
  have dim : n+1≤S := by dsimp [S]; omega
  have small := Nat.pow_le_pow_left dim 5
  have lift : S^10≤S^40 := Nat.pow_le_pow_right base (by decide)
  have one := Nat.one_le_pow 5 (n+1) (by omega)
  have count : 2*k+3≤43*(n+1)^5 := by omega
  have phase : (2*k+3)*grant n≤43*creditCoef*S^40 := calc
    _ ≤ (43*S^5)*(creditCoef*S^5) :=
      Nat.mul_le_mul (count.trans (Nat.mul_le_mul_left 43 small)) (Nat.mul_le_mul_left creditCoef small)
    _ = 43*creditCoef*S^10 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lift
  have eq : radius n K=256^40*S^40 := mul_pow ..
  change factorCap*(_+_+1)≤(factorCap*_)*S^40
  rw [Nat.mul_assoc,eq]
  apply Nat.mul_le_mul_left
  have pos := Nat.one_le_pow 40 S base
  calc
    _ ≤ (256^40*S^40+43*creditCoef*S^40)+S^40 := Nat.add_le_add (Nat.add_le_add_left phase _) pos
    _ = _ := by simp only [Nat.add_mul,one_mul]

private theorem cut_bound {F : IntegralOracle n} {K k : ℕ}
    (hs : Submodular (values F)) (hf : LinearlyBounded K F) (hist : History F K k) :
    Nonempty (CutRun F (bitCoef*(n+(K+1).size+2)^40) hist) := by
  let f := values F
  let R := radius n K
  let G := grant n
  let H (i : ℕ) := R+i*G
  let B := bitCoef*(n+(K+1).size+2)^40
  have widen (i : ℕ) : radius n K≤H i := Nat.le_add_right .. 
  have eq (i : ℕ) : H i+grant n=H (i+1) := by dsimp [H,G]; ring
  have allowed (i : ℕ) (hi : i+1≤2*k+3) : factorCap*(H i+grant n+1)≤B := by
    apply le_trans _ (bank_budget n K k hist.bound)
    rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) _)
  have start : Bank (H 0) (initialFiles F) := ⟨FitsCells.mono (initial_fit hf) ((init_radius n K).trans (widen 0)),initial_ints F⟩
  obtain ⟨rs,setFit⟩ := phase_run hf setup setup_profile _ (initial_room F) (fun _ h ↦ h) (auto_cert _ _ setup (by decide) _)
    (widen 0) start (allowed 0 (by omega))
  have pre : Bank (H 1) (startFiles F) := eq 0 ▸ setFit
  obtain ⟨rt,testFit⟩ := regular_run hf testPhase test_profile test_valid.2 test_dims _ (initial_good F)
    (auto_cert _ _ testPhase (by decide) _) (widen 1) pre (allowed 1 (by omega))
  have first : Bank (H 2) (hist.snap 0).m := by rw [hist.first]; exact eq 1 ▸ testFit
  have rb : initWidth K n≤B := by
    have ff := setup.factor_pos.trans setup_profile.2.2.1
    have p := Nat.mul_le_mul_right (H 0+grant n+1) ff
    have q := allowed 0 (by omega)
    have a := (init_radius n K).trans (widen 0)
    omega
  have step (i : ℕ) (hi : i<k) (bk : Bank (H (2*i+2)) (hist.snap i).m) :
      Run f B (limit scale n) cycleCode ((hist.snap i).m.pack n) ((hist.snap (i+1)).m.pack n) ∧
      Bank (H (2*(i+1)+2)) (hist.snap (i+1)).m := by
    let s := hist.snap i
    let ix : Fin (k+1) := ⟨i,by omega⟩
    have wt (o) : FitsAt n K 9 (s.w o) := weight_small s.convex (hist.den ix).1 (checkpoint_den hist ix) o
    obtain ⟨r,x⟩ := regular_run hf stepPhase step_profile step_valid.2 step_dims s.m s.good
      (certify_step hf (normalized_sub hs) s (hist.on i hi) wt) (widen _) bk (allowed _ (by omega))
    have after : Good n (stepPhase.eval f s.m) := good_frame step_valid.1 step_dims (by decide) (by decide) s.good
    have nk := eq (2*i+2) ▸ x
    obtain ⟨q,y⟩ := regular_run hf testPhase test_profile test_valid.2 test_dims _ after
      (auto_cert _ _ testPhase (by decide) _) (widen (2*i+2+1)) nk (allowed _ (by omega))
    rw [hist.next i hi]
    have y' : Bank (H (2*i+2+1+1)) (advanceFiles F s.m) := eq (2*i+2+1) ▸ y
    exact ⟨bound_cycle r q,(by omega : 2*i+2+1+1=2*(i+1)+2) ▸ y'⟩
  have bank (i : ℕ) (hi : i≤k) : Bank (H (2*i+2)) (hist.snap i).m := by
    induction i with
    | zero => exact first
    | succ i ih => exact (step i hi (ih (Nat.le_of_succ_le hi))).2
  obtain ⟨last,_⟩ := regular_run hf output output_profile output_valid.2 output_dims _ (hist.snap k).good
    (auto_cert _ _ output (by decide) _) (widen _) (bank k le_rfl) (allowed _ (by omega))
  apply assemble hist (bound_head hf rb rs rt) (fun i hi ↦ (step i hi (bank i hi.le)).1)
  apply Run.limited last
  exact Cost.trans (limited _ n output_degrees) (limit_widen (by unfold scale; omega) n)

private theorem minimization : SchrijverMinimization :=
  minimization_from_cuts bitCoef 40 (fun _ _ _ hs hf _ hist ↦ cut_bound hs hf hist)

end Caller
end Tape

theorem main : Statement :=
  ⟨greedyBases, triangularExchange, supportReduction, integralElimination, progress,
    terminalOptimality, iterationBound, Tape.Caller.minimization⟩

end
end GroupOptimization.SchrijverSFM
