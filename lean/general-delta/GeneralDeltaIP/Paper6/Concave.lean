import GeneralDeltaIP.Paper6.Exchange

/-! # Concave proximity and attainment, Lemma 6.2(2)

The exchange for an arbitrary point of the fiber weakly increases its
reward. To see attainment without assuming compactness of the original
box, use injectivity of A and finiteness of the integer image near Av. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP Finset GroupConstrainedIP Circuits
open GroupConstrainedIP.MinorBounds

variable {m n Δ : ℕ} {A : Mat ℤ m n} {G : Type} [AddCommGroup G]

private theorem concavePair {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {a b x y : ℝ} (hx : x ∈ Set.uIcc a b) (he : x+y = a+b) :
    f a + f b ≤ f x + f y := by
  rw [← segment_eq_uIcc] at hx
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  have ye : y = t • a + s • b := by
    simp only [smul_eq_mul] at he ⊢
    linear_combination he - (a+b)*hst
  have h₁ := hf.2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
  have h₂ := hf.2 (Set.mem_univ a) (Set.mem_univ b) ht hs ((add_comm _ _).trans hst)
  rw [ye]
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  linear_combination h₁ + h₂ - (f a + f b)*hst

private theorem nearFinite (h : BlockBound A Δ) (φ : Vec ℤ n →+ G) (v : Vec ℝ n) :
    {z | Near A Δ φ v z}.Finite := by
  let R := ((n + Nat.card φ.range - 1 : ℕ) : ℝ) * Δ
  let a := realMat A *ᵥ v
  let l := fun i ↦ ⌊a i - R⌋
  let u := fun i ↦ ⌈a i + R⌉
  have inj : Function.Injective A.mulVec := by
    intro x y he
    apply realVec_injective
    apply mulVec_injective_iff.mpr h.full
    rw [← realVec_mulVec,← realVec_mulVec,he]
  apply Set.Finite.of_finite_image (f := A.mulVec) _ inj.injOn
  refine (Set.finite_Icc l u).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  have B (i) : -R < (((A *ᵥ z) i : ℤ) : ℝ) - a i ∧
      (((A *ᵥ z) i : ℤ) : ℝ) - a i < R := by
    have b := hz i
    change |(realMat A *ᵥ (realVec z - v)) i| < R at b
    rw [mulVec_sub,← realVec_mulVec,Pi.sub_apply,realVec_apply,abs_lt] at b
    exact b
  exact ⟨fun i ↦ (Int.cast_le (R := ℝ)).mp
    ((Int.floor_le (a i - R)).trans (by linarith [(B i).1])),
    fun i ↦ (Int.cast_le (R := ℝ)).mp
      (le_trans (by linarith [(B i).2]) (Int.le_ceil (a i + R)))⟩

theorem concaveProximity : ConcaveProximity := by
  intro m n Δ A h G add fin φ α S hS c f hf P F Y v hv hopt hne
  classical
  let T := {z | Y z ∧ Near A Δ φ v z}
  have improve (z) (hz : Y z) : ∃ w ∈ T, F (intVec ℝ z) ≤ F (intVec ℝ w) := by
    obtain ⟨d,hd,hn,hbox⟩ := realExchange A h φ v z
    have hvd : P (v + intVec ℝ d) :=
      fun i ↦ (hS i).uIcc_subset (hv i) (hz.1 i) (hbox i).1
    have hzd : P (intVec ℝ (z-d)) :=
      fun i ↦ (hS i).uIcc_subset (hv i) (hz.1 i) (hbox i).2
    refine ⟨z-d,⟨⟨hzd,by rw [map_sub,hd,sub_zero,hz.2]⟩,hn⟩,?_⟩
    have sub : intVec ℝ (z-d) = intVec ℝ z - intVec ℝ d := by ext; simp [intVec]
    have pair (i) := concavePair (hf i) (hbox i).1
      (y := (realMat A *ᵥ intVec ℝ (z-d)) i) (by
        rw [sub,mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply]
        ring)
    have le := sum_le_sum (s := univ) fun i _ ↦ pair i
    rw [sum_add_distrib,sum_add_distrib] at le
    have ub := hopt _ hvd
    unfold F reward at ub ⊢
    rw [dotProduct_add] at ub
    have lin : c ⬝ᵥ intVec ℝ (z-d) = c ⬝ᵥ intVec ℝ z - c ⬝ᵥ intVec ℝ d := by
      rw [sub,dotProduct_sub]
    rw [lin]
    linarith
  have ht : T.Finite := (nearFinite h φ v).subset fun _ hy ↦ hy.2
  obtain ⟨z,hz⟩ := hne
  obtain ⟨w,hw,_⟩ := improve z hz
  obtain ⟨x,hx,best⟩ := ht.toFinset.exists_max_image (fun y ↦ F (intVec ℝ y))
    ⟨w,ht.mem_toFinset.mpr hw⟩
  obtain ⟨hy,hn⟩ := ht.mem_toFinset.mp hx
  refine ⟨x,hy,fun y hY ↦ ?_,hn⟩
  obtain ⟨b,hb,le⟩ := improve y hY
  exact le.trans (best b (ht.mem_toFinset.mpr hb))

end GroupOptimization.GeneralDeltaIP.Paper.S6
