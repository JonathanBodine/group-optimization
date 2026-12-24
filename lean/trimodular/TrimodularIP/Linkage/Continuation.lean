import TrimodularIP.Linkage.Under

/-! # Continuation from an exposing cost to a certificate

Use the infimum of successful positive perturbation parameters. Near it,
every minimizing selection still minimizes at the limit parameter. An
improving direction with positive certificate slope gives strict improvement
there as well, so the infimum is zero. This avoids any subsequence choices. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

open Filter Topology

omit [Fintype ι] in
theorem Generic.neg (hg : Generic D c) : Generic D (-c) :=
  fun Z he ↦ hg Z fun y hy ↦ neg_eq_zero.mp (he y hy)

omit [Fintype ι] in
theorem perturb_sub (P c : Form n) (s t : ℝ) :
    P + (s-t) • c = P + s • c + t • (-c) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
theorem perturb_add (P c : Form n) (s t : ℝ) :
    P + s • c = P + t • c + (s-t) • c := by
  rw [add_assoc,← add_smul,show t+(s-t) = s by ring]

variable [Fintype τ]

def Active (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (p : τ → ι) (P c : Form n) : Set ℝ :=
  {s | 0 < s ∧ Generic D (P + s • c) ∧ Under D I p (P + s • c)}

theorem earlier (h : LocalData D F γ I) (hg : Generic D c) {s : ℝ} (hs : 0 < s)
    (hu : Under D I p (P + s • c)) : ∃ t ∈ Active D I p P c, t < s := by
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < s :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)
  obtain ⟨t,⟨⟨hu',hg'⟩,ht⟩,hp⟩ := ((((hu.change h (-c)).and
    (hg.neg.change (P + s • c))).and hlt).and self_mem_nhdsWithin).exists
  exact ⟨s-t,⟨sub_pos.mpr ht,by rw [perturb_sub];exact hg',by rw [perturb_sub];exact hu'⟩,
    sub_lt_self _ (show 0 < t from hp)⟩

theorem active_nonempty (h : LocalData D F γ I) (hg : Generic D c) (hu : Under D I p c)
    (P : Form n) : (Active D I p P c).Nonempty := by
  obtain ⟨t,hu',ht⟩ := ((hu.change h P).and self_mem_nhdsWithin).exists
  have ht' := inv_pos.mpr (show 0 < t from ht)
  have hu'' := hu'.scale ht'
  rw [smul_add,smul_smul,inv_mul_cancel₀ (show 0 < t from ht).ne',one_smul,add_comm] at hu''
  obtain ⟨s,hs,_⟩ := earlier h hg ht' hu''
  exact ⟨s,hs⟩

theorem Selected.under (h : LocalData D F γ I) (hs : Selected D I p u P)
    (hfeas : 0 ≤ realMat D *ᵥ ((∑ t, u t) - d)) (hd : d ∈ kernel D I)
    (hpos : 0 < P d) : Under D I p P := by
  refine ⟨_,⟨hfeas,fun i hi ↦ ?_⟩,fun v hv ↦ ?_⟩
  · rw [mulVec_sub,Pi.sub_apply,mem_kernel.mp hd i hi,sub_zero]
    exact (hs.1.sum_mem h univ).2 i hi
  · rw [map_sub]
    exact (sub_lt_self _ hpos).trans_le (hs.cheaper h v hv)

omit [Fintype ι] in
theorem combine_free (hf : Free D I P) (hc : Increasing D c) {s : ℝ} (hs : 0 ≤ s) :
    Free D I (P + s • c) := fun y hy ↦
  add_nonneg (hf y hy) (mul_nonneg hs (hc y hy.1))

/-- A uniform slope bound on improving directions yields an improvement
already at the limiting cost. -/
theorem continuation (h : LocalData D F γ I) (hp : ∀ t, p t ∈ I) (hi : Injective p)
    (hf : Free D I P) (hg : Generic D c) (hc : Increasing D c) (hu : Under D I p c)
    (step : ∀ f, Generic D f → Under D I p f → ∀ u, Selected D I p u f →
      ∃ d, 0 ≤ realMat D *ᵥ ((∑ t, u t)-d) ∧ d ∈ kernel D I ∧ 0 < f d ∧ 1 ≤ P d) :
    Under D I p P := by
  let A := Active D I p P c
  let a := sInf A
  have hn : A.Nonempty := active_nonempty h hg hu P
  have hzero : 0 ∈ lowerBounds A := fun _ hs ↦ hs.1.le
  have ha : 0 ≤ a := le_csInf hn (fun _ hs ↦ hzero hs)
  have hal (s : ℝ) (hs : s ∈ A) : a < s := by
    obtain ⟨t,ht,hlt⟩ := earlier h hg hs.1 hs.2.2
    exact lt_of_le_of_lt (csInf_le ⟨0,hzero⟩ ht) hlt
  have hfa := combine_free hf hc ha
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (small_refine h hfa c)
  have hex : ∃ s ∈ A, s < a+b := by
    by_contra! hno
    exact (lt_add_of_pos_right a (show 0 < b from hb)).not_ge (le_csInf hn hno)
  obtain ⟨s,hs,hlt⟩ := hex
  have has := hal s hs
  obtain ⟨u,hsel⟩ := selectLifts h hp hi (combine_free hf hc hs.1.le)
  have hsa : Selected D I p u (P + a • c) := by
    refine ⟨hsel.1,hfa,fun t ↦ ?_⟩
    have hbest : Best D I (P + s • c) (p t) (u t) := ⟨hsel.1.lifts t,hsel.2.2 t⟩
    rw [perturb_add P c s a] at hbest
    exact (hb' (show s-a ∈ Set.Ioo 0 b from ⟨by linarith,by linarith⟩)
      (p t) (hp t) _ hbest).2
  obtain ⟨d,hd,hk,hsd,hpd⟩ := step _ hs.2.1 hs.2.2 _ hsel
  have had : 0 < (P + a • c) d := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hsd ⊢
    rcases le_total 0 (c d) with hcd|hcd <;> nlinarith
  have hu' := hsa.under h hd hk had
  rcases ha.eq_or_lt with he|hlt'
  · simpa [← he] using hu'
  · obtain ⟨t,ht,ht'⟩ := earlier h hg hlt' hu'
    exact (hal _ ht).not_ge ht'.le |>.elim

end GroupOptimization.TrimodularIP.Linkage
