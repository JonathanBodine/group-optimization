import TrimodularIP.Sites.Six

/-! # Projected endpoints at a fixed half-integral site -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

open GroupOptimization.TrimodularIP.Positive

variable [Fintype κ] {h : LocalData D F γ I} {p i j k : ι} {q : Index ι κ → ℤ}

variable {a w : ι → ℝ}

/-- Along an admitted direction a failed half-step has a first blocking row. -/
theorem firstBlock (h : LocalData D F γ I) (ha : Feasible D F I a)
    (hw : Admitted h a w) (hn : ¬ Feasible D F I (a + (1/2:ℝ) • w)) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ Feasible D F I (a + t • w) ∧
      ∃ q, Cancellation D F I q ∧ 0 < normal h q ⬝ᵥ w ∧
        normal h q ⬝ᵥ (a + t • w) = beta q := by
  rw [feasible_iff h] at ha hn
  push Not at hn
  obtain ⟨r,hr,he⟩ := hn
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at he
  let S := (finite_cancellations h).toFinset.filter fun q ↦ 0 < normal h q ⬝ᵥ w
  have mem (q) : q ∈ S ↔ Cancellation D F I q ∧ 0 < normal h q ⬝ᵥ w := by simp [S]
  have rs := (mem r).mpr ⟨hr,by linarith [ha r hr]⟩
  let f := fun q ↦ (beta q - normal h q ⬝ᵥ a) / (normal h q ⬝ᵥ w)
  obtain ⟨q,hq,hmin⟩ := S.exists_min_image f ⟨r,rs⟩
  obtain ⟨hq',hp⟩ := (mem q).mp hq
  refine ⟨f q,div_pos (sub_pos.mpr ((ha q hq').lt_of_ne fun e ↦
    hp.not_ge (hw q hq' e))) hp, (hmin r rs).trans_lt ?_, ?_, q,hq',hp,?_⟩
  · apply (div_lt_iff₀ ((mem r).mp rs).2).mpr
    linarith
  · rw [feasible_iff h]
    intro s hs
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    rcases le_or_gt (normal h s ⬝ᵥ w) 0 with hd|hd
    · have hnn : 0 ≤ f q := div_nonneg (sub_nonneg.mpr (ha q hq')) hp.le
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hnn hd)).trans (ha s hs)
    linarith [(le_div_iff₀ hd).mp (hmin s ((mem s).mpr ⟨hs,hd⟩))]
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  unfold f
  rw [div_mul_cancel₀ _ hp.ne',add_sub_cancel]

/-- A projected vertex with one half-integral site is on the half grid throughout. -/
theorem halfGrid (h : LocalData D F γ I) (hp : p ∈ I) (ha : a p = 1/2)
    (hf : Feasible D F I a) (hv : ProjectedVertex D F Set.univ I a)
    (hi : i ∈ I) (hi' : 0 < a i) : 1/2 ≤ a i := by
  obtain ⟨v,hv',ho⟩ := project_vertex h hf hv
  have he := (ho p hp).trans ha
  obtain ⟨m,hc⟩ := chart_exists h.rows hv' (by
    rintro ⟨r,rfl,_⟩
    rw [← realVec_mulVec,realVec_apply] at he
    have : (2:ℤ) * (D *ᵥ r) p = 1 := by exact_mod_cast (show 2 * ((D *ᵥ r) p : ℝ) = 1 by linarith)
    omega)
  rcases hc.prime with rfl|rfl
  · obtain ⟨l,hl⟩ := hc.grid (.inl i)
    rw [read_old,ho i hi] at hl
    norm_num at hl
    have hpos : 0 < l := by exact_mod_cast (show (0:ℝ) < l by linarith)
    linarith [(show (1:ℝ) ≤ l by exact_mod_cast (show 1 ≤ l by omega))]
  obtain ⟨l,hl⟩ := hc.grid (.inl p)
  rw [read_old,he] at hl
  norm_num at hl
  have : (2:ℤ) * l = 3 := by exact_mod_cast (show 2 * (l:ℝ) = 3 by linarith)
  omega


/-- Any projected row binding at a midpoint binds at each of its summands. -/
theorem tightMidpoint (h : LocalData D F γ I) (hx : InQ3 D F x) (hy : InQ3 D F y)
    (he : ∀ l ∈ I, (realMat D *ᵥ x) l + (realMat D *ᵥ y) l = 2 * a l)
    (q : Index ι κ → ℤ) (hq : Cancellation D F I q) (ht : normal h q ⬝ᵥ a = beta q) :
    normal h q ⬝ᵥ (realMat D *ᵥ x) = beta q := by
  have lim (z) (hz : InQ3 D F z) := (feasible_iff h (realMat D *ᵥ z)).mp
    ⟨_,hz,fun _ _ ↦ rfl⟩ q hq
  have ho : Over D I (x+y) ((2:ℝ) • a) := by
    intro i hi
    rw [mulVec_add,Pi.add_apply,he i hi,Pi.smul_apply,smul_eq_mul]
  have hsum := over_dot h ho q
  rw [mulVec_add,dotProduct_add,dotProduct_smul,smul_eq_mul,ht] at hsum
  linarith [lim x hx,lim y hy]

end GroupOptimization.TrimodularIP.Caps
