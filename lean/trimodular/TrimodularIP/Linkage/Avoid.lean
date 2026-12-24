import TrimodularIP.Linkage.Motion

/-! # Avoidance on minimizing faces (Lemma 6.3a) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {v e : Fin n → ℝ} {q : Fin n → ℤ}

omit [Fintype ι] in
theorem Moves.kernel (h : Moves D x e d) (hx : x ∈ fiber D I {i})
    (hd : Incident D i x d) (he : e ∈ Projection.kernel D I) : d ∈ Projection.kernel D I := by
  refine mem_kernel.mpr fun j hj ↦ ?_
  by_cases hji : j = i
  · subst j;exact hd.kernel
  exact (h j (by rw [position_apply,hx.2 _ hj];simp [bit,hji])).2 (mem_kernel.mp he j hj)

theorem position_bit (h : MassRows D F γ) (hr : PositionRay D r) (j : ι) :
    position D j (realVec r) = 0 ∨ position D j (realVec r) = 1 := by
  rw [position_apply,← realVec_mulVec]
  rcases hr.binary h.tu j with e|e <;> simp [e]

theorem Moves.zero (h : Moves D x (realVec q) d) (hm : MassRows D F γ)
    (hx : 0 ≤ realMat D *ᵥ x) (ho : Optimal D I c x)
    (hq : PositionRay D q) (he : realVec q ∈ Projection.kernel D I) (hz : c (realVec q) = 0)
    (hd : d ∈ Projection.kernel D I) (hb : Bounded D F d) : c d = 0 := by
  have hc := ho.tangent hx hd (fun i hi ↦ (h i hi).1)
  have hc' : 0 ≤ c (realVec q - d) := by
    apply ho.tangent hx ((Projection.kernel D I).sub_mem he hd)
    intro j hj
    rw [map_sub,sub_nonneg]
    rcases position_bit hm hq j with h₀|h₁
    · exact ((h j hj).2 h₀).le.trans h₀.ge
    rw [h₁]
    exact (abs_le.mp (hb.pos j)).2
  rw [map_sub,hz,zero_sub,neg_nonneg] at hc'
  exact le_antisymm hc' hc

theorem Moves.next (h : Moves D (realVec r) e d) (hm : MassRows D F γ)
    (hr : PositionRay D r) (hx : realVec r ∈ fiber D I {i})
    (hd : d ∈ Projection.kernel D I) (hb : Bounded D F d) :
    realVec r + d ∈ fiber D I {i} := by
  refine ⟨fun j ↦ ?_,fun j hj ↦ ?_⟩
  · change 0 ≤ position D j _
    rw [map_add]
    rcases position_bit hm hr j with h₀|h₁
    · rw [h₀,zero_add]
      exact (h j h₀).1
    rw [h₁]
    linarith [(abs_le.mp (hb.pos j)).1]
  rw [mulVec_add,Pi.add_apply,mem_kernel.mp hd _ hj,add_zero,hx.2 j hj]

theorem incident_avoid (h : LocalData D F γ I)
    (hr : PositionRay D r) (hinc : Incident D i (realVec r) d)
    (hp : Pivot D d j) (hd : d ∈ Projection.kernel D I)
    {k : κ} (hh : centered F k (realVec r) = 2/3) (hn : centered F k d < 0)
    (hne : ¬ Pivot D (realVec r + d) i) :
    ∀ l, position D l (realVec r) ≠ 0 → position D l d = 0 := by
  intro l hl
  have h₁ := (position_bit h.rows hr l).resolve_left hl
  obtain ⟨m,hm⟩ := (Reading.hit k).integral h hd hp
  have hP : centered F k d ≤ -1 := by
    have hneg : m < 0 := by exact_mod_cast (show (m:ℝ) < 0 by linarith)
    rw [hm]
    exact_mod_cast (show m ≤ -1 by omega)
  obtain ⟨a,ha⟩ := (Reading.pos l).integral h hd hp
  have hb := abs_le.mp ((hp.bound h.rows).pos l)
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by
    have hle : a ≤ 1 := by exact_mod_cast (show (a:ℝ) ≤ 1 by linarith)
    have hge : -1 ≤ a := by exact_mod_cast (show -1 ≤ (a:ℝ) by linarith)
    omega) with he|he|he
  · exfalso
    apply hne
    apply hinc.cancel (j := l) <;> simp [h₁,ha,he]
  · simp [ha,he]
  have hmin := hinc.neg.cancel (j := l) (by simp [h₁,ha,he]) (by simp [ha,he])
  have hu := abs_le.mp ((hmin.bound h.rows).hit k)
  rw [map_add,map_neg] at hu
  linarith

theorem disjoint_on_face (h : LocalData D F γ I) (hi : i ∈ I)
    (hr : IsLift D I i r) (ho : Optimal D I c (realVec r))
    {k : κ} (hun : ∀ y ∈ Lifts D I i, c y = c (realVec r) → centered F k y = 2/3)
    (hq : PositionRay D q) (he : realVec q ∈ kernel D I) (hz : c (realVec q) = 0)
    (hn : centered F k (realVec q) = -1) :
    Disjoint (support (D *ᵥ r)) (support (D *ᵥ q)) := by
  have hx := lift_mem h hr
  have hm : realVec r ∈ Lifts D I i := ⟨r,hr,rfl⟩
  obtain ⟨d,hinc,hmv,hp,j,hj,hj'⟩ := incident (pivot_lift h hi hm) (e := realVec q)
    (mem_kernel.mp he i hi) (fun j _ ↦ hq.nonneg j)
    (show centered F k (realVec q) < 0 by linarith)
  have hd := hmv.kernel hx hinc he
  have hdj := hinc.step hj'
  have hb := hdj.bound h.rows
  have hc := hmv.zero h.rows hx.1 ho hq he hz hd hb
  have hh := hun _ hm rfl
  have hne : ¬ Pivot D (realVec r + d) i := by
    intro hnext
    have heq := hun _ (hnext.lift h hi (hmv.next h.rows hr.1 hx hd hb))
      (by simp [hc])
    rw [map_add] at heq
    linarith
  have hav := incident_avoid h hr.1 hinc hdj hd hh hp hne
  have hsub (l : ι) (hl : position D l (realVec q) = 0) : position D l d = 0 := by
    by_cases hs : position D l (realVec r) = 0
    · exact (hmv l hs).2 hl
    exact hav l hs
  have hjq : position D j (realVec q) = 1 := (position_bit h.rows hq j).resolve_left
    fun hz ↦ one_ne_zero (hj'.symm.trans (hsub j hz))
  have heq := (pivot_ray h.rows hq hjq).eq hsub
  rw [hj',one_smul] at heq
  rw [heq] at hav
  apply Set.disjoint_left.mpr
  intro l hrl hql
  have hs : position D l (realVec r) ≠ 0 := by
    rw [position_apply,← realVec_mulVec];simpa using hrl
  have := hav l hs
  rw [position_apply,← realVec_mulVec] at this
  exact hql (by simpa using this)

theorem disjoint_lift (h : LocalData D F γ I) (hi : i ∈ I) (hr : IsLift D I i r)
    {k : κ} (hun : Universal D I (centered F k) i)
    (hq : PositionRay D q) (he : realVec q ∈ kernel D I)
    (hn : centered F k (realVec q) = -1) :
    Disjoint (support (D *ᵥ r)) (support (D *ᵥ q)) := by
  refine disjoint_on_face (c := 0) h hi hr (fun _ _ _ ↦ le_rfl) ?_ hq he rfl hn
  rintro _ ⟨s,hs,rfl⟩ _
  exact hun s hs

end GroupOptimization.TrimodularIP.Linkage
