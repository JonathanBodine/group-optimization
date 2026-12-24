import TrimodularIP.Caps.Strict

/-! # Choosing a first tie in the direction of a prescribed free cost -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {i j k : ι} {p : τ → ι} {c P : Form n} {a b : τ} {v : τ → Fin n → ℝ}


open Filter Topology

theorem separateCost (h : LocalData D F γ I) (hc : Free D I c) (W : Finset (Fin n → ℝ)) :
    ∃ f : Form n, Free D I f ∧ (∀ x ∈ W, 0 < c x → 0 < f x) ∧ Set.InjOn f W := by
  let A := (W ×ˢ W).image fun z ↦ z.1 - z.2
  obtain ⟨g,hg,_,hsep⟩ := perturbWithin D Set.univ A
  have sep (x y : W) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (c+t • g) x.val = (c+t • g) y.val → x.val = y.val := by
    by_cases he : x.val = y.val
    · simp [he]
    have hn : ¬ Fixed D Set.univ (x.val-y.val) := by
      intro hz
      apply he
      apply sub_eq_zero.mp
      apply h.rows.rounding.injective
      rw [mulVec_zero]
      exact funext fun j ↦ hz j (Set.mem_univ _)
    have hw := hsep _ (mem_image.mpr ⟨(x.val,y.val),
      mem_product.mpr ⟨x.property,y.property⟩,rfl⟩) hn
    exact (avoid_change _ (Or.inr hw : c (x.val-y.val) ≠ 0 ∨ _)).mono fun _ hz hxy ↦
      False.elim (hz (by rw [map_sub,hxy,sub_self]))
  have pos (x : W) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c x.val → 0 < (c+t • g) x.val := by
    by_cases hx : 0 < c x.val
    · exact (small_change x.val c g (Ioi_mem_nhds hx)).mono fun _ hs _ ↦ hs
    simp [hx]
  obtain ⟨t,⟨hs,hp⟩,ht⟩ := (((eventually_all.mpr fun x ↦ eventually_all.mpr (sep x)).and
    (eventually_all.mpr pos)).and self_mem_nhdsWithin).exists
  exact ⟨_,combine_free hc hg (show 0 < t from ht).le,fun x hx ↦ hp ⟨x,hx⟩,
    fun x hx y hy ↦ hs ⟨x,hx⟩ ⟨y,hy⟩⟩

variable [Fintype τ]

def candidates (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (p : τ → ι) (u : τ → Fin n → ℝ)
    (P : Form n) : Set (Fin n → ℝ) :=
  {z | ∃ t, ∃ y ∈ Lifts D I (p t), 0 < gain P (u t) y ∧ normalized P (u t) y = z}

theorem tidy (h : LocalData D F γ I) (hg : Generic D c) (hu : Selected D I p u c) (P : Form n) :
    ∃ f : Form n, Free D I f ∧
      (∀ t, ∀ x ∈ Lifts D I (p t), x ≠ u t → f (u t) < f x) ∧
      Set.InjOn f (candidates D I p u P) := by
  have fin (t : τ) : (Lifts D I (p t)).Finite := (finite_lifts h _).image realVec
  let A := univ.biUnion fun t ↦ (fin t).toFinset.image (normalized P (u t))
  let B := univ.biUnion fun t ↦ (fin t).toFinset.image (fun y ↦ y-u t)
  obtain ⟨f,hf,hp,hs⟩ := separateCost h hu.2.1 (A ∪ B)
  refine ⟨f,hf,?_,hs.mono ?_⟩
  · intro t x hx hn
    have he := genericStrict h hg ⟨hu.1.lifts t,hu.2.2 t⟩ hx hn
    exact sub_pos.mp (by rw [← map_sub];apply hp _ (mem_union_right A
      (mem_biUnion.mpr ⟨t,mem_univ _,mem_image.mpr ⟨x,by simpa using hx,rfl⟩⟩));simpa)
  rintro _ ⟨t,y,hy,_,rfl⟩
  exact mem_union_left B (mem_biUnion.mpr ⟨t,mem_univ _,mem_image.mpr ⟨y,by simpa using hy,rfl⟩⟩)

theorem firstTie (h : LocalData D F γ I) (hg : Generic D c) (hu : Selected D I p u c)
    (hs : Separate D u) (hf : Free D I P) (hn : (candidates D I p u P).Nonempty) :
    ∃ f : Form n, Free D I f ∧ ∃ t, ∃ y ∈ Lifts D I (p t),
      P y < P (u t) ∧ Lower D I f (p t) (f y) ∧
      ∀ s, s ≠ t → ∀ z ∈ Lifts D I (p s), Lower D I f (p s) (f z) → z = u s := by
  obtain ⟨g,hg',hlt,hsep⟩ := tidy h hg hu P
  have fin : (candidates D I p u P).Finite := by
    apply (Set.finite_iUnion fun t ↦ (((finite_lifts h (p t)).image realVec).image
      (normalized P (u t)))).subset
    rintro _ ⟨t,y,hy,_,rfl⟩
    exact Set.mem_iUnion.mpr ⟨t,y,hy,rfl⟩
  obtain ⟨_,⟨t,y,hy,hy',rfl⟩,hm⟩ := Set.exists_min_image _ g fin hn
  let r := g (normalized P (u t) y)
  have hp : 0 < r := by
    unfold r
    rw [normalized,map_smul,smul_eq_mul,map_sub]
    exact mul_pos (inv_pos.mpr hy') (sub_pos.mpr (hlt t y hy
      (by rintro rfl; simp [gain] at hy')))
  let f := g + r • P
  have hfree : Free D I f := fun x hx ↦ add_nonneg (hg' x hx) (mul_nonneg hp.le (hf x hx))
  have ratio (s z) (hz : 0 < gain P (u s) z) :
      g (normalized P (u s) z) = (g z-g (u s)) / gain P (u s) z := by
    rw [normalized,map_smul,smul_eq_mul,map_sub,div_eq_mul_inv,mul_comm]
  have eq (s z) : f z - f (u s) = (g z - g (u s)) - r * gain P (u s) z := by
    simp only [f,gain,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul];ring
  have lo (s z) (hz : z ∈ Lifts D I (p s)) (hne : z ≠ u s) (hle : f z ≤ f (u s)) :
      s = t ∧ f z = f (u s) := by
    have hb := sub_pos.mpr (hlt s z hz hne)
    have hs' : 0 < gain P (u s) z := by
      by_contra! h'
      linarith only [eq s z,hb,hle,mul_nonpos_of_nonneg_of_nonpos hp.le h']
    have hc : normalized P (u s) z ∈ candidates D I p u P := ⟨s,z,hz,hs',rfl⟩
    have hl : r ≤ g (normalized P (u s) z) := hm _ hc
    rw [ratio s z hs',le_div_iff₀ hs'] at hl
    have he : g z - g (u s) = r * gain P (u s) z := by linarith only [hl,hle,eq s z]
    exact ⟨distinctMoves h hf hu.1 hs hz hy hs' hy' (hsep hc ⟨t,y,hy,hy',rfl⟩
      (by rw [ratio s z hs',he,mul_div_cancel_right₀ _ hs'.ne'])),by linarith only [he,eq s z]⟩
  refine ⟨f,hfree,t,y,hy,sub_pos.mp hy',?_,fun s hst z hz hl ↦ ?_⟩
  · have he : f y = f (u t) := by
      have h₁ : r = _ := ratio t y hy'
      rw [eq_div_iff hy'.ne'] at h₁
      linarith only [h₁,eq t y]
    rw [he]
    apply (lift_lower h (hu.1.inside t) hfree).mpr
    intro w hw
    by_contra! hl
    exact hl.ne (lo t _ ⟨w,hw,rfl⟩ (by rintro he;rw [he] at hl;exact hl.false) hl.le).2
  by_contra hn
  exact hst (lo _ _ hz hn (hl _ (liftFiber h (hu.1.lifts s)))).1

end GroupOptimization.TrimodularIP.Caps
