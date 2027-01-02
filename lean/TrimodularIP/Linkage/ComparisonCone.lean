import TrimodularIP.Linkage.LiftIntervals
import TrimodularIP.Linkage.Simultaneous

/-! # Paths preserving the strict comparisons of a fixed cost (§6)

The endpoint and breakpoint perturbations preserve strict inequalities
between lifts. On tied pairs the perturbing cost decides the comparison.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Filter Topology
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {a b P : Form n} {W : Finset (Fin n → ℝ)} {h : LocalData D F γ I}

def PreservesOrder (W : Finset (Fin n → ℝ)) (P a : Form n) : Prop :=
  ∀ x ∈ W, 0 < P x → 0 < a x

theorem PreservesOrder.mix (ga : PreservesOrder W P a) (gb : PreservesOrder W P b)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : PreservesOrder W P (Mix a b t) := by
  intro x hx hp
  change 0 < (1-t) * a x + t * b x
  rcases ht.1.eq_or_lt with he|he
  · simpa [← he] using ga x hx hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ga x hx hp).le)
    (mul_pos he (gb x hx hp))

theorem PreservesOrder.refines (g : PreservesOrder (liftTieSet D I h) P a)
    (hp : Free D I P) : Refines D I a P := by
  intro i hi x hx
  refine ⟨hx.1,(lift_lower h hi hp).mpr fun r hr ↦ ?_⟩
  by_contra! hlt
  have hn : x ≠ realVec r := fun he ↦ hlt.ne (congrArg P he.symm)
  have hw := (mem_liftTieSet h (z := x - realVec r)).mpr
    ⟨i,hi,x,hx.1,_,⟨r,hr,rfl⟩,hn,rfl⟩
  have hh := g _ hw (by rw [map_sub]; exact sub_pos.mpr hlt)
  rw [map_sub,sub_pos] at hh
  exact hh.not_ge (hx.2 _ (lift_mem h hr))

/-- A small positive perturbation preserves strict comparisons in W and
breaks ties in V using a. The final identity also applies outside V. -/
theorem strictPerturb (hp : Free D I P) (ga : Generic D a) (pa : PositiveOnE D I a)
    (W V : Finset (Fin n → ℝ)) (ha : ∀ x ∈ V, x ≠ 0 → a x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Generic D (P + t • a) ∧ PositiveOnE D I (P + t • a) ∧
      (∀ x ∈ V, x ≠ 0 → (P + t • a) x ≠ 0) ∧ PreservesOrder W P (P + t • a) ∧
      ∀ x, P x = 0 → (P + t • a) x = t * a x := by
  have avoid (x : V) : ∀ᶠ t : ℝ in 𝓝[>] 0, x.val ≠ 0 → (P + t • a) x.val ≠ 0 := by
    by_cases hx : x.val = 0
    · simp [hx]
    exact (avoid_change _ (Or.inr (ha _ x.property hx) :
      P x.val ≠ 0 ∨ a x.val ≠ 0)).mono fun _ hv _ ↦ hv
  have keep (x : W) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < P x.val → 0 < (P + t • a) x.val := by
    by_cases hx : 0 < P x.val
    · exact (small_change x.val P a (Ioi_mem_nhds hx)).mono fun _ hv _ ↦ hv
    simp [hx]
  obtain ⟨t,⟨⟨hg,hn⟩,ho⟩,ht⟩ := ((((ga.change P).and (eventually_all.mpr avoid)).and
    (eventually_all.mpr keep)).and self_mem_nhdsWithin).exists
  refine ⟨t,ht,hg,?_,fun x hx ↦ hn ⟨x,hx⟩,fun x hx ↦ ho ⟨x,hx⟩,?_⟩
  · intro x hx hne
    exact add_pos_of_nonneg_of_pos (hp x hx) (mul_pos (show 0 < t from ht) (pa x hx hne))
  intro x hx
  simp [hx]

/-- Both segments remain inside the same strict-comparison region.
Choose a perturbation avoiding the additional hyperplanes of both
endpoints, then move it close enough to P to preserve all comparisons. -/
theorem orderedPath (h : LocalData D F γ I) (W : Finset (Fin n → ℝ)) (a b : Form n)
    {P : Form n} (hp : Free D I P) (ga : Generic D a) (gb : Generic D b)
    (pa : PositiveOnE D I a) (pb : PositiveOnE D I b)
    (ha : ∀ x ∈ W, a x ≠ 0) (hb : ∀ x ∈ W, b x ≠ 0)
    (oa : PreservesOrder W P a) (ob : PreservesOrder W P b) :
    ∃ c, PreservesOrder W P c ∧ TieSegment D I W a c ∧ TieSegment D I W c b ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, PreservesOrder W P (Mix a c t) ∧
        PreservesOrder W P (Mix c b t) := by
  let V := W ∪ tieTests W a ∪ tieTests W b
  obtain ⟨d,gd,pd,hd⟩ := positive_generic_avoiding h.rows ga pa V
  obtain ⟨s,_,gc,pc,hc,oc,_⟩ := strictPerturb hp gd pd W V hd
  let c := P + s • d
  have hn (x) (hx : x ∈ W) : c x ≠ 0 :=
    hc x (by simp [V,hx]) (by rintro rfl; exact ha _ hx (map_zero _))
  refine ⟨c,oc,⟨ga,gc,fun x hx ↦ ⟨ha x hx,hn x hx⟩,fun t ht ↦
    ⟨pa.mix pc ht,simple_segment ha (fun z hz ↦ hc z (by simp [V,hz])) t⟩⟩,
    ⟨gc,gb,fun x hx ↦ ⟨hn x hx,hb x hx⟩,fun t ht ↦ ⟨pc.mix pb ht,?_⟩⟩,
    fun _ ht ↦ ⟨oa.mix oc ht,oc.mix ob ht⟩⟩
  rw [show Mix c b t = Mix b c (1-t) by unfold Mix; rw [sub_sub_cancel,add_comm]]
  exact simple_segment hb (fun z hz ↦ hc z (by simp [V,hz])) _

end GroupOptimization.TrimodularIP.Linkage
