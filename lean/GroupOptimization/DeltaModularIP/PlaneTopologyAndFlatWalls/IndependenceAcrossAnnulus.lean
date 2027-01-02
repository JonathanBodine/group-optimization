import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BricksInRectangles
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ExposedLinearFormsHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.IndependenceAcrossAnnulusHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.SplitsAndComponents

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Binary (restrictCoords mem_sectionSpace)
open Shared.QuotientDevice (block_iff)
open Shared.Clique.Pasting (dot_eq dot_cut)

variable {p b α : ℕ} {A : Central p b α}

private def independenceAcrossAnnulus_aux_mask (A : Central p b α) (c : ℝ × ℝ) (r : ℝ) :=
  ⋃ u ∈ ballSites A.Hc.h c r, A.Hc.owns u

private theorem independenceAcrossAnnulus_aux_masked (A : Central p b α)
    (c : ℝ × ℝ) (r : ℝ) (a : A.Vtx → ZMod 2) {u : Point} {v : A.Vtx}
    (hv : v ∈ A.Hc.owns u) :
    (independenceAcrossAnnulus_aux_mask A c r).indicator a v =
      if ‖coord u - c‖ ≤ r then a v else 0 := by
  split
  next h => exact Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨u,⟨hv.1,h⟩,hv⟩) _
  next h =>
    apply Set.indicator_of_notMem
    intro he
    obtain ⟨w,hw,hv'⟩ := Set.mem_iUnion₂.mp he
    have eq := independenceAcrossAnnulus_aux_owns _ hv hv'
    subst w
    exact h hw.2

private theorem independenceAcrossAnnulus_aux_primal (A : Central p b α) (c : ℝ × ℝ)
    (r R : ℝ) (le : r ≤ R) :
    let U : Region := ⟨c,some r,R⟩
    Splits (proj A.checkV (inside A U ∪ outside A U)) (Subtype.val ⁻¹' inside A U) := by
  intro U
  apply (exposedLinearForms_aux_split _ _).mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (independenceAcrossAnnulus_aux_mem A x).mp hx
  let b := (independenceAcrossAnnulus_aux_mask A c r).indicator a
  obtain ⟨w,hw⟩ := independenceAcrossAnnulus_aux_solve A b
  let y := (inside A U).piecewise x ((outside A U).piecewise 0 w)
  refine ⟨y,independenceAcrossAnnulus_aux_paste A y b ?_,?_⟩
  · intro e
    have same (f) (h : A.loc f = A.loc e) :
        (f ∈ inside A U ↔ e ∈ inside A U) ∧ (f ∈ outside A U ↔ e ∈ outside A U) := by
      simp only [inside,outside,Set.mem_ofPred_eq,h,and_self]
    by_cases hi : e ∈ inside A U
    · refine ⟨x,a,ha,fun f h ↦ Set.piecewise_eq_of_mem _ _ _ ((same f h).1.mpr hi),?_⟩
      intro v hv
      obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
      obtain ⟨s,eq,sub⟩ := hi
      obtain rfl : r = s := Option.some.inj eq
      exact (independenceAcrossAnnulus_aux_masked A c _ _ hv).trans (ite_eq_left (sub hu).2)
    by_cases ho : e ∈ outside A U
    · refine ⟨0,0,independenceAcrossAnnulus_aux_zero A,
        fun f h ↦ by simp [y,mt (same f h).1.mp hi,(same f h).2.mpr ho],?_⟩
      intro v hv
      obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
      exact (independenceAcrossAnnulus_aux_masked A c _ _ hv).trans (ite_eq_right
        (fun h ↦ Set.disjoint_left.mp ho hu ⟨hv.1,h.trans le⟩))
    exact ⟨w,b,hw,fun f h ↦ by simp [y,mt (same f h).1.mp hi,mt (same f h).2.mp ho],
      Set.eqOn_refl _ _⟩
  funext e
  by_cases he : e.val ∈ inside A U
  · rw [Set.indicator_of_mem (show e ∈ Subtype.val ⁻¹' inside A U from he)]
    exact Set.piecewise_eq_of_mem _ _ _ he
  rw [Set.indicator_of_notMem (show e ∉ Subtype.val ⁻¹' inside A U from he)]
  change y e.val = 0
  simp [y,he,e.property.resolve_left he]

private theorem independenceAcrossAnnulus_aux_trim (A : Central p b α) (c : ℝ × ℝ)
    (r R : ℝ) (wide : 2 * (α : ℝ) < R - r)
    (x : A.R → ZMod 2) (a : A.Vtx → ZMod 2) (ha : independenceAcrossAnnulus_aux_reads A x a)
    (hz : ∀ e, e ∉ inside A ⟨c,some r,R⟩ → e ∉ outside A ⟨c,some r,R⟩ → x e = 0)
    (vanish : ∀ u ∈ (Region.mk c (some r) R).points A.Hc.h,
      ∀ v ∈ A.Hc.owns u, a v = 0) :
    (inside A ⟨c,some r,R⟩).indicator x ∈ A.checkV := by
  let m := (r+R)/2
  have le : r ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) α]
  let U : Region := ⟨c,some r,R⟩
  let b := (independenceAcrossAnnulus_aux_mask A c m).indicator a
  apply independenceAcrossAnnulus_aux_paste A _ b
  intro e
  by_cases h : ∃ u ∈ A.loc e, ‖coord u - c‖ ≤ m
  · obtain ⟨w,hw,hm⟩ := h
    refine ⟨x,a,ha,?_,?_⟩
    · intro f hf
      by_cases hi : f ∈ inside A U
      · exact Set.indicator_of_mem hi _
      have off : f ∉ outside A U := fun ho ↦ Set.disjoint_left.mp ho
        (show w ∈ A.loc f by rw [hf]; exact hw)
        ⟨(independenceAcrossAnnulus_aux_sites A e).2 hw,
          show ‖coord w - c‖ ≤ R by unfold m at *; linarith⟩
      exact (Set.indicator_of_notMem hi _).trans (hz f hi off).symm
    intro v hv
    obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
    unfold b
    rw [independenceAcrossAnnulus_aux_masked _ _ _ _ hv]
    split
    · rfl
    next h =>
      have t := dist_triangle (coord u) (coord w) c
      simp only [dist_eq_norm] at t
      have upper : ‖coord u - c‖ ≤ R := by
        unfold m at hm
        linarith only [wide,hm,t,independenceAcrossAnnulus_aux_size A e u hu w hw]
      exact (vanish u ⟨⟨hv.1,upper⟩,fun hi ↦ h ((show ‖coord u - c‖ ≤ r from hi.2).trans le)⟩ v hv).symm
  refine ⟨0,0,independenceAcrossAnnulus_aux_zero A,?_,?_⟩
  · intro f hf
    apply Set.indicator_of_notMem
    rintro ⟨s,eq,sub⟩
    obtain rfl : r = s := Option.some.inj eq
    obtain ⟨w,hw⟩ := (independenceAcrossAnnulus_aux_sites A f).1
    exact h ⟨w,hf ▸ hw,(sub hw).2.trans le⟩
  intro v hv
  obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
  exact (independenceAcrossAnnulus_aux_masked A c m a hv).trans
    (ite_eq_right (fun hm ↦ h ⟨u,hu,hm⟩))

private theorem independenceAcrossAnnulus_aux_dense (A : Central p b α) (c : ℝ × ℝ)
    (r R : ℝ) (adm : Admissible A ⟨c,some r,R⟩) :
    (∀ Q ∈ A.retained, ∀ z ∈ A.T, support z ⊆ Q → A.P z (A.H.vertex A.o) = 0) ∨
    ∃ Q ∈ A.retained, A.H.vertex A.o ∈ readsPart A.T A.P Q ∧
      ∀ e : A.R, e.val ∈ Q → A.loc e ⊆ (Region.mk c (some r) R).points A.Hc.h := by
  have ha : (1 : ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
  have low : 100*(α : ℝ) ≤ r := adm.1.1
  have wide : 3*(100*(α : ℝ)) ≤ R-r := adm.1.2
  have bound := independenceAcrossAnnulus_aux_bounds A _ adm (by change 0 ≤ R; linarith)
  dsimp only at bound
  let w := (c.1+(r+R)/2,c.2)
  have small : 2 ≤ w.1 ∧ w.1 + α ≤ 2*(A.Hc.h : ℝ)-1 ∧
       2 ≤ w.2 ∧ w.2 + α ≤ (A.Hc.h : ℝ)-1 := by
    dsimp only [w]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,low,wide,bound]
  have centerDist : ‖w-c‖ = (r+R)/2 := by
    have h : 0 ≤ (r+R)/2 := by linarith
    simp [w,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ r+R by linarith),max_eq_left h]
  have near (v : Point) (hv : ‖coord v - w‖ ≤ 2*(α : ℝ)) :
      r < ‖coord v - c‖ ∧ ‖coord v - c‖ ≤ R := by
    have l := dist_triangle w (coord v) c
    have h := dist_triangle (coord v) w c
    rw [dist_comm w (coord v)] at l
    simp only [dist_eq_norm,centerDist] at h l
    constructor <;> linarith only [l,h,ha,wide,hv]
  have half (u) (hu : u ∈ sites A.Hc.h) (h : ‖coord u - w‖ ≤ (α : ℝ)) :
      u ∈ box A.Hc.h (1/2) := by
    have le := (near u (by linarith)).2
    have hh := adm.2 (coord u) (le.trans (le_add_of_nonneg_right (by unfold scale; positivity)))
    have ord : (2 : ℝ) ≤ A.Hc.h := by exact_mod_cast A.Hc.order
    exact ⟨hu,by linarith [hh.1],by linarith [hh.2]⟩
  rcases independenceAcrossAnnulus_aux_dichotomy A w small half with h | ⟨Q,hq,odd,u,hu,le,act⟩
  · exact .inl h
  refine .inr ⟨Q,hq,odd,fun e he v hv ↦ ?_⟩
  have h : u ∈ A.loc e := .inr ⟨hu,Q,hq,he,act⟩
  have t := dist_triangle (coord v) (coord u) w
  simp only [dist_eq_norm] at t
  obtain ⟨lo,hi⟩ := near v (by
    linarith only [le,t,independenceAcrossAnnulus_aux_size A e v hv u h])
  exact ⟨⟨(independenceAcrossAnnulus_aux_sites A e).2 hv,hi⟩,fun h ↦
    lo.not_ge (show v ∈ ballSites A.Hc.h c r from h).2⟩

private theorem independenceAcrossAnnulus_aux_normalize (A : Central p b α) (c : ℝ × ℝ)
    (r R : ℝ) (adm : Admissible A ⟨c,some r,R⟩)
    (x : A.R → ZMod 2) (hx : x ∈ A.checkV)
    (hz : ∀ e ∈ touching A ⟨c,some r,R⟩, x e = 0) :
    ∃ a, independenceAcrossAnnulus_aux_reads A x a ∧
      ∀ u ∈ (Region.mk c (some r) R).points A.Hc.h, ∀ v ∈ A.Hc.owns u, a v = 0 := by
  let U : Region := ⟨c,some r,R⟩
  let D := {e ∈ A.Hc.edges | (A.Hc.location e ∩ U.points A.Hc.h).Nonempty}
  obtain ⟨a,ha⟩ := (independenceAcrossAnnulus_aux_mem A x).mp hx
  obtain ⟨⟨⟨w,hw⟩,conn⟩,own,_⟩ := bricksInRectangles A.Hc A.subwall.1 _
    (independenceAcrossAnnulus_aux_shape A U adm)
  let k := a w
  have zero (e) (he : e ∈ D) : PlaneWall.gradient A.G a e = 0 := by
    obtain ⟨he,u,hu,h⟩ := he
    let i : A.R := ⟨e,.inl he⟩
    exact (ha.1 i he).symm.trans (hz i ⟨u,.inl hu,h⟩)
  have constant (u) (hu : u ∈ U.points A.Hc.h) (v) (hv : v ∈ A.Hc.owns u) : a v = k :=
    independenceAcrossAnnulus_aux_constant _ a (fun i hi _ _ ↦ zero i hi) (conn v (own _ hu hv) _ hw)
  have even : ∀ Q ∈ A.retained, ∀ z ∈ A.T, support z ⊆ Q →
      (fun _ : A.Vtx ↦ k) ⬝ᵥ A.charge z = 0 := by
    rcases independenceAcrossAnnulus_aux_dense A c r R adm with sparse | ⟨Q,hq,⟨z,hm,sub,ne⟩,middle⟩
    · intro Q hq z hm sub
      rw [independenceAcrossAnnulus_aux_charge A k z hm,sparse Q hq z hm sub,mul_zero,sub_zero]
    have inc : Q ⊆ A.R := (Set.subset_sUnion_of_mem hq).trans Set.subset_union_right
    have zQ : Set.EqOn (A.extend x) 0 Q := by
      intro i hi
      let e : A.R := ⟨i,inc hi⟩
      obtain ⟨u,hu⟩ := (independenceAcrossAnnulus_aux_sites A e).1
      have he := hz e ⟨u,hu,middle e hi hu⟩
      simpa [Central.extend,inc hi,e] using he
    have vanish : a ⬝ᵥ A.charge z = 0 := by
      rw [← ha.2 Q hq z hm sub,dotProduct_comm,dot_eq sub zQ,dotProduct_zero]
    obtain ⟨i,hi⟩ := hq.1.2.1
    let e : A.R := ⟨i,inc hi⟩
    have eq : Set.EqOn a (fun _ ↦ k) (⋃ u ∈ A.loc e, A.Hc.owns u) := by
      intro v hv
      obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
      exact constant u (middle e hi hu) v hv
    have loc := ((apexLocality A e).2 Q hq hi).1 z hm sub
    rw [dotProduct_comm,dot_eq loc eq,dotProduct_comm,independenceAcrossAnnulus_aux_charge A k z hm,
      sub_eq_zero,eq_comm] at vanish
    have hk := (mul_eq_zero.mp vanish).resolve_right ne
    intro B _ t _ _
    rw [hk]
    exact zero_dotProduct _
  refine ⟨a - fun _ ↦ k,⟨?_,?_⟩,?_⟩
  · intro e he
    rw [ha.1 e he]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  · intro Q hq z hm sub
    rw [sub_dotProduct,even Q hq z hm sub,sub_zero,ha.2 Q hq z hm sub]
  intro u hu v hv
  exact sub_eq_zero.mpr (constant u hu v hv)

end

/-- Theorem 8.14, Claim 2 (Independence across an annulus). Under the standing
assumptions through Step 5, for either polarity the joint projection onto
inside and outside splits along the inside. -/
theorem independenceAcrossAnnulus {p b α : ℕ} (A : Central p b α) (U : Region)
    (annulus : U.inner.isSome) (admissible : Admissible A U) (V : BinarySpace A.R)
    (polarity : V = A.checkV ∨ V = dual A.checkV) :
    Splits (proj V (inside A U ∪ outside A U)) (Subtype.val ⁻¹' inside A U) := by
  rcases U with ⟨c,_|r,R⟩
  · cases annulus
  have ha : (1 : ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
  have wide : 3*(100*(α : ℝ)) ≤ R-r := admissible.1.2
  rcases polarity with rfl|rfl
  · exact independenceAcrossAnnulus_aux_primal A c r R (by linarith)
  let U : Region := ⟨c,some r,R⟩
  let D := inside A U ∪ outside A U
  have sp : Splits (sect A.checkV D) (Subtype.val ⁻¹' inside A U) := by
    apply (exposedLinearForms_aux_split _ _).mpr
    apply (independenceAcrossAnnulus_aux_closed A.checkV (show inside A U ⊆ D from
      Set.subset_union_left)).mpr
    intro x hx
    have hz (e) (hi : e ∉ inside A U) (ho : e ∉ outside A U) : D.indicator x e = 0 :=
      Set.indicator_of_notMem (show e ∉ D from fun h ↦ h.elim hi ho) _
    have touch (e) (he : e ∈ touching A U) : D.indicator x e = 0 := by
      obtain ⟨u,hu,hu',off⟩ := he
      refine hz e ?_ (fun h ↦ Set.disjoint_left.mp h hu hu')
      rintro ⟨s,eq,sub⟩
      obtain rfl : r = s := Option.some.inj eq
      exact off (sub hu)
    obtain ⟨a,h,vanish⟩ := independenceAcrossAnnulus_aux_normalize A c r R admissible _ hx touch
    have mem := independenceAcrossAnnulus_aux_trim A c r R (by linarith) _ a h hz vanish
    change (inside A U).indicator (D.indicator x) ∈ A.checkV at mem
    rwa [Set.indicator_indicator,Set.inter_eq_left.mpr (show inside A U ⊆ D from
      Set.subset_union_left)] at mem
  have h := ((splitsAndComponents _).1 _ sp).1
  rw [dual_eq,sect_eq,Shared.Binary.dual_sectionSpace] at h
  exact h

end GroupOptimization.DeltaModularIP
end
