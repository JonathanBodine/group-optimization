import GroupOptimization.DeltaModularIP.BinaryChartsAndBoundaryTests
import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.Definitions
import GroupOptimization.DeltaModularIP.GraphicReadouts
import GroupOptimization.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

theorem testsAtLinkedBoundary_aux_next (i : Fin (n+1)) :
    finRotate (n+1) i = Disk.next n i := by
  cases i using Fin.lastCases with
  | last => rw [finRotate_last, Disk.next, Fin.lastCases_last]
  | cast i => rw [Disk.next, Fin.lastCases_castSucc]; exact finRotate_of_lt i.isLt

def testsAtLinkedBoundary_aux_sphere : Sphere ≃ₜ PlaneWall.Sphere :=
  Complex.equivRealProdCLM.symm.toHomeomorph.onePointCongr

theorem testsAtLinkedBoundary_aux_side {C S : Set Sphere} (h : Side C S) :
    testsAtLinkedBoundary_aux_sphere '' S ∈
      Disk.components (testsAtLinkedBoundary_aux_sphere '' C)ᶜ := by
  obtain ⟨x, hx, rfl⟩ := h
  let e := testsAtLinkedBoundary_aux_sphere
  refine ⟨e x, fun h ↦ hx (e.injective.mem_set_image.mp h), ?_⟩
  rw [testsAtLinkedBoundary_aux_sphere.image_connectedComponentIn (show x ∈ Cᶜ from hx), Homeomorph.image_compl]

private theorem testsAtLinkedBoundary_aux_polygonal {m : ℕ} (a b : Fin m → Plane) :
    Disk.Polygonal (testsAtLinkedBoundary_aux_sphere '' (⋃ i, straight (a i) (b i))) := by
  let l := Complex.equivRealProdCLM.symm
  let p := fun i ↦ (l (a i), l (b i))
  refine ⟨Finset.univ.image p, ?_⟩
  have eq (i) : testsAtLinkedBoundary_aux_sphere '' straight (a i) (b i) =
      (fun z : ℂ ↦ (z : PlaneWall.Sphere)) '' segment ℝ (p i).1 (p i).2 := by
    let f := l.toLinearEquiv.toLinearMap.toAffineMap
    change _ = _ '' segment ℝ (f (a i)) (f (b i))
    rw [← image_segment, ← Set.image_comp, straight, ← Set.image_comp]
    rfl
  rw [Set.image_iUnion]
  simp_rw [eq]
  ext z
  simp

private theorem testsAtLinkedBoundary_aux_chain (a b : Fin (n+1) → Plane)
    (inj : Injective a) (diff : ∀ i, a i ≠ b i)
    (adj : ∀ i j : Fin (n+1), i.val + 1 = j.val → b i = a j)
    (hit : ∀ i j, i ≠ j → straight (a i) (b i) ∩ straight (a j) (b j) ⊆
      ({↑(a i), ↑(b i)} ∩ {↑(a j), ↑(b j)} : Set Sphere)) :
    ∃ f : ℝ → PlaneWall.Sphere, ContinuousOn f (Set.Icc 0 (n+1 : ℝ)) ∧
      f '' Set.Icc 0 (n+1 : ℝ) =
        testsAtLinkedBoundary_aux_sphere '' (⋃ i, straight (a i) (b i)) ∧
      (∀ i : Fin (n+1), f (i.val : ℝ) = testsAtLinkedBoundary_aux_sphere ↑(a i)) ∧
      f (n+1 : ℝ) = testsAtLinkedBoundary_aux_sphere ↑(b (Fin.last n)) ∧
      Set.InjOn f (Set.Ico 0 (n+1 : ℝ)) ∧
      (b (Fin.last n) ∉ range a → Set.InjOn f (Set.Icc 0 (n+1 : ℝ))) := by
  let e := testsAtLinkedBoundary_aux_sphere
  let p : Plane → PlaneWall.Sphere := fun u ↦ e ↑u
  have pinj : Injective p := e.injective.comp OnePoint.coe_injective
  let D := fun i : Fin (n+1) ↦ Set.Icc (i.val : ℝ) (i.val+1)
  let g (i : Fin (n+1)) (t : ℝ) := p (AffineMap.lineMap (a i) (b i) (t-i.val))
  have gi (i) : Injective (g i) := fun _ _ h ↦ sub_left_inj.mp
    (AffineMap.lineMap_injective ℝ (diff i) (pinj h))
  have start (i) : g i i.val = p (a i) := by simp [g]
  have stop (i) : g i (i.val+1) = p (b i) := by simp [g]
  have mem (i t) (ht : t ∈ D i) : g i t ∈ e '' straight (a i) (b i) := by
    unfold straight
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨_, ⟨_, ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩, rfl⟩, rfl⟩, rfl⟩
  have agree (i j) (t : ℝ) (hi : t ∈ D i) (hj : t ∈ D j) (h : i < j) :
      g i t = g j t := by
    have hl : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    have eq : (i.val : ℝ) + 1 = j.val := le_antisymm hl (hj.1.trans hi.2)
    have he : i.val+1 = j.val := by exact_mod_cast eq
    have ht : t = i.val+1 := le_antisymm hi.2 (hl.trans hj.1)
    rw [ht, stop, eq, start, adj i j he]
  let f := fun t : ℝ ↦ if h : ∃ i, t ∈ D i then g h.choose t else e ↑(a 0)
  have eq (i t) (h : t ∈ D i) : f t = g i t := by
    have ex : ∃ j, t ∈ D j := ⟨i, h⟩
    simp only [f, dite_eq_left ex]
    rcases lt_trichotomy ex.choose i with ht | ht | ht
    · exact agree _ _ _ ex.choose_spec h ht
    · rw [ht]
    exact (agree _ _ _ h ex.choose_spec ht).symm
  have first (i : Fin (n+1)) : f i.val = p (a i) :=
    (eq i _ (Set.left_mem_Icc.mpr (by linarith))).trans (start i)
  have last : f (n+1 : ℝ) = p (b (Fin.last n)) :=
    (eq (Fin.last n) _ (Set.right_mem_Icc.mpr (by simp))).trans (stop _)
  have cover (t : ℝ) (ht : t ∈ Set.Ico 0 (n+1 : ℝ)) :
      ∃ i : Fin (n+1), (i.val : ℝ) ≤ t ∧ t < i.val+1 := by
    have lt : ⌊t⌋₊ < n+1 := (Nat.floor_lt ht.1).mpr (by push_cast; exact ht.2)
    exact ⟨⟨_, lt⟩, Nat.floor_le ht.1, Nat.lt_floor_add_one t⟩
  have union : Set.Icc (0 : ℝ) (n+1) = ⋃ i, D i := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨h, h'⟩
      rcases h'.eq_or_lt with rfl | lt
      · exact ⟨Fin.last n, by simp [D]⟩
      obtain ⟨i, hi, hj⟩ := cover _ ⟨h, lt⟩
      exact ⟨i, hi, hj.le⟩
    rintro ⟨i, h, h'⟩
    exact ⟨(Nat.cast_nonneg _).trans h, h'.trans (by exact_mod_cast (show i.val+1 ≤ n+1 by omega))⟩
  have endHit (i j) (t s : ℝ) (h : t ∈ D i) (h' : s ∈ D j) (hne : i ≠ j)
      (he : f t = f s) (ht : t < i.val+1) : f t = p (a i) := by
    have h₁ : f t ∈ e '' straight (a i) (b i) := (eq i t h).symm ▸ mem i t h
    have h₂ : f t ∈ e '' straight (a j) (b j) := he.symm ▸ ((eq j s h').symm ▸ mem j s h')
    have hmem : f t ∈ e '' (straight (a i) (b i) ∩ straight (a j) (b j)) := by
      rw [Set.image_inter e.injective]
      exact ⟨h₁, h₂⟩
    obtain ⟨z, hz, hz'⟩ := hmem
    rcases (hit i j hne hz).1 with rfl | he'
    · exact hz'.symm
    have heq : g i t = g i (i.val+1) :=
      (eq i t h).symm.trans (hz'.symm.trans ((congrArg e (Set.mem_singleton_iff.mp he')).trans
        (stop _).symm))
    exact (ht.ne (gi i heq)).elim
  have unique : Set.InjOn f (Set.Ico 0 (n+1 : ℝ)) := by
    intro t ht s hs he
    obtain ⟨i, hi, hi'⟩ := cover _ ht
    obtain ⟨j, hj, hj'⟩ := cover _ hs
    have h : t ∈ D i := ⟨hi, hi'.le⟩
    have h' : s ∈ D j := ⟨hj, hj'.le⟩
    have ij : i = j := by
      by_contra ne
      exact ne (inj (pinj ((endHit i j t s h h' ne he hi').symm.trans
        (he.trans (endHit j i s t h' h (Ne.symm ne) he.symm hj')))))
    subst j
    exact gi i ((eq i t h).symm.trans (he.trans (eq i s h')))
  refine ⟨f, ?_, ?_, first, last, unique, ?_⟩
  · rw [union]
    apply (locallyFinite_of_finite D).continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    intro i
    have h : Continuous (g i) := by
      unfold g p
      exact e.continuous.comp (OnePoint.continuous_coe.comp (by
        simp only [AffineMap.lineMap_apply]
        fun_prop))
    exact h.continuousOn.congr (eq i)
  · rw [union, Set.image_iUnion, Set.image_iUnion]
    apply congrArg Set.iUnion
    funext i
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [eq i _ ht]
      exact mem i t ht
    rw [straight, segment_eq_image_lineMap]
    rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    have hd : s + i.val ∈ D i := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨_, hd, ?_⟩
    rw [eq i _ hd]
    simp only [g, add_sub_cancel_right]
    rfl
  intro fresh
  have sep (t) (ht : t ∈ Set.Ico 0 (n+1 : ℝ)) : f t ≠ f (n+1) := by
    intro he
    obtain ⟨i, h, h'⟩ := cover _ ht
    have hi : t ∈ D i := ⟨h, h'.le⟩
    have hn : (n+1 : ℝ) ∈ D (Fin.last n) := by simp [D]
    by_cases eqi : i = Fin.last n
    · subst i
      exact ht.2.ne (gi _ ((eq _ t hi).symm.trans (he.trans (eq _ _ hn))))
    exact fresh ⟨i, pinj ((endHit _ _ _ _ hi hn eqi he h').symm.trans (he.trans last))⟩
  intro t ht u hu he
  rcases ht.2.eq_or_lt with h | h <;> rcases hu.2.eq_or_lt with h' | h'
  · exact h.trans h'.symm
  · exact (sep _ ⟨hu.1, h'⟩ (he.symm.trans (congrArg f h))).elim
  · exact (sep _ ⟨ht.1, h⟩ (he.trans (congrArg f h'))).elim
  exact unique ⟨ht.1, h⟩ ⟨hu.1, h'⟩ he

theorem testsAtLinkedBoundary_aux_arc {A : Set Sphere} {x y : Plane}
    (ha : PolygonalArc A x y) :
    Disk.Arc (testsAtLinkedBoundary_aux_sphere '' A)
      (testsAtLinkedBoundary_aux_sphere ↑x) (testsAtLinkedBoundary_aux_sphere ↑y) ∧
      Disk.Polygonal (testsAtLinkedBoundary_aux_sphere '' A) := by
  obtain ⟨m, v, hm, rfl, rfl, rfl, meet⟩ := ha
  refine ⟨?_, testsAtLinkedBoundary_aux_polygonal (fun i ↦ v i.castSucc) (fun i ↦ v i.succ)⟩
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨f, hc, eq, first, last, _, inj⟩ := testsAtLinkedBoundary_aux_chain
      (fun i : Fin (n+1) ↦ v i.castSucc) (fun i ↦ v i.succ)
      (v.injective.comp (Fin.castSucc_injective _))
      (fun i he ↦ by have := congrArg Fin.val (v.injective he); simp at this)
      (fun i j he ↦ congrArg v (Fin.ext he)) meet
    have h := Disk.DrawingFacts.arcOfInterval f (by positivity) hc (inj (by
      rintro ⟨i, hi⟩
      have := congrArg Fin.val (v.injective hi)
      simp at this
      omega))
    rw [eq, last, show f 0 = _ from (by simpa using first 0 :
      f 0 = testsAtLinkedBoundary_aux_sphere ↑(v 0))] at h
    exact h

theorem testsAtLinkedBoundary_aux_loop {C : Set Sphere} {v : Fin n ↪ Plane}
    (h : Traces v C) :
    Disk.Polygonal (testsAtLinkedBoundary_aux_sphere '' C) ∧
    ∃ g : AddCircle (n : ℝ) → PlaneWall.Sphere, Continuous g ∧ Injective g ∧
      range g = testsAtLinkedBoundary_aux_sphere '' C ∧
      ∀ i : Fin n, g ((i.val : ℝ) : AddCircle (n : ℝ)) = testsAtLinkedBoundary_aux_sphere ↑(v i) := by
  obtain ⟨hn, rfl, meet⟩ := h
  refine ⟨testsAtLinkedBoundary_aux_polygonal v (v ∘ finRotate n), ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have nofix (i : Fin (n+1)) : v i ≠ v (finRotate (n+1) i) := by
      apply v.injective.ne
      rw [testsAtLinkedBoundary_aux_next]
      cases i using Fin.lastCases with
      | last => rw [Disk.next, Fin.lastCases_last]; simp [Fin.ext_iff]; omega
      | cast i => rw [Disk.next, Fin.lastCases_castSucc]; simp [Fin.ext_iff]
    have adj (i j : Fin (n+1)) (he : i.val+1 = j.val) :
        v (finRotate (n+1) i) = v j := by
      apply congrArg v
      have h' := finRotate_of_lt (show i.val < n by omega)
      exact h'.trans (Fin.ext he)
    obtain ⟨f, hc, eq, first, last, inj, _⟩ := testsAtLinkedBoundary_aux_chain
      v (v ∘ finRotate (n+1)) v.injective nofix adj meet
    let p : ℝ := ↑(n+1 : ℕ)
    have val : p = (n : ℝ)+1 := by simp [p]
    have pos : 0 < p := by rw [val]; positivity
    let _ : Fact (0 < p) := ⟨pos⟩
    have close : f 0 = f (0 + p) := by
      rw [zero_add, val, last, Function.comp_apply, finRotate_last]
      simpa using first 0
    let g := AddCircle.liftIco p 0 f
    have gi : Injective g := by
      intro x y he
      apply (AddCircle.equivIco p 0).injective
      apply Subtype.ext
      have mem (a : AddCircle p) : (AddCircle.equivIco p 0 a).val ∈ Set.Ico 0 (n+1 : ℝ) := by
        simpa only [zero_add, ← val] using (AddCircle.equivIco p 0 a).property
      exact inj (mem x) (mem y) he
    have atBend (i : Fin (n+1)) :
        g ((i.val : ℝ) : AddCircle p) = testsAtLinkedBoundary_aux_sphere ↑(v i) := by
      rw [show g = AddCircle.liftIco p 0 f from rfl, AddCircle.liftIco_coe_apply]
      · exact first i
      exact ⟨by positivity, by rw [zero_add]; unfold p; exact_mod_cast i.isLt⟩
    refine ⟨g, AddCircle.liftIco_continuous close (by rw [zero_add, val]; exact hc),
      gi, ?_, atBend⟩
    simp only [Function.comp_apply] at eq
    rw [← eq, ← val]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, Set.Ico_subset_Icc_self (show (AddCircle.equivIco p 0 x).val ∈ Set.Ico 0 p by
        simpa using (AddCircle.equivIco p 0 x).property), rfl⟩
    rintro ⟨t, ht, rfl⟩
    have lift (s : ℝ) (hs : s ∈ Set.Ico 0 p) : f s ∈ range g :=
      ⟨s, AddCircle.liftIco_coe_apply (by simpa using hs)⟩
    rcases ht.2.eq_or_lt with h | lt
    · rw [zero_add] at close
      rw [h, ← close]
      exact lift 0 ⟨le_rfl, pos⟩
    exact lift t ⟨ht.1, lt⟩

theorem testsAtLinkedBoundary_aux_curve {C : Set Sphere} (h : PolygonalCurve C) :
    Disk.Curve (testsAtLinkedBoundary_aux_sphere '' C) ∧
    Disk.Polygonal (testsAtLinkedBoundary_aux_sphere '' C) := by
  obtain ⟨n, v, trace⟩ := h
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := trace.1; omega)
  let _ : Fact (0 < (n : ℝ)) := ⟨pos⟩
  obtain ⟨poly, g, hc, hi, eq, _⟩ := testsAtLinkedBoundary_aux_loop trace
  let e := Equiv.ofInjective g hi
  have he : Continuous e := hc.subtype_mk _
  exact ⟨⟨((Homeomorph.setCongr eq.symm).trans he.homeoOfEquivCompactToT2.symm).trans
    (AddCircle.homeomorphCircle pos.ne')⟩, poly⟩

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
