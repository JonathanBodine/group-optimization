import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.CylindricalGridsHelpers
import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.TestsAtLinkedBoundaryHelpers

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

section

local notation "Ω" => PlaneWall.Sphere
local notation "ϕ" => testsAtLinkedBoundary_aux_sphere

def gluingDisks_aux_point (v : Plane) : Ω := ϕ ↑v

local notation "π₀" => gluingDisks_aux_point

private theorem gluingDisks_aux_line (u v : Plane) :
    Continuous (π₀ ∘ AffineMap.lineMap u v : ℝ → Ω) ∧
      (π₀ ∘ AffineMap.lineMap u v) '' Set.Icc (0 : ℝ) 1 = ϕ '' straight u v := by
  constructor
  · have hc : Continuous (AffineMap.lineMap u v : ℝ → Plane) := by
      change Continuous (fun t : ℝ ↦ AffineMap.lineMap u v t)
      simp only [AffineMap.lineMap_apply]
      fun_prop
    exact (ϕ).continuous.comp (OnePoint.continuous_coe.comp hc)
  rw [straight, segment_eq_image_lineMap, ← Set.image_comp, ← Set.image_comp]
  rfl

theorem gluingDisks_aux_closed (u v : Plane) : IsClosed (ϕ '' straight u v) := by
  rw [← (gluingDisks_aux_line u v).2]
  exact (isCompact_Icc.image (gluingDisks_aux_line u v).1).isClosed

theorem gluingDisks_aux_linear {T : Set Ω} {x y u v : Plane}
    (h : Disk.Arc T (π₀ x) (π₀ y)) (sub : T ⊆ ϕ '' straight u v) :
    T = ϕ '' straight x y := by
  obtain ⟨ne,hx,hy,_,conn,_⟩ := Disk.DrawingFacts.arcFacts h
  have uv : u ≠ v := by
    rintro rfl
    simp only [straight, segment_same, Set.image_singleton] at sub
    exact ne ((Set.mem_singleton_iff.mp (sub hx)).trans (Set.mem_singleton_iff.mp (sub hy)).symm)
  let g : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap u v
  let f (a : unitInterval) := π₀ (g a)
  have pi : Injective π₀ := (ϕ).injective.comp OnePoint.coe_injective
  have fi : Injective f := pi.comp ((AffineMap.lineMap_injective ℝ uv).comp Subtype.val_injective)
  have fc : Continuous f := (gluingDisks_aux_line u v).1.comp continuous_subtype_val
  have cover : T ⊆ range f := by
    rw [← (gluingDisks_aux_line u v).2] at sub
    intro z hz
    obtain ⟨a,ha,rfl⟩ := sub hz
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨a,ha⟩ := cover hx
  obtain ⟨b,hb⟩ := cover hy
  have ia : a ∈ f ⁻¹' T := show f a ∈ T from ha.symm ▸ hx
  have ib : b ∈ f ⁻¹' T := show f b ∈ T from hb.symm ▸ hy
  have le := (conn.preimage_of_isClosedMap fi fc.isClosedMap cover).ordConnected.uIcc_subset ia ib
  have sub' : ϕ '' straight x y ⊆ T := by
    have ax : g a = x := pi ha
    have by' : g b = y := pi hb
    rw [straight, ← ax, ← by', ← image_segment, segment_eq_uIcc, ← Set.image_subtype_val_uIcc a b]
    rintro _ ⟨_,⟨_,⟨_,⟨c,hc,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact le hc
  have pre : IsPreconnected (ϕ '' straight x y) := by
    rw [← (gluingDisks_aux_line x y).2]
    exact isPreconnected_Icc.image _ (gluingDisks_aux_line x y).1.continuousOn
  exact Set.Subset.antisymm (Disk.DrawingFacts.arcMin h sub' pre
    ⟨_,⟨_,left_mem_segment ℝ x y,rfl⟩,rfl⟩ ⟨_,⟨_,right_mem_segment ℝ x y,rfl⟩,rfl⟩) sub'

theorem gluingDisks_aux_concat {A B : Set Ω} {x y : Ω}
    (hA : Disk.Arc A x y) (hB : Disk.Arc B x y) (meet : A ∩ B = {x,y}) :
    ∃ f : ℝ → Ω, Continuous f ∧ f 0 = f 2 ∧ Set.InjOn f (Set.Ico 0 2) ∧
      f '' Set.Icc 0 1 = A ∧ f '' Set.Icc 1 2 = B := by
  obtain ⟨g,cg,ig,gx,gy,eg⟩ := Disk.DrawingFacts.param hA
  obtain ⟨k,ck,ik,ky,kx,ek⟩ := Disk.DrawingFacts.param (Disk.DrawingFacts.reverse hB)
  let f (t : ℝ) := if t ≤ 1 then g t else k (t-1)
  have left (t) (le : t ≤ 1) : f t = g t := ite_eq_left le
  have right (t : ℝ) (le : 1 ≤ t) : f t = k (t-1) := by
    rcases le.eq_or_lt with rfl | h
    · simp [f,gy,ky]
    exact ite_eq_right h.not_ge
  have shift (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 2) : t - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr lo, by linarith⟩
  have across {t u : ℝ} (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Ioo 1 2) (he : f t = f u) :
      False := by
    rw [left _ ht.2, right _ hu.1.le] at he
    have ku := shift _ hu.1.le hu.2.le
    have mem : k (u-1) ∈ A ∩ B := ⟨eg ▸ ⟨t,ht,he⟩, ek ▸ Set.mem_image_of_mem k ku⟩
    rw [meet] at mem
    rcases mem with e | e
    · have eq := ik ku (show 1 ∈ Set.Icc (0 : ℝ) 1 by simp) (e.trans kx.symm)
      linarith [hu.2]
    have eq := ik ku (show 0 ∈ Set.Icc (0 : ℝ) 1 by simp)
      ((Set.mem_singleton_iff.mp e).trans ky.symm)
    linarith [hu.1]
  refine ⟨f, cg.if_le (ck.comp (continuous_id.sub continuous_const)) continuous_id
    continuous_const ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change t = 1 at ht
    simp [ht,gy,ky]
  · rw [left _ (by norm_num), right _ (by norm_num)]
    norm_num [gx,kx]
  · intro t ht u hu he
    rcases le_or_gt t 1 with h | h <;> rcases le_or_gt u 1 with j | j
    · rw [left _ h, left _ j] at he
      exact ig ⟨ht.1,h⟩ ⟨hu.1,j⟩ he
    · exact (across ⟨ht.1,h⟩ ⟨j,hu.2⟩ he).elim
    · exact (across ⟨hu.1,j⟩ ⟨h,ht.2⟩ he.symm).elim
    rw [right _ h.le, right _ j.le] at he
    exact sub_left_inj.mp (ik (shift _ h.le ht.2.le) (shift _ j.le hu.2.le) he)
  · exact (Set.image_congr (fun t (ht : t ∈ Set.Icc 0 1) ↦ left t ht.2)).trans eg
  rw [← ek]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,shift t ht.1 ht.2,(right _ ht.1).symm⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨t+1, ⟨by linarith [ht.1],by linarith [ht.2]⟩, by
    rw [right _ (by linarith [ht.1]),add_sub_cancel_right]⟩

theorem gluingDisks_aux_partition {f : ℝ → Ω} (hc : Continuous f) (per : f 0 = f 2)
    (hi : Set.InjOn f (Set.Ico 0 2)) {k : ℕ} (hk : 3 ≤ k) (l : Fin (k+1) → ℝ)
    (mono : StrictMono l) (start : l 0 = 0) (stop : l (Fin.last k) = 2)
    (piece : ∀ i : Fin k, ∃ u w, f '' Set.Icc (l i.castSucc) (l i.succ) ⊆ ϕ '' straight u w) :
    ∃ C, PolygonalCurve C ∧ ϕ '' C = f '' Set.Icc 0 2 := by
  cases k with
  | zero => omega
  | succ k =>
  let a (i : Fin (k+1)) := l i.castSucc
  let b (i : Fin (k+1)) := l i.succ
  have low (i) : 0 ≤ a i := start ▸ mono.monotone (Fin.zero_le i.castSucc)
  have high (i) : b i ≤ 2 := stop ▸ mono.monotone (Fin.le_last i.succ)
  have lt (i) : a i < b i := mono Fin.castSucc_lt_succ
  have loc (i) : a i ∈ Set.Ico 0 2 := ⟨low i,(lt i).trans_le (high i)⟩
  have sep (i j) (h : i < j) : b i ≤ a j := mono.monotone (show i.succ ≤ j.castSucc from h)
  have finite (i) : ∃ x, π₀ x = f (a i) := by
    obtain ⟨u,w,sub⟩ := piece i
    obtain ⟨_,⟨x,_,rfl⟩,he⟩ := sub (Set.mem_image_of_mem f (Set.left_mem_Icc.mpr (lt i).le))
    exact ⟨x,he⟩
  choose x hx using finite
  let v : Fin (k+1) ↪ Plane := ⟨x, fun i j e ↦ Fin.castSucc_injective _
    (mono.injective (hi (loc i) (loc j) ((hx i).symm.trans ((congrArg π₀ e).trans (hx j)))))⟩
  have first (i) : π₀ (v i) = f (a i) := hx i
  have last (i) : π₀ (v (finRotate (k+1) i)) = f (b i) := by
    rw [testsAtLinkedBoundary_aux_next,first]
    cases i using Fin.lastCases with
    | last => simp [a,b,Disk.next,start,stop,per]
    | cast i => rw [Disk.next, Fin.lastCases_castSucc]; rfl
  let L := fun i ↦ straight (v i) (v (finRotate (k+1) i))
  have eq (i) : ϕ '' L i = f '' Set.Icc (a i) (b i) := by
    obtain ⟨u,w,sub⟩ := piece i
    apply Eq.symm
    apply gluingDisks_aux_linear (u := u) (v := w) _ sub
    rw [first,last]
    apply Disk.DrawingFacts.arcOfInterval f (lt i) hc.continuousOn
    intro t ht s hs he
    have zero (r) (hr : r ∈ Set.Icc (a i) (b i)) (hr' : r < 2) (lastTime : 2 ≤ b i) (e : f r = f 2) : False := by
      have h := hi ⟨(low i).trans hr.1,hr'⟩ ⟨le_rfl,by norm_num⟩ (e.trans per.symm)
      have i₀ : i.castSucc = 0 := mono.injective ((le_antisymm (hr.1.trans_eq h) (low i)).trans start.symm)
      have il : i.succ = Fin.last (k+1) :=
        mono.injective ((le_antisymm (high i) lastTime).trans stop.symm)
      have h0 : i.val = 0 := congrArg Fin.val i₀
      have hl : i.val+1 = k+1 := congrArg Fin.val il
      omega
    rcases (ht.2.trans (high i)).eq_or_lt with e | h <;>
      rcases (hs.2.trans (high i)).eq_or_lt with e' | h'
    · exact e.trans e'.symm
    · exact (zero s hs h' (e ▸ ht.2) (he.symm.trans (congrArg f e))).elim
    · exact (zero t ht h (e' ▸ hs.2) (he.trans (congrArg f e'))).elim
    exact hi ⟨(low i).trans ht.1,h⟩ ⟨(low i).trans hs.1,h'⟩ he
  have touch (i j) (ne : i ≠ j) (z : Sphere) (h : z ∈ L i) (h' : z ∈ L j) :
      z ∈ ({↑(v i),↑(v (finRotate (k+1) i))} : Set Sphere) := by
    obtain ⟨t,ht,et⟩ := (eq i).subset (Set.mem_image_of_mem ϕ h)
    obtain ⟨s,hs,es⟩ := (eq j).subset (Set.mem_image_of_mem ϕ h')
    by_cases t₀ : t = a i
    · exact .inl ((ϕ).injective (et.symm.trans ((congrArg f t₀).trans (first i).symm)))
    by_cases t₁ : t = b i
    · exact .inr ((ϕ).injective (et.symm.trans ((congrArg f t₁).trans (last i).symm)))
    exfalso
    have l : a i < t := lt_of_le_of_ne ht.1 (Ne.symm t₀)
    have r : t < b i := lt_of_le_of_ne ht.2 t₁
    have tt : t ∈ Set.Ico 0 2 := ⟨(low i).trans ht.1,r.trans_le (high i)⟩
    rcases (hs.2.trans (high j)).eq_or_lt with e | le
    · have h0 := hi ⟨le_rfl,by norm_num⟩ tt
        (per.trans ((congrArg f e.symm).trans (es.trans et.symm)))
      exact ((low i).trans_lt l).ne h0
    have st := hi ⟨(low j).trans hs.1,le⟩ tt (es.trans et.symm)
    rcases lt_or_gt_of_ne ne with h | h
    · exact r.not_ge ((sep _ _ h).trans (hs.1.trans_eq st))
    exact l.not_ge (st.symm.le.trans (hs.2.trans (sep _ _ h)))
  refine ⟨⋃ i, L i, ⟨_,v,hk,rfl,fun i j n z h ↦
    ⟨touch i j n z h.1 h.2,touch j i n.symm z h.2 h.1⟩⟩,?_⟩
  rw [Set.image_iUnion]
  simp_rw [eq]
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,t,ht,rfl⟩
    exact ⟨t,⟨(low i).trans ht.1,ht.2.trans (high i)⟩,rfl⟩
  rintro ⟨t,ht,rfl⟩
  let S := Finset.univ.filter (fun i ↦ a i ≤ t)
  have live : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [a,start] using ht.1⟩⟩
  let i := S.max' live
  refine ⟨i,t,⟨(Finset.mem_filter.mp (S.max'_mem live)).2,?_⟩,rfl⟩
  by_contra! h
  by_cases e : i = Fin.last k
  · simp [e,b,stop] at h
    exact ht.2.not_gt h
  let j := i.castPred e
  have ij : j.castSucc = i := Fin.castSucc_castPred _ _
  rw [← ij] at h
  have hh : j.succ ≤ i := Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩)
  rw [← ij] at hh
  exact (show j.castSucc < j.succ from Fin.castSucc_lt_succ).not_ge hh

theorem gluingDisks_aux_drawing {D : Set Sphere} (hd : PolygonalDisk D) :
    ∃ C U, PolygonalCurve C ∧ Disk.Curve (ϕ '' C) ∧ U ∈ Disk.components (ϕ '' C)ᶜ ∧
      ϕ '' D = closure U ∧ ϕ '' frontier D = ϕ '' C := by
  obtain ⟨C,U,hc,hs,rfl⟩ := hd
  have curve := (testsAtLinkedBoundary_aux_curve hc).1
  have side := testsAtLinkedBoundary_aux_side hs
  refine ⟨C,_,hc,curve,side,Homeomorph.image_closure _ _,?_⟩
  rw [Homeomorph.image_frontier,Homeomorph.image_closure]
  exact (Disk.DrawingFacts.jordan curve side).2.1

end
end GroupOptimization.DeltaModularIP.DiskAmalgam
end
