import GeneralDeltaIP.AstraStars.Screen
import GeneralDeltaIP.ForestProgram.Results
import GeneralDeltaChallenges.AstraStars

/-! # Linear rank cost of the actual three-view merge

Use only the cut vertices for the rank estimate. The additional root
has zero path and costs no dimension even when the defect is zero.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Module ForestLift ForestCode Function
open scoped Classical

variable {V E : Type} {T : ForestLift.Tree V} {C : ForestLift.Charts T E}
    {S : Set V} {x y z u v t s : V} {d : ℕ}


open Finset Binary StarRepair

private noncomputable def charged (C : ForestLift.Charts T E) (B : E → V → ℚ) (i : View) :=
  colSpan (fun e ↦ if C.R e i then C.old i e - B e else 0)

private theorem old_mem (C : ForestLift.Charts T E) (B : E → V → ℚ) (e : E) (i : View) (hi : C.R e i) :
    C.old i e - B e ∈ charged C B i :=
  Submodule.subset_span ⟨e,ite_eq_left hi⟩

private theorem sup_cost [Fintype V] (U W : Submodule ℚ (V → ℚ)) :
    finrank ℚ ↥(U ⊔ W) ≤ finrank ℚ U + finrank ℚ W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega



private theorem corrections {N m : ℕ} {D : Table N m} {P : Set (Fin N)}
    (T : ForestLift.Tree (Fin m)) (w : FitsTable D P) (valid : Valid T)
    (root : ∃ o, T.P o = ∅) (close : (w.chart T).Close d) (a : Fin m → ℚ) :
    finrank ℚ (correction T (D.terminals T P) a) ≤ 576 * d := by
  have eq : D.cuts T P = marks T (w.chart T) := by
    ext t
    simp only [Table.cuts,marks,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,he,h⟩
      exact ⟨⟨e,he⟩,h⟩
    rintro ⟨e,h⟩
    exact ⟨e.val,e.property,h⟩
  have existsRoot : (roots T).Nonempty := by
    obtain ⟨o,ho⟩ := root
    have off : o ∉ T.P o := by simp [ho]
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,off⟩⟩
  let v := (roots T).min' existsRoot
  have hv : v ∈ roots T := min'_mem _ _
  have emp : T.P v = ∅ := valid.1 v (mem_filter.mp hv).2
  rw [Table.terminals,eq,StarCode.step,dite_eq_left existsRoot]

  have sub : correction T (marks T (w.chart T) ∪ insert v ∅) a ≤
      correction T (marks T (w.chart T)) a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    rcases mem_union.mp hu with hit|hit
    · exact Submodule.subset_span ⟨_,hit,rfl⟩
    have eq' : u = v := by simpa using hit
    rw [eq']
    have zero : term a (T.P v) 1 = 0 := by ext; simp [term,mark,emp]
    change term a (T.P v) 1 ∈ _
    rw [zero]
    exact Submodule.zero_mem _
  refine (Submodule.finrank_mono sub).trans ?_
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
  rw [Set.ncard_coe_finset]
  exact marks_le close

theorem joint_linear [Fintype V] {d : ℕ} (C : ForestLift.Charts T E) (B : E → V → ℚ)
    (cost : Charges C B d) (K : Finset V) (bound : ∀ a, finrank ℚ (correction T K a) ≤ 576 * (2*d))
    (a : V → ℚ) (x y : E → ℚ) (err : ∀ e i, C.R e i →
      C.fresh a x y e - C.old i e ∈ correction T K a ⊔ correction T K (C.A i)) :
    finrank ℚ (colSpan (C.fresh a x y - B)) ≤ 4610 * d := by
  let U (i : View) := (correction T K a ⊔ correction T K (C.A i)) ⊔ charged C B i
  have costU (i : View) : finrank ℚ (U i) ≤ 2 * (576 * (2*d)) + d := by
    rw [two_mul]
    refine (sup_cost _ _).trans (Nat.add_le_add ((sup_cost _ _).trans ?_) (cost i))
    exact Nat.add_le_add (bound a) (bound (C.A i))
  have inc (e : E) (i : View) (hi : C.R e i) : (C.fresh a x y - B) e ∈ U i := by
    change C.fresh a x y e - B e ∈ _
    rw [← sub_add_sub_cancel _ (C.old i e) _]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (err e i hi))
      (Submodule.mem_sup_right (old_mem C B e i hi))
  -- Any two views together cover every column.
  have sub : colSpan (C.fresh a x y - B) ≤ U 0 ⊔ U 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rcases C.seen e with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact Submodule.mem_sup_left (inc e 0 h)
    · exact Submodule.mem_sup_left (inc e 0 h)
    exact Submodule.mem_sup_right (inc e 1 h)
  refine (Submodule.finrank_mono sub).trans ((sup_cost _ _).trans ?_)
  refine (Nat.add_le_add (costU 0) (costU 1)).trans ?_
  omega


theorem merge_linear {N m d : ℕ} {D : Table N m} {P : Set (Fin N)}
    (T : ForestLift.Tree (Fin m)) (w : FitsTable D P)
    (valid : Valid T) (root : ∃ o, T.P o = ∅) (ne : ∀ e ∈ P, D.u e ≠ D.v e)
    (L : Submodule ℚ (P → ℚ)) (F : Set P) (common : Common (w.chart T) L F d) :
    let M := (D.merge T P).matrix T D.u D.v
    Fixed T (D.u ∘ (Subtype.val : P → Fin N)) (D.v ∘ Subtype.val) (M ∘ Subtype.val) ∧
    distance L (rows (M ∘ (Subtype.val : P → Fin N))) ≤ d + 4610 * d := by
  let C := w.chart T
  let K := D.terminals T P
  let Q := D.merge T P
  obtain ⟨B,cost,near⟩ := reference C L F common
  obtain ⟨_,base,clean⟩ := terminals_ok T w valid root (control T C B cost)
  obtain ⟨sign,err⟩ := repaired T w K _ (representative_ok T K base) clean
  let x := Q.x ∘ (Subtype.val : P → Fin N)
  let y := Q.y ∘ (Subtype.val : P → Fin N)
  have rank := joint_linear C B cost K (corrections T w valid root (control T C B cost)) Q.r x y (fun e ↦ err e.val e.property)
  change Fixed T C.u C.v (incidence T C.u C.v x y) ∧
    distance L (rows (incidence T C.u C.v x y)) ≤ d + 4610 * d
  constructor
  · apply (columns T C.u C.v (fun e ↦ ne e.val e.property) _).mpr
    exact ⟨x,y,fun e ↦ sign.2.1 e.val,fun e ↦ sign.2.2 e.val,rfl⟩
  rw [← normalize T C.u C.v Q.r x y valid sign.1]
  exact (distance_triangle L (rows B) _).trans
    (Nat.add_le_add near ((span_comparison (C.fresh Q.r x y) B).trans rank))



open Subdivision Cap Saturation
theorem stitch_linear {N m : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ))
    {A X} (atlas : Atlas L a z A X (2 * beta L a z)) {T P} (sector : Sector a z A T P) :
    Marked a z (removed A) (stitch a z A X T P) ∧
      distance L (generated (stitch a z A X T P)) ≤ 100000 * beta L a z := by
  have cap : rho L ≤ rho L := le_rfl
  have close : distance (modTwo L) (tension (ZMod 2) a z) ≤
      distance (modTwo L) (tension (ZMod 2) a z) := le_rfl
  obtain ⟨w,F,common⟩ := views_ok a z L cap close atlas sector
  obtain ⟨fixed,bound⟩ := merge_linear T w sector.valid sector.root sector.links _ F common
  have other := near a z L cap close (removed A) _ (atlas.signs 3) Pᶜ
    (inside_on (atlas.inside 3) sector.rest)
  rw [restricted] at other
  obtain ⟨sign,eq⟩ := patch_sides sector.split ((sector.mark _).mp fixed)
    (signed_on (atlas.signs 3) Pᶜ) (stitch a z A X T P)
    (fun _ e ↦ ite_eq_left e.property) (fun _ e ↦ ite_eq_right e.property)
  refine ⟨sign,?_⟩
  rw [eq]
  apply (combine _ _ _ _).trans
  have bound' := thinCut a z L cap close _ _ sector.split
  refine (Nat.add_le_add bound' (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
    (Nat.mul_le_mul_left _ other))).trans ?_
  have total := atlas.total
  unfold beta at *
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Stars
