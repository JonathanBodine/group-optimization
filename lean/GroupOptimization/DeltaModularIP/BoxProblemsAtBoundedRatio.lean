import GroupOptimization.DeltaModularIP.BoundedDistanceToRegularity
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ChartsAndSmallBases
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NarrowBoxes
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Optimization

/-!
# Theorem 1.2. Box problems at bounded maximal-minor ratio

Lemmas 2.4 and 2.8 supply equations and a narrow box. For the finite optimization
in Section 4.1 we use the fixed-Δ pricing algorithm on the binary expansion of
this box. Each coordinate keeps at least one copy, pinned to zero for width zero.
Consequently replication preserves the equation space’s normalized spectrum.
Theorem A bounds the distance of its binary reduction to regularity.

The scaled equations and prices may have large entries. The strong form of
pricing handles them with an operation bound depending only on dimensions.
A successful answer is decoded by summing copies, adding the lower corner and
attaching the saved direction if required.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module Polyhedra GroupSFM GroupSFM.Machine
open GroupConstrainedIP.Certificates TrimodularIP.Program
open Shared.Lattice (width)
open scoped Classical

section
open Shared
variable {n m : ℕ}

/-- Select a basis of the equations, retaining their original integer entries. -/
private def boxProblemsAtBoundedRatio_aux_rows (Q : Mat ℤ m n) :
    Mat ℤ (overQ Q).rank n :=
  Q.submatrix (IP.Greedy.order (overQ Q) ∅ rfl) id

private theorem boxProblemsAtBoundedRatio_aux_span (Q : Mat ℤ m n) :
    Cap.Presents (boxProblemsAtBoundedRatio_aux_rows Q) (Cap.rowSpace Q) := by
  have hi : LinearIndependent ℚ (overQ (boxProblemsAtBoundedRatio_aux_rows Q)).row :=
    (IP.Greedy.order_spec (overQ Q) ∅ rfl).2
  refine ⟨hi, Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨IP.Greedy.order (overQ Q) ∅ rfl i, rfl⟩
  · change finrank ℚ (Submodule.span ℚ (Set.range (overQ Q).row)) ≤
      finrank ℚ (Submodule.span ℚ (Set.range (overQ (boxProblemsAtBoundedRatio_aux_rows Q)).row))
    rw [finrank_span_eq_card hi, Fintype.card_fin, rank_eq_finrank_span_row]

/-- Clearing a common denominator on the left does not change the equation space. -/
private theorem boxProblemsAtBoundedRatio_aux_scale (Q : Mat ℤ m n) (v : IP.Fractions n) :
    overQ ((factor v : ℤ) • Q) = (factor v : ℚ) • overQ Q := by
  ext
  simp [overQ]

private theorem boxProblemsAtBoundedRatio_aux_presentation (Q : Mat ℤ m n) (v : IP.Fractions n) :
    Cap.Presents ((factor v : ℤ) • boxProblemsAtBoundedRatio_aux_rows Q) (Cap.rowSpace Q) := by
  obtain ⟨hi, he⟩ := boxProblemsAtBoundedRatio_aux_span Q
  have hs : LinearIndependent ℚ
      (overQ ((factor v : ℤ) • boxProblemsAtBoundedRatio_aux_rows Q)).row := by
    rw [boxProblemsAtBoundedRatio_aux_scale]
    exact hi.units_smul (fun _ ↦ Units.mk0 (factor v : ℚ) (posQ v).ne')
  refine ⟨hs, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (overQ ((factor v : ℤ) • boxProblemsAtBoundedRatio_aux_rows Q)).row i ∈ _
    rw [boxProblemsAtBoundedRatio_aux_scale]
    exact Submodule.smul_mem _ (factor v : ℚ) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← he]
    exact (finrank_span_eq_card hi).trans_le (finrank_span_eq_card hs).symm.le

end

section
open Shared Shared.Lattice
variable {n m D g a : ℕ}

/-- The clipped instance in coordinates relative to its lower corner. Multiplying
the equations by the common denominator permits a nonintegral translate. -/
private def boxProblemsAtBoundedRatio_aux_query (Q : Mat ℤ m n) (B : Box n) (l u : Fin n → ℤ) :
    Center.Data :=
  let A := boxProblemsAtBoundedRatio_aux_rows Q
  let T := (factor B.y₀ : ℤ) • A
  { p := (overQ Q).rank
    n := n
    L := { B.labels with r := B.labels.r - label B.labels l }
    sys := ⟨T, A *ᵥ clearVec B.y₀ - T *ᵥ l, fun _ ↦ some 0, fun j ↦ some (u j - l j)⟩
    c := TrimodularIP.Short.integers (-B.profit) }

private theorem boxProblemsAtBoundedRatio_aux_eligible
    (Q : Mat ℤ m n) (B : Box n) (l u : Fin n → ℤ)
    (hD : μ (kernel Q) ≤ D) (hg : B.labels.m ≤ g) (ha : RegularBound D a) :
    Pricing.Eligible D g a (Bits.replicate (boxProblemsAtBoundedRatio_aux_query Q B l u)
      (width l u)) := by
  have cap : Cap.AtMost (Cap.rowSpace Q) D := by
    rw [← Cap.atMost_dual_iff, Cap.dual_rowSpace]
    exact μ_le_iff.mp hD
  have surj := Bits.label_surjective (width l u)
  have repeated := Replication.presents surj (boxProblemsAtBoundedRatio_aux_presentation Q B.y₀)
  have small := (Replication.atMost_copies_iff surj).mpr cap
  refine ⟨repeated.1, repeated.2.symm ▸ small, ?_, hg, Pricing.replicate_pins _ _, fun _ ↦ rfl⟩
  have bd := ha.1 _ ⟨_, inferInstance, _, μ_le_iff.mpr small,
    Or.inl ((coordinateMinor_iff_hasMinor _ _).mpr Shared.Minor.refl.has)⟩
  exact show d₂ (Cap.rowSpace _) ≤ a from repeated.2.symm ▸ bd

private theorem boxProblemsAtBoundedRatio_aux_equation (Q : Mat ℤ m n) (v : IP.Fractions n)
    (l x : Fin n → ℤ) :
    let A := boxProblemsAtBoundedRatio_aux_rows Q
    let T := (factor v : ℤ) • A
    T *ᵥ x = A *ᵥ clearVec v - T *ᵥ l ↔
      (fun i ↦ ((l + x) i : ℚ) - v.val i) ∈ kernel Q := by
  intro A T
  have hk : kernel Q = kernel A := by
    exact (Cap.dual_rowSpace Q).symm.trans
      ((congrArg Binary.dual (boxProblemsAtBoundedRatio_aux_span Q).2.symm).trans
        (Cap.dual_rowSpace A))
  rw [eq_sub_iff_add_eq, add_comm, ← mulVec_add, hk]
  change _ ↔ intVec ℚ (l + x) - v.val ∈ kernel A
  rw [kernel, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero]
  have eq (y z : Fin (overQ Q).rank → ℤ) : y = z ↔ intVec ℚ y = intVec ℚ z := by
    simp [funext_iff, intVec]
  rw [eq, show intVec ℚ (T *ᵥ (l + x)) = overQ T *ᵥ intVec ℚ (l + x) from
      funext ((Int.castRingHom ℚ).map_mulVec T (l + x)),
    show intVec ℚ (A *ᵥ clearVec v) = overQ A *ᵥ intVec ℚ (clearVec v) from
      funext ((Int.castRingHom ℚ).map_mulVec A (clearVec v)), cleared,
    mulVec_smul, boxProblemsAtBoundedRatio_aux_scale, smul_mulVec, smul_right_inj (posQ v).ne']

private def boxProblemsAtBoundedRatio_aux_clip (B : Box n) (l u : Fin n → ℤ) : Box n :=
  { B with lower := some ∘ l, upper := some ∘ u }

private theorem boxProblemsAtBoundedRatio_aux_feasible (Q : Mat ℤ m n) (B : Box n)
    (l u x : Fin n → ℤ) :
    (boxProblemsAtBoundedRatio_aux_query Q B l u).problem.Feasible x ↔
      (boxProblemsAtBoundedRatio_aux_clip B l u).Feasible (kernel Q) (l + x) := by
  have lab : label B.labels (l + x) = label B.labels l + label B.labels x := by
    simp [label, IP.evaluate, add_smul, Finset.sum_add_distrib]
  have he := boxProblemsAtBoundedRatio_aux_equation Q B.y₀ l x
  have hw : IP.Within (fun _ ↦ some 0) (fun i ↦ some (u i - l i)) x ↔
      IP.Within (some ∘ l) (some ∘ u) (l + x) := by
    simp [IP.Within, le_sub_iff_add_le, add_comm]
  change ((_ ∧ IP.Within (fun _ ↦ some 0) (fun i ↦ some (u i - l i)) x) ∧
    label B.labels x = B.labels.r - label B.labels l) ↔
      (_ ∧ IP.Within (some ∘ l) (some ∘ u) (l + x) ∧ label B.labels (l + x) = B.labels.r)
  rw [lab, eq_sub_iff_add_eq, add_comm (label B.labels x), hw, and_assoc]
  exact and_congr he Iff.rfl

private theorem boxProblemsAtBoundedRatio_aux_cost (Q : Mat ℤ m n) (B : Box n)
    (l u x : Fin n → ℤ) :
    IP.evaluate (boxProblemsAtBoundedRatio_aux_query Q B l u).problem.c x =
      -((B.profit ⬝ᵥ x : ℤ) : ℚ) := by
  change IP.evaluate (TrimodularIP.Short.integers (-B.profit)).val x = _
  rw [TrimodularIP.Short.neg_val, IP.evaluate_eq_dot, neg_dotProduct]
  simp [dotProduct, intVec]

/-- After summing each block of bits, restore the lower corner. -/
private theorem boxProblemsAtBoundedRatio_aux_decode
    (Q : Mat ℤ m n) (B : Box n) (l u : Fin n → ℤ) (hl : l ≤ u)
    (out : Value)
    (h : Returns (Bits.replicate (boxProblemsAtBoundedRatio_aux_query Q B l u)
      (width l u)).problem.Correct out) :
    ∃ (b : Bool) (x : Fin (Bits.total (width l u)) → ℤ),
      out = .pair (.bit b) (if b then .pair (.bit false) (.integerVector x) else .bit false) ∧
      (b = true → (boxProblemsAtBoundedRatio_aux_clip B l u).Correct (kernel Q)
        (.optimal (l + Bits.collect (width l u) x))) ∧
      (¬ b = true → (boxProblemsAtBoundedRatio_aux_clip B l u).Correct (kernel Q)
        .infeasible) := by
  let J := boxProblemsAtBoundedRatio_aux_query Q B l u
  have hw : Bits.Window J (width l u) :=
    ⟨fun _ ↦ rfl, fun i ↦ congrArg some (width_eq hl i).symm⟩
  have enc (y : Fin n → ℤ)
      (hy : (boxProblemsAtBoundedRatio_aux_clip B l u).Feasible (kernel Q) y) :
      J.problem.Feasible (y - l) :=
    (boxProblemsAtBoundedRatio_aux_feasible Q B l u _).mpr (by simpa using hy)
  obtain ⟨z, rfl, hz⟩ := h
  have ans := (Bits.exactReplication J _ hw).2.2 z hz
  cases z with
  | infeasible =>
    exact ⟨false, 0, rfl, by simp, fun _ y hy ↦ ans _ (enc y hy)⟩
  | unbounded x d => exact (Bits.not_unbounded (D := J) (w := width l u) x d hz).elim
  | optimal x =>
    let v := Bits.collect (width l u) x
    refine ⟨true, x, rfl, fun _ ↦ ⟨(boxProblemsAtBoundedRatio_aux_feasible Q B l u v).mp
      ans.1, fun y hy ↦ ?_⟩, by simp⟩
    have cmp := ans.2 _ (enc y hy)
    change IP.evaluate J.problem.c v ≤ IP.evaluate J.problem.c (y - l) at cmp
    rw [boxProblemsAtBoundedRatio_aux_cost, boxProblemsAtBoundedRatio_aux_cost,
      neg_le_neg_iff, Int.cast_le, dotProduct_sub] at cmp
    rw [dotProduct_add]
    exact sub_le_iff_le_add'.mp cmp

variable {Ω : Type*} {E : Env Ω} {N M : Ω → ℕ}
  {Q : ∀ i, Mat ℤ (M i) (N i)} {B : ∀ i, Box (N i)}
  {l u : ∀ i, Fin (N i) → ℤ}

/-- The shifted target is computed in the supplied numbering, by Euclidean
division on the lower endpoints and lookup in the addition table. -/
private theorem boxProblemsAtBoundedRatio_aux_labels
    {L : ∀ i, Labelling.{0} (N i)} (hs : ∀ i, E.oracle i = silent)
    (t : SP E fun i ↦ (L i).input) (lo : SP E fun i ↦ .integerVector (l i)) :
    ISP E fun i ↦ ({ L i with r := (L i).r - label (L i) (l i) } : Labelling (N i)).input := by
  refine (t.evaluateZ lo hs).share hs fun F f x ↦ ?_
  have r : SP F (fun i ↦ .element (L i).e ((L i).r - label (L i) (l i))) :=
    (t.labellingGroup.pull f).groupSub (t.snd.snd.pull f) x
  exact ((t.fst.pull f).both ((t.snd.fst.pull f).both r)).integer (f.silent hs)

private theorem boxProblemsAtBoundedRatio_aux_write
    (hs : ∀ i, E.oracle i = silent)
    (hq : SP E fun i ↦ .integerMatrix (Q i))
    (hb : SP E fun i ↦ (B i).input)
    (lo : SP E fun i ↦ .integerVector (l i))
    (hi : SP E fun i ↦ .integerVector (u i)) :
    ISP E fun i ↦ (boxProblemsAtBoundedRatio_aux_query (Q i) (B i) (l i) (u i)).input := by
  have mat : SP E (fun i ↦ .mat (overQ (Q i))) := hq
  have rows : SP E (fun i ↦ .integerMatrix (boxProblemsAtBoundedRatio_aux_rows (Q i))) :=
    mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))
  have scaled := GroupConstrainedIP.Intervals.scale (t := fun i ↦ (factor (B i).y₀ : ℤ))
    rows ((factors hb.fst).congr fun _ ↦ by simp)
  have rhs := (rows.matrixVecZ (clearProgram hb.fst)).subHeights (scaled.matrixVecZ lo)
  have lower : SP E (fun i ↦ .ends fun _ : Fin (N i) ↦ some 0) := by
    refine lo.len.vec fun F _ _ ↦ ?_
    exact ((Run.yes F).both (.zeroQ F)).congr fun _ ↦ by simp [Value.endpoint]
  have upper : SP E (fun i ↦ .ends fun j ↦ some (u i j - l i j)) := by
    refine lo.len.vec fun F f j ↦ ?_
    exact ((Run.yes F).both (((hi.subHeights lo).pull f).entry j)).congr fun _ ↦ rfl
  have obj : SP E (fun i ↦ .fractions (TrimodularIP.Short.integers (-(B i).profit))) :=
    (negProgram hb.snd.snd.snd.fst).both (lo.len.vector fun F _ _ ↦
      (Run.oneQ F).congr fun _ ↦ by simp [TrimodularIP.Short.integers])
  exact (boxProblemsAtBoundedRatio_aux_labels hs hb.snd.snd.snd.snd lo).pair
    ((scaled.both (rhs.both (lower.both (upper.both obj)))).integer hs)

end

section
open Shared Shared.Lattice
variable {n D g a : ℕ}

/-- The information about the original problem that must survive the finite call. -/
private def boxProblemsAtBoundedRatio_aux_restore (B : Box n) (L : RationalSpace (Fin n))
    (l u : Fin n → ℤ) (ray : Value) : Prop :=
  let S := boxProblemsAtBoundedRatio_aux_clip B l u
  (S.Correct L .infeasible → B.Correct L .infeasible) ∧
  ∃ (b : Bool) (w : Fin n → ℤ),
    ray = .pair (.bit b) (if b then .integerVector w else .bit false) ∧
    ∀ y, S.Correct L (.optimal y) →
      B.Correct L (if b then .unbounded y w else .optimal y)

variable {Ω : Type*} {E : Env Ω} {N M : Ω → ℕ}
  {Q : ∀ i, Mat ℤ (M i) (N i)} {B : ∀ i, Box (N i)}
  {L : ∀ i, RationalSpace (Fin (N i))} {l u y : ∀ i, Fin (N i) → ℤ} {ray : Ω → Value}

private theorem boxProblemsAtBoundedRatio_aux_point
    (point : Act E fun i ↦ .integerVector (y i)) (reply : Act E ray)
    (restore : ∀ i, boxProblemsAtBoundedRatio_aux_restore (B i) (L i) (l i) (u i) (ray i))
    (best : ∀ i, (boxProblemsAtBoundedRatio_aux_clip (B i) (l i) (u i)).Correct (L i)
      (.optimal (y i))) :
    Computes E fun i ↦ Returns ((B i).Correct (L i)) := by
  choose b w eq ok using fun i ↦ (restore i).2
  have tag := actCongr reply eq
  let C := fun i ↦ b i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr tag.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · have dir := actCongr (actOn tag.snd C) fun i ↦ ite_eq_left i.2
    have yes := (actOn point.len C).bool true
    refine ⟨_, yes.pair (yes.pair ((actOn point C).pair dir)),
      fun i ↦ ⟨.unbounded (y i.val) (w i.val), rfl, ?_⟩⟩
    have ans := ok i.val _ (best i.val)
    rwa [ite_eq_left i.2] at ans
  let F := fun i ↦ ¬ C i
  have pt := actOn point F
  refine ⟨_,(pt.len.bool true).pair ((pt.len.bool false).pair pt),
    fun i ↦ ⟨.optimal (y i.val), rfl, ?_⟩⟩
  have ans := ok i.val _ (best i.val)
  rwa [ite_eq_right i.2] at ans

/-- The fixed-bound binary solver implements the bounded optimization step on
a pinned replication. It is called with its strong time bound, so neither price
magnitudes nor the denominators clearing the translate enter the time budget. -/
private theorem boxProblemsAtBoundedRatio_aux_finite
    (ha : RegularBound D a) (solve : Pricing.StrongAt D g a)
    (seed : Act E fun _ ↦ Seed.seed true)
    (hq : Act E fun i ↦ .integerMatrix (Q i))
    (hb : Act E fun i ↦ (B i).input)
    (lo : Act E fun i ↦ .integerVector (l i))
    (hi : Act E fun i ↦ .integerVector (u i))
    (reply : Act E ray)
    (cap : ∀ i, μ (kernel (Q i)) ≤ D) (order : ∀ i, (B i).labels.m ≤ g)
    (le : ∀ i, l i ≤ u i)
    (bounds : ∀ i j, width (l i) (u i) j ≤ 2 * (N i + g) * D)
    (restore : ∀ i, boxProblemsAtBoundedRatio_aux_restore (B i) (kernel (Q i))
      (l i) (u i) (ray i)) :
    Computes E fun i ↦ Returns ((B i).Correct (kernel (Q i))) := by
  let J := fun i ↦ boxProblemsAtBoundedRatio_aux_query (Q i) (B i) (l i) (u i)
  let w := fun i ↦ width (l i) (u i)
  let K := fun i ↦ Bits.replicate (J i) (w i)
  have query : Act E (fun i ↦ (J i).input) :=
    computeAct seed (hq.pair (hb.pair (lo.pair hi))) fun _ hs x ↦
      boxProblemsAtBoundedRatio_aux_write (B := B) hs x.fst x.snd.fst x.snd.snd.fst x.snd.snd.snd
  have hw : Act E (fun i ↦ Pricing.widths (w i)) :=
    mapAct seed (lo.pair hi) fun F x ↦ TrimodularIP.Short.Translation.widthsCode x.fst x.snd
      (((Run.const F 2).mul (x.fst.len.add (Run.const F g))).mul (Run.const F D)) bounds
  have arg := Pricing.replicateAct (J := J) (w := w) seed hw query
  have hn := indexBound lo.len
  have copies := indexBound (Pricing.totalAct seed hw)
  have size : Time E.N (fun i ↦ (K i).size) :=
    ((hn.add copies).add (.const g)).mono fun i ↦
      Nat.add_le_add (Nat.add_le_add (Matrix.rank_le_width (overQ (Q i))) le_rfl) (order i)
  obtain ⟨program, d, e, run⟩ := solve
  obtain ⟨out, hout, ok⟩ := subroutine (P := fun i ↦ Returns (K i).problem.Correct) arg size
    fun i ↦ run (K i) (boxProblemsAtBoundedRatio_aux_eligible _ _ _ _ (cap i) (order i) ha)
  choose b x eq best none using fun i ↦
    boxProblemsAtBoundedRatio_aux_decode (Q i) (B i) (l i) (u i) (le i) (out i) (ok i)
  have tag := actCongr hout eq
  let C := fun i ↦ b i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr tag.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · have data := actCongr (actOn tag.snd C) fun i ↦ ite_eq_left i.2
    have pt := Pricing.collectAct (w := fun i : {i // C i} ↦ w i.val)
      (actOn seed C) (actOn hw C) data.snd
    have y := mapAct (actOn seed C) ((actOn lo C).pair pt)
      (fun _ z ↦ z.fst.addHeights z.snd)
    exact boxProblemsAtBoundedRatio_aux_point (B := fun i ↦ B i.val) y (actOn reply C)
      (fun i ↦ restore i.val) (fun i ↦ best i.val i.2)
  have no := (actOn lo.len (fun i ↦ ¬ C i)).bool false
  exact ⟨_, no.pair no, fun i ↦ ⟨.infeasible, rfl, (restore i.val).1 (none i.val i.2)⟩⟩

end

section
variable {D g a n : ℕ}

/-- Expose the readable tag and the two postconditions of Lemma 2.8.
The payload on the negative branch is never inspected. -/
private theorem boxProblemsAtBoundedRatio_aux_narrowed
    (B : Box n) (L : RationalSpace (Fin n)) (v : Value)
    (h : B.Narrowed L (2 * (finrank ℚ L + g - 1) * D) v) :
    ∃ (b : Bool) (l u : Fin n → ℤ) (ray : Value),
      v = .pair (.bit b) (if b then
        .pair (.pair (.integerVector l) (.integerVector u)) ray else .bit false) ∧
      (¬ b = true → B.Correct L .infeasible) ∧
      (b = true → l ≤ u ∧
        (∀ i, width l u i ≤ 2 * (n + g) * D) ∧
        boxProblemsAtBoundedRatio_aux_restore B L l u ray) := by
  rcases h with ⟨hv, no⟩ | ⟨l, u, ray, hv, le, _, _, bound, feas, back⟩
  · exact ⟨false, 0, 0, .bit false, hv, fun _ ↦ no, by simp⟩
  refine ⟨true, l, u, ray, hv, by simp, fun _ ↦ ⟨le, ?_, ?_, ?_⟩⟩
  · have dim : finrank ℚ L ≤ n := by simpa using L.finrank_le
    intro i
    exact (Int.toNat_le.mpr (bound i)).trans
      (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega)))
  · intro no y hy
    obtain ⟨x, hx⟩ := feas.mpr ⟨y, hy⟩
    exact no x hx
  · rcases back with ⟨eq, ok⟩ | ⟨w, eq, _, _, _, _, ok⟩
    · exact ⟨false, 0, eq, ok⟩
    exact ⟨true, w, eq, fun y hy ↦ ok y hy.1⟩

variable {Ω : Type*} {E : Env Ω} {N M : Ω → ℕ}
  {Q : ∀ i, Mat ℤ (M i) (N i)} {B : ∀ i, Box (N i)}
  {v : Ω → Value}

private theorem boxProblemsAtBoundedRatio_aux_post
    (ha : RegularBound D a) (solve : Shared.Pricing.StrongAt D g a)
    (seed : Act E fun _ ↦ Seed.seed true)
    (hq : Act E fun i ↦ .integerMatrix (Q i))
    (hb : Act E fun i ↦ (B i).input) (hv : Act E v)
    (cap : ∀ i, μ (kernel (Q i)) ≤ D) (order : ∀ i, (B i).labels.m ≤ g)
    (ok : ∀ i, (B i).Narrowed (kernel (Q i))
      (2 * (finrank ℚ (kernel (Q i)) + g - 1) * D) (v i)) :
    Computes E fun i ↦ Returns ((B i).Correct (kernel (Q i))) := by
  choose b l u ray eq no yes using fun i ↦
    boxProblemsAtBoundedRatio_aux_narrowed (B i) _ _ (ok i)
  have tag := actCongr hv eq
  let C := fun i ↦ b i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr tag.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · have payload := actCongr (actOn tag.snd C) fun i ↦ ite_eq_left i.2
    exact boxProblemsAtBoundedRatio_aux_finite (B := fun i ↦ B i.val) ha solve
      (actOn seed C) (actOn hq C) (actOn hb C) payload.fst.fst payload.fst.snd payload.snd
      (fun i ↦ cap i.val) (fun i ↦ order i.val)
      (fun i ↦ (yes i.val i.2).1) (fun i ↦ (yes i.val i.2).2.1)
      (fun i ↦ (yes i.val i.2).2.2)
  have f := (actOn hq.len (fun i ↦ ¬ C i)).bool false
  exact ⟨_, f.pair f, fun i ↦ ⟨.infeasible, rfl, no i.val i.2⟩⟩

end

section
variable {Ω : Type*} {E : Env Ω} {x y : Ω → Value}

private theorem boxProblemsAtBoundedRatio_aux_finish
    {N : Ω → ℕ} {src : Ω → Value} {hw : Time N fun i ↦ (start (src i)).words}
    {accept : Ω → Value → Prop}
    (h : ProgramBounds.Fast (make N (fun i ↦ start (src i)) hw)
      (fun i ↦ .pair (x i) (y i)))
    (post : ∀ F : Env Ω, Act F x → Act F y → Computes F accept) :
    ∃ (q : Program) (d e : ℕ), ∀ i, StrongRun q d e (N i) (src i) (accept i) := by
  let A := make N (fun i ↦ start (src i)) hw
  have fit := ProgramBounds.Fast.fit h
  let F : Env Ω := ⟨fun _ ↦ silent, N, fun i ↦ .pair (x i) (y i), A.pre, fit.1, fit.2⟩
  have arg : Act F (fun i ↦ .pair (x i) (y i)) := Act.arg _ rfl
  obtain ⟨out, ⟨r, b, k, bt, bw⟩, ok⟩ := post F arg.fst arg.snd
  obtain ⟨q, a, f, fc, atime, aw⟩ := h
  obtain ⟨d, hd⟩ := Time.bound ((atime.add bt).add (.const 1))
  obtain ⟨e, he⟩ := aw.max bw
  exact ⟨.comp q (.code r), d, e, fun i ↦
    ⟨_, _, .comp (f i) (.code (k i)), by simp [Cost.join, fc i, (Seed.Integral.noCalls (k i)).1],
      hd i, he i (start (src i)).width le_rfl, ok i⟩⟩

end

/-- Bundle the promised instances so the bounds and code below are uniform
in both dimensions and in all numerical and group data. -/
private structure boxProblemsAtBoundedRatio_aux_instance (D g : ℕ) where
  n : ℕ
  p : ℕ
  L : RationalSpace (Fin n)
  A : Presentation n p
  B : Box n
  describes : A.Describes L
  cap : μ L ≤ D
  order : B.labels.m ≤ g

private theorem boxProblemsAtBoundedRatio_aux_algorithm
    (D g : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ i : boxProblemsAtBoundedRatio_aux_instance D g,
      StrongRun q d e (i.n + i.p) (i.B.problemInput i.A) (Returns (i.B.Correct i.L)) := by
  obtain ⟨a, ha⟩ := boundedDistanceToRegularity D hD
  obtain ⟨binary, strong⟩ := Shared.Pricing.pricingEquivalence D g a
  have solve := strong.mp (binary.mp (Shared.Pricing.binarySolver D g hD hg a))
  obtain ⟨clip, d, e, hr⟩ := narrowBoxes D g hD hg
  obtain ⟨chart, d', e', hc⟩ := chartsAndSmallBases.2 D hD
  let I := boxProblemsAtBoundedRatio_aux_instance D g
  let N := fun i : I ↦ i.n + i.p
  let src := fun i : I ↦ i.B.problemInput i.A
  have run := fun i : I ↦ hr i.L i.A i.B i.describes i.cap i.order
  have words : Time N (fun i ↦ (start (src i)).words) := by
    refine (((Small.base.add (.const 2)).pow d) : Time N _).mono fun i ↦ ?_
    obtain ⟨_, _, f, _, ht, _⟩ := run i
    exact (ProgramBounds.execSize f).1.trans ht
  let E := make N (fun i ↦ start (src i)) words
  have arg : Act E (fun i ↦ start (src i)) := Act.arg _ rfl
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have box : Act E (fun i ↦ i.B.input) := arg.snd.snd.snd
  have prep : Act E (fun i ↦ start (.pair (.idx i.n) i.A.input)) :=
    seed.pair (box.fst.fst.len.pair arg.snd.fst)
  obtain ⟨v, hv, ok⟩ := ProgramBounds.Fast.call (.act arg)
    (show Time E.N N from Small.base) run
  obtain ⟨mat, hm, good⟩ := ProgramBounds.Fast.call (.act prep)
    (show Time E.N N from Small.base) (fun i ↦ hc i.L i.A i.describes i.cap)
  choose k m Φ Q eq hQ using good
  have payload := ProgramBounds.Fast.pair
    (ProgramBounds.Fast.act (seed.pair box))
    (ProgramBounds.Fast.pair hm hv)
  refine boxProblemsAtBoundedRatio_aux_finish (src := src) (hw := words) payload ?_
  intro F input data
  have equations := (actCongr data.fst eq).snd
  have ker : ∀ i : I, kernel (Q i) = i.L := fun i ↦ (hQ i).2.1
  have cap : ∀ i, μ (kernel (Q i)) ≤ D := fun i ↦ (ker i).symm ▸ i.cap
  have narrow : ∀ i : I, i.B.Narrowed (kernel (Q i))
      (2 * (finrank ℚ (kernel (Q i)) + g - 1) * D) (v i) := by
    intro i
    rw [ker]
    exact ok i
  obtain ⟨out, act, res⟩ := boxProblemsAtBoundedRatio_aux_post (B := fun i : I ↦ i.B)
    ha solve input.fst equations input.snd data.snd cap (fun i ↦ i.order) narrow
  refine ⟨out, act, fun i ↦ ?_⟩
  simpa only [ker] using res i

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio), proved in Section 4.1.
For fixed bounds D on μ and g on the label group order, solve (1.3) deterministically
in strongly polynomial time, given integral equations or an integral basis.
The unbounded answer includes a feasible point and an improving direction. -/
theorem boxProblemsAtBoundedRatio (D g : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ {n p : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n p) (B : Box n), A.Describes L → μ L ≤ D → B.labels.m ≤ g →
      StrongRun q d e (n + p) (B.problemInput A) (Returns (B.Correct L)) := by
  obtain ⟨q, d, e, run⟩ := boxProblemsAtBoundedRatio_aux_algorithm D g hD hg
  exact ⟨q, d, e, fun L A B hA hL hB ↦ run ⟨_, _, L, A, B, hA, hL, hB⟩⟩

end GroupOptimization.DeltaModularIP
