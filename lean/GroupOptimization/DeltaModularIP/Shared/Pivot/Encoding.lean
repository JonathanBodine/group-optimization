import GroupOptimization.DeltaModularIP.Shared.Pivot.Reading
import GroupOptimization.DeltaModularIP.Shared.Pricing.Size
import GroupOptimization.DeltaModularIP.Shared.Replication.Read

/-! # Encoding the translated box and its binary expansion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

theorem boxCode (hs : ∀ i, E.oracle i = silent)
    (fp : SP E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (t : SP E (fun i ↦ (R i).input)) (q : SP E (fun i ↦ (Q i).input)) :
    ISP E (fun i ↦ ((F i).box (R i) (Q i)).input) := by
  have l := q.snd.snd.snd.fst
  have u := q.snd.snd.snd.snd.fst
  have lab := shiftedCode (F := F) hs t fp.snd.fst l
  have c := costCode h fp.fst fp.snd.fst l.len q.snd.snd.fst
  have rhs := negProgram (fp.snd.snd.matrixVecZ l)
  have lo : SP E (fun i ↦ .ends fun _ : Fin (I i).m ↦ some 0) := by
    refine l.len.vec fun D _ _ ↦ ?_
    exact ((Run.yes D).both (.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  have hi : SP E (fun i ↦ .ends fun j ↦ some ((Q i).upper j - (Q i).lower j)) := by
    refine l.len.vec fun D k j ↦ ?_
    exact ((Run.yes D).both (((u.subHeights l).pull k).entry j)).congr fun _ ↦ rfl
  exact lab.pair ((fp.snd.snd.both (rhs.both (lo.both (hi.both c)))).integer hs)

theorem boxAct (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (t : Act E (fun i ↦ (R i).input)) (q : Act E (fun i ↦ (Q i).input)) :
    Act E (fun i ↦ ((F i).box (R i) (Q i)).input) :=
  computeAct seed (fp.pair (t.pair q)) fun _ hs x ↦
    boxCode (R := R) (Q := Q) hs x.fst h x.snd.fst x.snd.snd

/-- Execute just the expansion, retaining the original costs. -/
theorem binaryAct (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (t : Act E (fun i ↦ (R i).input)) (q : Act E (fun i ↦ (Q i).input)) :
    Act E (fun i ↦ ((F i).binary (R i) (Q i)).input) :=
  Pricing.replicateAct (J := fun i ↦ (F i).box (R i) (Q i))
    (w := fun i ↦ Shared.Lattice.width (Q i).lower (Q i).upper) seed
    q.snd.snd.snd.snd.snd (boxAct seed fp h t q)

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end

/-!
# Correctness of the binary call for a row pivot

The cap is controlled by the normalized minors of the equations. The
possibly larger quotient used by this call affects only the group order.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix GroupSFM GroupOptimization.DeltaModularIP.Shared.Lattice Pricing Replication

variable {I : Instance} {Δ a : ℕ} (F : Data I) {R : Labelling.{0} I.n}

theorem binary_eligible (hF : F.Valid Δ) (hR : IsTable F.B R) (hi : I.Promised Δ)
    (ha : d₂ I.kernel ≤ a) (Q : Window.Query I Δ) :
    Eligible Δ Δ a (F.binary R Q) := by
  let π := Bits.label (width Q.lower Q.upper)
  have hπ : Function.Surjective π := Bits.label_surjective _
  have hp := presents hπ hF.presentation
  refine ⟨hp.1, ?_, ?_, hR.1.trans_le hF.det_le,
    replicate_pins (F.box R Q) (width Q.lower Q.upper), fun _ ↦ rfl⟩
  · change Cap.AtMost (Cap.rowSpace (F.H.submatrix id π)) Δ
    rw [hp.2, atMost_copies_iff hπ]
    exact (equations_atMost (C := I.A) hi.1 hi.2).mono (Nat.div_le_self _ _)
  · change d₂ (Cap.rowSpace (F.H.submatrix id π)) ≤ a
    rw [hp.2, d₂_copies hπ]
    exact ha

theorem binary_correct (hF : F.Valid Δ) (hR : IsTable F.B R) {Q : Window.Query I Δ}
    (hQ : Q.Valid) (z : IP.Answer (Bits.total (width Q.lower Q.upper)))
    (hz : (F.binary R Q).problem.Correct z) :
    match z with
    | .infeasible => Q.Best none
    | .optimal y => Q.Best (some (F.decode (Q.lower + Bits.collect (width Q.lower Q.upper) y)))
    | .unbounded _ _ => False := by
  have hb := Bits.correct_recover (F.window R Q hQ) z hz
  cases z with
  | infeasible => exact fun _ hv ↦ hb _ (F.box_encode hF hR hQ hv)
  | optimal y => exact F.box_optimal hF hR hQ hb
  | unbounded x d =>
    exact Bits.not_unbounded (D := F.box R Q) (w := width Q.lower Q.upper) x d hz

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

/-!
# Pricing budget for the pivot construction

The equation matrix annihilates the image of the working vertex. Only
the distance to the lower corner contributes to the demand bound.
The original objective is handled separately by weight compression.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix GroupSFM GroupSFM.Machine GroupOptimization.DeltaModularIP.Shared.Lattice Pricing

section Bounds

variable {I : Instance} {Δ : ℕ} (F : Data I) {R : Labelling.{0} I.n} {Q : Window.Query I Δ}

theorem entry_bound (hF : F.Valid Δ) (i j) : |F.H i j| ≤ ((2 * Δ : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact hF.bound i j

theorem annihilates (hF : F.Valid Δ) (x : Fin I.n → ℚ) :
    overQ F.H *ᵥ (overQ I.A *ᵥ x) = 0 := by
  funext i
  have hi : (overQ F.H).row i ∈ I.kernel := by
    rw [← hF.presentation.2]
    exact Submodule.subset_span ⟨i, rfl⟩
  change (overQ I.A)ᵀ *ᵥ (overQ F.H).row i = 0 at hi
  change (overQ F.H).row i ⬝ᵥ (overQ I.A *ᵥ x) = 0
  rw [dotProduct_mulVec, ← mulVec_transpose, hi, zero_dotProduct]

theorem demand_bound (hF : F.Valid Δ) (hQ : Q.Valid) (i) :
    |(-(F.H *ᵥ Q.lower)) i| ≤ ((I.m * (2 * Δ) * (I.n * Δ) : ℕ) : ℤ) :=
  shifted_demand (F.entry_bound hF) (F.annihilates hF Q.v.val) hQ.residual i

end Bounds

/-- Time parameter for applying the weighted solver, before cost compression. -/
theorem binaryTime {Ω : Type*} {N : Ω → ℕ} {Δ : ℕ} {I : Ω → Instance}
    {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n} {Q : ∀ i, Window.Query (I i) Δ}
    (hm : Time N (fun i ↦ (I i).m)) (hn : Time N (fun i ↦ (I i).n))
    (hF : ∀ i, (F i).Valid Δ) (hR : ∀ i, IsTable (F i).B (R i)) (hQ : ∀ i, (Q i).Valid) :
    Time N (fun i ↦ ((F i).binary (R i) (Q i)).size +
      (nonobjective ((F i).binary (R i) (Q i))).width) := by
  have hr := (hm.mul (.const (2 * Δ))).mul (hn.mul (.const Δ))
  exact replicateTime (J := fun i ↦ (F i).box (R i) (Q i))
    (w := fun i ↦ width (Q i).lower (Q i).upper)
    (W := fun i ↦ 2 * (I i).n * Δ) (g := fun _ ↦ Δ)
    (Δ := fun _ ↦ 2 * Δ) (r := fun i ↦ (I i).m * (2 * Δ) * ((I i).n * Δ))
    (hm.mono fun i ↦ Nat.sub_le _ _) hm (((Small.const 2).mul hn).mul (.const Δ))
    (.const Δ) (.const (2 * Δ).size) (hr.mono fun _ ↦ Nat.size_le_self _)
    (fun i j ↦ Int.toNat_le.mpr ((hQ i).width j)) (fun i ↦ (hR i).1.trans_le (hF i).det_le)
    (fun i ↦ (F i).entry_bound (hF i)) (fun i ↦ (F i).demand_bound (hF i) (hQ i))

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

/-!
# Reading any correct answer to the compressed query

Only the optimal branch contains a vector to decode. Its grouped bits
specify the increments of the original row values. Solve the square
pivot system after adding back the lower endpoint.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

open Shared.Lattice Pricing

theorem decodeCode {z : ∀ i, Vec ℤ (I i).m} (h : ∀ i, (F i).Valid Δ)
    (hs : ∀ i, E.oracle i = silent) (fp : SP E (fun i ↦ (F i).input))
    (hz : SP E (fun i ↦ .integerVector (z i))) :
    ISP E (fun i ↦ .integerVector ((F i).decode (z i))) := by
  have inv := fp.fst.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (h i).nonsingular)
  exact inv.latticeSolve (fp.snd.fst.matrixVecZ hz) hs

theorem pointAct (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (q : Act E (fun i ↦ (Q i).input))
    {y : ∀ i, Vec ℤ (Bits.total (width (Q i).lower (Q i).upper))}
    (hy : Act E (fun i ↦ .integerVector (y i))) :
    Act E (fun i ↦ .integerVector ((F i).decode ((Q i).lower +
      Bits.collect (width (Q i).lower (Q i).upper) (y i)))) := by
  have c := Pricing.collectAct (w := fun i ↦ width (Q i).lower (Q i).upper) seed
    q.snd.snd.snd.snd.snd hy
  have a := fp.pair (q.snd.snd.snd.fst.pair c)
  exact computeAct seed a fun _ hs x ↦ decodeCode h hs x.fst (x.snd.fst.addHeights x.snd.snd)

theorem splitAnswer {I : Instance} {F : Data I} {R : Labelling.{0} I.n}
    {Q : Window.Query I Δ} {a : ℕ} {v : Value}
    (h : F.Valid Δ) (ht : IsTable F.B R) (hq : Q.Valid)
    (ok : Eligible Δ Δ a (F.binary R Q))
    (hv : reply (some (compress (F.binary R Q))) v) :
    ∃ (b : Bool) (y : Vec ℤ (Bits.total (width Q.lower Q.upper))),
      v = .pair (.bit b) (if b then .pair (.bit false) (.integerVector y) else .bit false) ∧
      (b = true → Q.Best (some (F.decode (Q.lower + Bits.collect (width Q.lower Q.upper) y)))) ∧
      (¬ b = true → Q.Best none) := by
  obtain ⟨z, rfl, hz⟩ := hv
  have res := F.binary_correct h ht hq z ((correct_compress ok z).mp hz)
  cases z with
  | infeasible => exact ⟨false, 0, rfl, by simp, fun _ ↦ res⟩
  | optimal y => exact ⟨true, y, rfl, fun _ ↦ res, by simp⟩
  | unbounded _ _ => exact False.elim res

theorem restoreAct {a : ℕ} {v : Ω → Value}
    (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (ht : ∀ i, IsTable (F i).B (R i)) (q : Act E (fun i ↦ (Q i).input))
    (hq : ∀ i, (Q i).Valid) (ok : ∀ i, Eligible Δ Δ a ((F i).binary (R i) (Q i)))
    (rv : Act E v) (hv : ∀ i, reply (some (compress ((F i).binary (R i) (Q i)))) (v i)) :
    Computes E fun i out ↦ ∃ z, out = Window.Query.vector z ∧ (Q i).Best z := by
  choose b y eq point empty using fun i ↦ splitAnswer (h i) (ht i) (hq i) (ok i) (hv i)
  have tagged := actCongr rv eq
  let C := fun i ↦ b i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr tagged.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · have data := actCongr (actOn tagged.snd C) fun i ↦ ite_eq_left i.2
    have x := pointAct (Q := fun i : {i // C i} ↦ Q i.val) (y := fun i ↦ y i.val)
      (actOn seed C) (actOn fp C) (fun i ↦ h i.val) (actOn q C) data.snd
    have tag := actCongr (actOn tagged.fst C) fun i ↦ congrArg Value.bit (show b i.1 = true from i.2)
    exact ⟨_, tag.pair x, fun i ↦ ⟨some _, rfl, point i.1 i.2⟩⟩
  refine ⟨_, actOn rv (fun i ↦ ¬ C i), fun i ↦ ⟨none, ?_, empty i.1 i.2⟩⟩
  have hb : b i.val = false := Bool.eq_false_iff.mpr i.2
  rw [eq, hb]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Pivot.Data

end

/-!
# Charged construction of the pivot and equations

Two greedy scans are sufficient. All matrix entries, including the
signed adjugate, remain numerical registers. The only inverse used
is the inverse of the certified full-rank square pivot.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pivot

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}

theorem basisCode (ha : SP E (fun i ↦ .mat (overQ (I i).A)))
    (h : ∀ i, (I i).Promised Δ) :
    SP E (fun i ↦ .mat (overQ (block (h i)))) ∧
    SP E (fun i ↦ .mat (overQ (selector (h i)))) := by
  have r := ha.greedyOrder ha.len.empty (fun i ↦ (h i).1)
  refine ⟨ha.pickRows r, (ha.len.identityMatrix.pickRows r).congr fun i ↦ ?_⟩
  apply congrArg Value.mat
  ext j k
  simp [selector, rows, overQ, Matrix.one_apply]

private theorem difference {n : Ω → ℕ} {X Y : ∀ i, Mat ℚ (n i) (n i)}
    (hx : SP E (fun i ↦ .mat (X i))) (hy : SP E (fun i ↦ .mat (Y i))) :
    SP E (fun i ↦ .mat (X i - Y i)) := by
  refine hx.len.vec fun _ l hi ↦ (hx.len.pull l).vector fun _ t hj ↦ ?_
  exact ((((hx.pull l).line hi).pull t).entry hj).subQ
    ((((hy.pull l).line hi).pull t).entry hj)

theorem residualCode (h : ∀ i, (I i).Promised Δ)
    (ha : SP E (fun i ↦ .mat (overQ (I i).A)))
    (hb : SP E (fun i ↦ .mat (overQ (block (h i)))))
    (hp : SP E (fun i ↦ .mat (overQ (selector (h i))))) :
    SP E (fun i ↦ .mat (overQ (K (h i)))) := by
  have inv := hb.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (nonsingular (h i)))
  have diag := ha.len.identityMatrix.matrixScale inv.fst
  have prod := (ha.matrixMul inv.snd hb.len).matrixMul hp ha.len
  exact (difference diag prod).congr fun i ↦ congrArg Value.mat (cast_K (h i)).symm

theorem dataCode (ha : SP E (fun i ↦ .integerMatrix (I i).A))
    (h : ∀ i, (I i).Promised Δ) :
    SP E (fun i ↦ (data (h i)).input) := by
  obtain ⟨b,p⟩ := basisCode (I := I) ha h
  have k := residualCode h ha b p
  have r := k.greedyOrder k.len.empty (fun i ↦ rank_K (h i))
  exact b.both (p.both (k.pickRows r))

/-- The supplied matrix is sufficient once the arithmetic unit is present. -/
theorem matrixAct (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (I i).A)) (h : ∀ i, (I i).Promised Δ) :
    Act E (fun i ↦ (data (h i)).input) :=
  mapAct u ha fun _ a ↦ dataCode (I := I) a h

end GroupOptimization.DeltaModularIP.Shared.Pivot

end
