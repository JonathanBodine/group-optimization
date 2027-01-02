import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayProduct
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin
import GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap

/-! # Binary presentations and invariants on enumerated shores -/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Binary Saturation Cap Replication
open GroupSFM GroupSFM.Machine BinaryCode
open scoped Classical

private theorem scoreCopies {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (L : Submodule ℚ (Y → ℚ)) (W : Submodule (ZMod 2) (Y → ZMod 2)) :
    score (copies L e) (copies W e) = score L W ∧
    (exactSide (copies L e) (copies W e) ↔ exactSide L W) := by
  unfold score exactSide
  rw [rho_copies e.surjective, modTwo_copies e.surjective, codimSum_equiv e]
  refine ⟨rfl,and_congr_right fun _ ↦ ⟨fun he ↦ ?_,fun he ↦ by rw [he]⟩⟩
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  rw [← copies_leftInverse (modTwo L) hr, he, copies_leftInverse W hr]

theorem segmentScore :
    open Finset Matrix Module Function in
    open GroupConstrainedIP Assembly Packing Stable in
    ∀ {n : ℕ} (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p : Bool),
      score (segment L X p) (segment W X p) = score (slice L (↑X) p) (slice W (↑X) p) ∧
      (exactSide (segment L X p) (segment W X p) ↔ exactSide (slice L (↑X) p) (slice W (↑X) p)) := by
  intro n L W X p
  exact scoreCopies (X.orderIsoOfFin rfl).toEquiv (slice L (↑X) p) (slice W (↑X) p)

theorem segmentCap {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (p : Bool) :
    rho (segment L X p) ≤ rho L := by
  rw [segment, rho_copies (X.orderIsoOfFin rfl).surjective]
  cases p
  · exact rho_project_le L (↑X)
  · exact rho_section_le L (↑X)

theorem segmentRegular {n : ℕ} {W : Space n} (X : Finset (Fin n)) (p : Bool)
    (reg : Regular W) : Regular (segment W X p) := by
  apply Replication.regular
  cases p
  · exact reg.project (↑X)
  · exact reg.sectionSpace (↑X)

private theorem readPad {n : ℕ} (S : Set (Fin n)) (Y : Submodule (ZMod 2) (S → ZMod 2)) :
    project (cutSum S Y ⊥) S = Y := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_cutSum.mp hy).1
  intro hx
  obtain ⟨z,off,eq⟩ := exists_zero_extension S x
  exact mem_project.mpr ⟨z,mem_cutSum.mpr ⟨eq.symm ▸ hx,by rw [Submodule.mem_bot]; exact off⟩,eq⟩

private theorem restrictSpace {n : ℕ} (C : RecoverRegular.Mat n) (X : Finset (Fin n)) :
    space (C.submatrix id (X.orderEmbOfFin rfl)) =
      copies (project (space C) (↑X)) (X.orderIsoOfFin rfl) := by
  rw [copies,project,← Submodule.map_comp,space,space,Submodule.map_span,← Set.range_comp]
  rfl

theorem binarySegment :
    open Finset Matrix Module Function in
    open GroupConstrainedIP Assembly Packing Stable in
    ∀ (p : Bool) {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (X i)) →
      ∃ B : ∀ i, RecoverRegular.Mat (X i).card,
        SP E (fun i ↦ SignTable.source (B i)) ∧
        ∀ i, BinaryCode.space (B i) = segment (BinaryCode.space (A i)) (X i) p := by
  intro p Ω E n r A X arg mask
  have square := tableCode arg.snd.fst arg.snd.snd
  obtain ⟨up,down⟩ := RecoverRegular.shoreCode square mask
  let C := fun i ↦ if p then RecoverRegular.down (table (A i)) (X i)
    else RecoverRegular.up (table (A i)) (X i)
  have cCode : SP E (fun i ↦ matrix (C i)) := by
    cases p
    · exact up
    · exact down
  have spec (i) : space (C i) =
      cutSum (↑(X i) : Set (Fin (n i))) (slice (space (A i)) (↑(X i)) p) ⊥ := by
    have pair := RecoverRegular.shoreMatrices (table (A i)) (X i)
    rw [(sweep _).2] at pair
    cases p
    · exact pair.1
    · exact pair.2
  let B := fun i ↦ (C i).submatrix id ((X i).orderEmbOfFin rfl)
  have sub : SP E (fun i ↦ matrix (B i)) := by
    have ids := mask.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
    refine cCode.len.vec fun _ l j ↦ ?_
    have row := (cCode.pull l).get (i := fun i ↦ i.2) j
    refine (mask.card.pull l).vec fun _ l' k ↦ ?_
    have idx := ((ids.pull l).pull l').get (i := fun i ↦ i.2) k
    exact (row.pull l').get (i := fun i ↦ (X i.1.1).orderEmbOfFin rfl i.2) idx
  refine ⟨fun i ↦ table (B i),arg.fst.both (mask.card.both (tableCode mask.card sub)),?_⟩
  intro i
  unfold B
  rw [(sweep _).2,restrictSpace,spec,readPad]
  rfl

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

/-! # A pivot chart test for cap one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open Cap OddPivot RecoverRegular
open scoped Classical

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

variable {r n : ℕ}

private def ternary (q : ℚ) : ℤ := if q = 1 then 1 else if q = -1 then -1 else 0

private theorem uniqueChart {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    (v : valid H I) {M : Matrix (Fin r) (Fin n) ℚ} (idM : M.submatrix id I = 1)
    (rows : ∀ i, M.row i ∈ Cap.rowSpace H) : M = chart H I := by
  simp only [Cap.rowSpace_eq_range,LinearMap.mem_range,mulVecLin_apply,
    mulVec_transpose] at rows
  choose c hc using rows
  let C := Matrix.of c
  have eq : C * overQ H = M := Matrix.ext fun i j ↦ congrFun (hc i) j
  have inv : C = ((overQ H).submatrix id I)⁻¹ := by
    have h : C * (overQ H).submatrix id I = 1 := by
      rw [← eq] at idM
      exact idM
    rw [← Matrix.one_mul ((overQ H).submatrix id I)⁻¹,← h,Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr v), Matrix.mul_one]
  exact eq.symm.trans (by rw [inv]; rfl)

private theorem criterion (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n)
    (v : valid H I) :
    rho (Cap.rowSpace H) = 1 ↔
    overQ ((chart H I).map ternary) = chart H I ∧
      ((chart H I).map ternary).IsTotallyUnimodular := by
  constructor
  · intro h
    have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v,rfl⟩
    have nz := (normalized_ne_zero_iff H I).mp ((valid_iff H I).mp v)
    obtain ⟨M,tu,idM,rows⟩ := Saturation.exists_rational_tu_chart pres (rho_le_iff.mp h.le) nz
    rw [← uniqueChart v idM rows]
    obtain ⟨B,ok,rfl⟩ := Saturation.integral_of_rational_tu tu
    have eq : (B.map (Int.castRingHom ℚ)).map ternary = B := by
      ext i j
      obtain ⟨s,hs⟩ := ok.apply i j
      rw [map_apply,map_apply,← hs]
      cases s <;> decide
    rw [eq]
    exact ⟨rfl,ok⟩
  · rintro ⟨exactQ,tu⟩
    have same : Cap.rowSpace ((chart H I).map ternary) = Cap.rowSpace H := by
      change Submodule.span ℚ (Set.range (overQ _).row) = _
      rw [exactQ]
      have span := Gain.chart_span (overQ H) ((overQ H).submatrix id I) v one_ne_zero
      rw [one_smul] at span
      exact span
    rw [← same]
    exact le_antisymm (rho_le_iff.mpr (Binary.tu_lift tu).1) (rho_pos _)

private def unitPivot (H : Matrix (Fin r) (Fin n) ℤ) :=
  chart (independent H) (Normal.cols (sameRows H).1)

private theorem pivot_iff (H : Matrix (Fin r) (Fin n) ℤ) :
    rho (Cap.rowSpace H) = 1 ↔
      overQ ((unitPivot H).map ternary) = unitPivot H ∧ ((unitPivot H).map ternary).IsTotallyUnimodular := by
  rw [← (sameRows H).2]
  exact criterion _ _ (Normal.unit (sameRows H).1).ne_zero

section

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {M N : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}

private theorem unitPivotCode (data : SP E (fun i ↦ input (H i))) :
    SP E (fun i ↦ .mat (unitPivot (H i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have selected : SP E (fun i ↦ .mat (overQ (independent (H i)))) := mat.pickRows ids
  have tr := selected.transposed data.fst
  have order : SP E (fun i ↦ indices (Normal.cols (sameRows (H i)).1)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (sameRows (H i)).1)
  exact chartCode (H := fun i ↦ independent (H i)) order data.fst selected
    (fun i ↦ (Normal.unit (sameRows (H i)).1).ne_zero)

private theorem ternaryCode (h : SP E (fun i ↦ .mat (M i))) :
    SP E (fun i ↦ .integerMatrix ((M i).map ternary)) := by
  refine h.len.vec fun _ l j ↦ ?_
  have row := (h.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vector fun F p k ↦ ?_
  have q := (row.pull p).entry k
  have u := Run.oneQ F
  refine ((q.eqQ u).ite u ((q.eqQ u.negQ).ite u.negQ (Run.zeroQ F))).congr fun i ↦ ?_
  simp [ternary,apply_ite Value.rat]

private theorem sameBit {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
    Value.bit (@decide p dp) = Value.bit (@decide q dq) := by
  cases propext h
  rw [Subsingleton.elim dp dq]

private theorem equalCode (m : SP E (fun i ↦ .mat (M i))) (n : SP E (fun i ↦ .mat (N i))) :
    SP E (fun i ↦ .bit (decide (M i = N i))) := by
  refine (m.len.all (R := fun i j ↦ M i j = N i j) ?_).iff fun i ↦
    ⟨fun e ↦ Matrix.ext fun j ↦ congrFun (e j),fun e ↦ by rw [e]; simp⟩
  intro _ l j
  have x := (m.pull l).get (i := fun i ↦ i.2) j
  have y := (n.pull l).get (i := fun i ↦ i.2) j
  have same := x.len.all (R := fun i k ↦ M i.1 i.2 k = N i.1 i.2 k)
    fun _ p k ↦ ((x.pull p).entry k).eqQ ((y.pull p).entry k)
  exact same.congr fun _ ↦ sameBit _ _ funext_iff.symm

end

open TrimodularIP.Margin

theorem unitCode :
    ∀ {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ .bit (decide (Cap.rho (Cap.rowSpace (H i)) = 1))) := by
  intro Ω src n r H h
  have arg := bitData_iff.mp h
  have p : Binary src (fun i ↦ .mat (unitPivot (H i))) :=
    Binary.map arg.fst arg.snd fun _ d ↦ unitPivotCode (H := H) d
  have t : Binary src (fun i ↦ .integerMatrix ((unitPivot (H i)).map ternary)) :=
    Binary.map arg.fst p fun _ d ↦ ternaryCode d
  have tu := SignTable.testTU arg.snd.fst t
  apply bitData_iff.mpr
  refine Binary.map arg.fst ((t.pair p).pair tu) fun _ d ↦ ?_
  exact ((equalCode (M := fun i ↦ overQ ((unitPivot (H i)).map ternary)) d.fst.fst
    d.fst.snd).conj d.snd).iff fun i ↦ (pivot_iff (H i)).symm

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Testing and tabulating exact sides of the display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Cap BinaryCode RecoverRegular
open scoped Classical

open private inclusionCode from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

theorem exactSideCode :
    open Finset Matrix Module Function in
    open Binary Saturation in
    open Assembly Packing Stable in
    ∀ (D : ℕ) {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {A : ∀ i, RecoverRegular.Mat (n i)},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ BinaryCode.matrix (A i)) →
      (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      BitData src (fun i ↦ .bit (decide (exactSide (Cap.rowSpace (H i)) (BinaryCode.space (A i))))) := by
  intro D Ω src n r H A h a cap
  have arg := bitData_iff.mp h
  have unit := bitData_iff.mp (unitCode (H := H) h)
  apply bitData_iff.mpr
  refine Binary.map arg.fst ((arg.snd.pair (bitData_iff.mp a)).pair unit) fun _ data ↦ ?_
  obtain ⟨B,code,span⟩ := saturatedCode D (H := H) data.fst.fst
    (fun i ↦ rho_le_iff.mp (cap i))
  have b := tableCode data.fst.fst.fst code
  have one := inclusionCode data.fst.snd b
  have two := inclusionCode b data.fst.snd
  refine (data.snd.conj (one.conj two)).iff fun i ↦ ?_
  rw [(sweep _).2,span,← le_antisymm_iff]
  rfl

private theorem flagCode (D : ℕ) (p : Bool) {Ω : Type} {src : Ω → Value}
    {n r a : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {X : ∀ i, Finset (Fin (n i))} {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (cap : ∀ i, rho (Cap.rowSpace (H i)) ≤ D) :
    Binary src (fun i ↦ .bit (decide (exactSide (slice (Cap.rowSpace (H i)) (↑(X i)) p)
      (slice (space (A i)) (↑(X i)) p)))) := by
  have both : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin (X i).card) ℤ) (B : Mat (X i).card),
        y = .pair (OddPivot.input M) (matrix B) ∧
        Cap.rowSpace M = segment (Cap.rowSpace (H i)) (X i) p ∧
        space B = segment (space (A i)) (X i) p) := by
    refine Gain.Reading.Core.chooseAct arg.fst ((arg.snd.pair bin).pair mask) fun _ data ↦ ?_
    obtain ⟨d,M,m,em⟩ := rationalSegment p (H := H) data.fst.fst data.snd
    obtain ⟨B,b,eb⟩ := binarySegment p (A := A) data.fst.snd data.snd
    exact ⟨_,m.both b.snd.snd,fun i ↦ ⟨_,M i,B i,rfl,em i,eb i⟩⟩
  obtain ⟨_,code,ok⟩ := both
  choose d M B eq em eb using ok
  have data : Binary src (fun i ↦ .pair (OddPivot.input (M i)) (matrix (B i))) :=
    actCongr code eq
  have limit (i) : rho (Cap.rowSpace (M i)) ≤ D := by
    rw [em]
    exact (segmentCap _ _ p).trans (cap i)
  have check := exactSideCode D (H := M) (A := B)
    (bitData_iff.mpr (arg.fst.pair data.fst)) (bitData_iff.mpr data.snd) limit
  refine (bitData_iff.mp check).congr fun i ↦ congrArg Value.bit
    (decide_eq_decide.mpr ?_)
  rw [em,eb]
  exact (segmentScore _ _ _ _).2

theorem flagsCode :
    open Finset Matrix Module Function in
    open Binary Saturation in
    open Assembly Packing Stable in
    ∀ (D : ℕ) {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {X : ∀ i, Finset (Fin (n i))}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      BitData src (fun i ↦ .mask (X i)) →
      (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      BitData src (fun i ↦ flags (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (X i)) := by
  intro D Ω src n r a H X A h b m cap
  have test := fun p ↦ flagCode D p (H := H) (A := A) (X := X)
    (bitData_iff.mp h) (bitData_iff.mp b) (bitData_iff.mp m) cap
  exact bitData_iff.mpr ((test false).pair (test true))

theorem reportCode :
    open Finset Matrix Module Function in
    open Binary Saturation in
    open Assembly Packing Stable in
    ∀ (D : ℕ) {Ω : Type} {src : Ω → Value} {n r a b k : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
      {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      BitData src (fun i ↦ (S i).encode) →
      (∀ i, Owns (S i) (home i)) → (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      BitData src (fun i ↦ report (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (S i) (home i)) := by
  intro D Ω src n r a b k H A S home h bdata tree own cap
  have arg := bitData_iff.mp h
  have enc := bitData_iff.mp tree
  have len : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst enc fun _ t ↦ t.fst.snd.len
  apply bitData_iff.mpr
  unfold report
  refine Binary.tab len ?_
  let d := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have rdata := d.fst.seq (arg.pull Sigma.fst)
  have adata := d.fst.seq ((bitData_iff.mp bdata).pull Sigma.fst)
  have sdata := d.fst.seq (enc.pull Sigma.fst)
  let X := fun i : Steps k ↦ branch (S i.1) (home i.1) i.2
  have mask : Binary _ (fun i ↦ .mask (X i)) :=
    Binary.map rdata.fst ((rdata.snd.fst.pair sdata).pair d.snd) fun _ v ↦
      branchCode (Ω := Steps k) (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2)
        (fun i ↦ own i.1) v.fst.fst v.fst.snd v.snd
  have other : Binary (fun i : Steps k ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .mask (X i)ᶜ) := by
    refine Binary.map rdata.fst mask fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  have check := fun (Y : ∀ i : Steps k, Finset (Fin (n i.1))) ↦ flagsCode D (Ω := Steps k)
    (H := fun i ↦ H i.1) (A := fun i ↦ A i.1) (X := Y)
    (bitData_iff.mpr rdata) (bitData_iff.mpr adata)
  exact (bitData_iff.mp (check X (bitData_iff.mpr mask) (fun i ↦ cap i.1))).pair
    (bitData_iff.mp (check (fun i ↦ (X i)ᶜ) (bitData_iff.mpr other) (fun i ↦ cap i.1)))

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Bounded recursion without a wing deletion loop -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem fixBit {Ω : Type} {src : Ω → Value} {P : Ω → Value → Prop} {b : Ω → Bool}
    (test : Binary src (fun i ↦ .bit (b i)))
    (f : ∀ (c : Bool) {Ξ : Type} (π : Ξ → Ω), (∀ i, b (π i) = c) →
      Procedure (fun i ↦ src (π i)) (fun i ↦ P (π i))) :
    Procedure src P := by
  refine Procedure.branch (C := fun i ↦ b i = true) (test.congr fun _ ↦ by simp) ?_ ?_
  · exact f true Subtype.val (fun i ↦ i.property)
  exact f false Subtype.val (fun i ↦ Bool.eq_false_iff.mpr i.property)

private theorem step (sing : (
    open Gain in
    ∀ (t : ℕ) {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, Regular (BinaryCode.space (A i))) →
      (∀ i, 0 < n i) →
      (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ t) →
      BitRun src (fun i ↦ one t (Cap.rowSpace (H i)) (BinaryCode.space (A i))))) (kids : (
    open Gain in
    ∀ (t h : ℕ), h+1 ≤ t → Plan t h → ∀ (p q : Bool)
      {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, Regular (BinaryCode.space (A i))) →
      BitData src (fun i ↦ .mask (X i)) →
      (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ h+1) →
      (∀ i, split (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (X i) p q) →
      BitRun src (fun i ↦ prepared t (h+1) _ (Cap.rowSpace (H i))))) (t h : ℕ)
    (ht : h+1 ≤ t) (ih : Plan t h) : Plan t (h+1) := by
  intro Ω src n r a H A data cmp reg low
  have arg := bitData_iff.mp data
  have other := bitData_iff.mp cmp
  have test : Binary src (fun i ↦ .bit (decide (0 < n i))) :=
    Binary.map arg.fst arg.snd.fst fun E dim ↦ (Run.zero E).lt dim
  apply bitRun_iff.mpr
  refine Procedure.branch test ?_ ?_
  · let π := fun i : {i // 0 < n i} ↦ i.val
    have call := sing t (H := fun i ↦ H (π i)) (A := fun i ↦ A (π i))
      (bitData_iff.mpr (arg.pull π)) (bitData_iff.mpr (other.pull π))
      (fun i ↦ reg (π i)) (fun i ↦ i.property) (fun i ↦ (low (π i)).trans ht)
    obtain ⟨z,code,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp call)
    let L := fun i ↦ Cap.rowSpace (H (π i))
    let W := fun i ↦ BinaryCode.space (A (π i))
    let left := fun i ↦ {v : Value // nucleus t _ (L i) v}
    let right := fun i ↦ {w : Finset (Fin (n (π i))) × Bool × Bool //
      split (L i) (W i) w.1 w.2.1 w.2.2}
    refine Gain.tagged (A := left) (B := right) (fun _ v ↦ v.val)
      (fun _ w ↦ .pair (.mask w.val.1) (.pair (.bit w.val.2.1) (.bit w.val.2.2)))
      code ?_ ?_ ?_
    · intro i
      rcases ok i with ⟨v,hv,e⟩|⟨X,p,q,hx,e⟩
      · exact .inl ⟨⟨v,hv⟩,e⟩
      exact .inr ⟨⟨(X,p,q),hx⟩,e⟩
    · intro Ξ σ v raw
      have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
      exact ((no.pull (π ∘ σ)).pair raw).result fun i ↦
        ⟨L (σ i),.inl (.inr ⟨_,(v i).property,rfl⟩),by simp [L,π]⟩
    · intro Ξ σ w raw
      refine fixBit raw.snd.fst ?_
      intro p Φ τ hp
      refine fixBit (raw.snd.snd.pull τ) ?_
      intro q Ψ υ hq
      let e := π ∘ σ ∘ τ ∘ υ
      exact kids t h ht ih p q (H := fun i ↦ H (e i)) (A := fun i ↦ A (e i))
        (X := fun i ↦ (w (τ (υ i))).val.1)
        (bitData_iff.mpr (arg.pull e)) (bitData_iff.mpr (other.pull e))
        (fun i ↦ reg (e i)) (bitData_iff.mpr (raw.fst.pull (τ ∘ υ)))
        (fun i ↦ low (e i)) (fun i ↦ by rw [← hp (υ i),← hq i]; exact (w (τ (υ i))).property)
  have miss : Binary src (fun _ ↦ noResult) :=
    Binary.map arg.fst arg fun E _ ↦ (Run.no E).both (Run.no E)
  exact (miss.pull Subtype.val).result fun i ↦
    ⟨Cap.rowSpace (H i.val),.inl (.inl ⟨Nat.eq_zero_of_not_pos i.property,rfl⟩),by simp⟩

theorem planOfSteps (sing : (
    open Gain in
    ∀ (t : ℕ) {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, Regular (BinaryCode.space (A i))) →
      (∀ i, 0 < n i) →
      (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ t) →
      BitRun src (fun i ↦ one t (Cap.rowSpace (H i)) (BinaryCode.space (A i))))) (kids : (
    open Gain in
    ∀ (t h : ℕ), h+1 ≤ t → Plan t h → ∀ (p q : Bool)
      {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, Regular (BinaryCode.space (A i))) →
      BitData src (fun i ↦ .mask (X i)) →
      (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ h+1) →
      (∀ i, split (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (X i) p q) →
      BitRun src (fun i ↦ prepared t (h+1) _ (Cap.rowSpace (H i))))) :
    open Gain in
    ∀ t h, h ≤ t → Plan t h := by
  intro t h ht
  induction h with
  | zero =>
    intro Ω src n r a H A data _ _ low
    apply bitRun_iff.mpr
    exact (bitData_iff.mp data).result fun i ↦ by
      have h := low i
      have pos := rho_pos (Cap.rowSpace (H i))
      unfold score at h
      omega
  | succ h ih => exact step sing kids t h ht (ih (by omega))

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Finding a clean center or a strictly decreasing split -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open RecoverRegular BinaryCode
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n r m b k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem buildCode (data : Binary src (fun i ↦ capSource (M i)))
    (pos : ∀ i, 0 < n i) (tu : ∀ i, (M i).IsTotallyUnimodular) :
    ∃ (b k : Ω → ℕ) (S : ∀ i, SignedTree (n i) (b i) (k i)),
      Binary src (fun i ↦ (S i).encode) ∧ ∀ i, Model (M i) (S i) := by
  obtain ⟨q,d,e,C,run⟩ := build
  have dim := (indexBound (Act.len data.snd.snd)).add (indexBound data.snd.fst)
  obtain ⟨_,code,ok⟩ := subroutine data dim fun i ↦ run _ _ (M i) (pos i) (tu i)
  choose b k S _ _ model eq using ok
  exact ⟨b,k,S,actCongr code eq,model⟩

/-- A split is already in the required format. A center needs the two
presentations and the signed tree attached to its index. -/
private theorem packPivot {t : ℕ} {W : ∀ i, Space (n i)} {y : Ω → Value}
    (arg : Binary src (fun i ↦ capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (M i)))
    (tree : Binary src (fun i ↦ (S i).encode))
    (pos : ∀ i, 0 < n i) (tu : ∀ i, (M i).IsTotallyUnimodular)
    (model : ∀ i, Model (M i) (S i)) (own : ∀ i, Packing.Owns (S i) (home i))
    (span : ∀ i, Binary.rowSpace (M i) = W i)
    (bound : ∀ i, score (Cap.rowSpace (H i)) (W i) ≤ t)
    (out : Binary src y)
    (ok : ∀ i, pivot (Cap.rowSpace (H i)) (W i) (S i) (home i) (y i)) :
    Procedure src (fun i ↦ one t (Cap.rowSpace (H i)) (W i)) := by
  let accept := fun i ↦ one t (Cap.rowSpace (H i)) (W i)
  have shape (i) : ∃ flag z, y i = .pair (.bit flag) z ∧
      (flag = true → accept i (y i)) ∧
      (flag = false → accept i (.pair (.bit flag) (.pair (capSource (H i))
        (.pair (.integerMatrix (M i)) (.pair (S i).encode z))))) := by
    rcases ok i with ⟨u,ready,eq⟩ | split
    · refine ⟨false,_,eq,by simp,fun _ ↦ .inl ⟨record (H i) (M i) (S i) u,?_,rfl⟩⟩
      exact ⟨_,_,_,_,H i,M i,S i,home i,u,pos i,rfl,tu i,model i,own i,
        by rw [span]; exact bound i,by rw [span]; exact ready,rfl⟩
    obtain ⟨X,p,q,h,eq⟩ := split
    exact ⟨true,_,eq,fun _ ↦ .inr ⟨X,p,q,h,eq⟩,by simp⟩
  choose flag z eq yes no using shape
  have data := out.congr eq
  refine Procedure.branch (C := fun i ↦ flag i = true) (data.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (out.pull Subtype.val).result fun i ↦ yes i.val i.property
  have center := data.fst.pair (arg.pair (mat.pair (tree.pair data.snd)))
  exact (center.pull Subtype.val).result fun i ↦ no i.val (Bool.eq_false_iff.mpr i.property)

theorem single :
    open Finset Matrix Module Function in
    open Binary Saturation Cap in
    open Assembly Packing Stable in
    open Gain in
    ∀ (t : ℕ) {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, Regular (BinaryCode.space (A i))) →
      (∀ i, 0 < n i) →
      (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ t) →
      BitRun src (fun i ↦ one t (Cap.rowSpace (H i)) (BinaryCode.space (A i))) := by
  intro t Ω src n r a H A h bin reg pos bound
  have arg := bitData_iff.mp h
  let M := fun i ↦ SignTable.witness (A i)
  have mat : Binary src (fun i ↦ .integerMatrix (M i)) :=
    (SignTable.answerCode (A := A) (bitData_iff.mp bin)).snd
  have valid := fun i ↦ (SignTable.witness_ok (A i)).mp (reg i)
  have tu := fun i ↦ (valid i).1
  have span := fun i ↦ (valid i).2.2
  obtain ⟨b,k,S,tree,model⟩ := buildCode (M := M)
    (arg.fst.pair (arg.snd.fst.pair mat)) pos tu
  choose home own using fun i ↦ Packing.exists_home (model i).1
  have cap (i) : Cap.rho (Cap.rowSpace (H i)) ≤ t := by
    have hi := bound i
    unfold score at hi
    omega
  have flags := reportCode t (H := H) (A := A) (S := S) (home := home)
    h bin (bitData_iff.mpr tree) own cap
  have run : Computes (binaryEnv src) (fun i ↦
      pivot (Cap.rowSpace (H i)) (space (A i)) (S i) (home i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst
      ((arg.snd.fst.pair tree).pair (bitData_iff.mp flags)) fun _ data ↦ ?_
    refine pivotCode (L := fun i ↦ Cap.rowSpace (H i)) (W := fun i ↦ space (A i))
      (S := S) (home := home) data.fst.fst data.fst.snd data.snd own fun i j ↦ ?_
    rw [← span]
    exact width (model i) (own i) j
  obtain ⟨y,out,ok⟩ := run
  exact bitRun_iff.mpr (packPivot (H := H) (M := M) (S := S) (home := home)
    (W := fun i ↦ space (A i)) arg mat tree pos tu model own span bound out ok)

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Cost and cap of reassembled shores -/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Binary Saturation Cap Replication
open scoped Classical

private theorem compareCopies {X Y : Type} (e : X ≃ Y)
    (U : Submodule ℚ (Y → ℚ)) (V : Submodule ℚ (X → ℚ)) :
    codimSum U (copies V e.symm) = codimSum (copies U e) V := by
  have h : Function.RightInverse e e.symm := e.symm_apply_apply
  rw [← codimSum_equiv e U (copies V e.symm), copies_leftInverse V h]

private theorem outsideSegment {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (q : Bool) :
    copies (slice L (↑X : Set (Fin n))ᶜ q) (outside X) = segment L Xᶜ q := by
  cases q <;> simp only [segment,slice,Bool.false_eq_true,ite_true,ite_false,
    sectionSpace,project,copies,← Submodule.map_comp]
  · rfl
  exact congrArg (Submodule.map _) (show
    L ⊓ (restrictCoords ℚ (↑X : Set (Fin n))ᶜᶜ).ker =
      L ⊓ (restrictCoords ℚ (↑Xᶜ : Set (Fin n))ᶜ).ker by rw [Finset.coe_compl])

theorem joinCost :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    ∀ {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (p q : Bool)
      (V : Rational X.card) (Y : Rational Xᶜ.card),
      codimSum L (assemble X V Y) ≤ 2 * cutOrder L (↑X) +
        codimSum (segment L X p) V + codimSum (segment L Xᶜ q) Y := by
  intro n L X p q V Y
  refine (codimSum_triangle _ (cutSum (↑X) (slice L (↑X) p)
    (slice L (↑X : Set (Fin n))ᶜ q)) _).trans ?_
  rw [assemble,codimSum_cutSum,compareCopies (outside X),outsideSegment,add_assoc (2 * _)]
  exact Nat.add_le_add (forkCost L (↑X) p q)
    (Nat.add_le_add_right (compareCopies (X.orderIsoOfFin rfl).toEquiv (slice L (↑X) p) V).le _)

theorem joinCap :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    ∀ {n : ℕ} (X : Finset (Fin n)) (V : Rational X.card) (Y : Rational Xᶜ.card),
      rho (assemble X V Y) = rho V * rho Y := by
  intro n X V Y
  rw [assemble,disjointCap,rho_copies (X.orderIsoOfFin rfl).symm.surjective,
    rho_copies (outside X).symm.surjective]

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

/-! # Recursing on a pair of shores and combining the returned products -/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open BinaryCode
open scoped Classical

private theorem child {t h : ℕ} (plan : Plan t h) (p : Bool)
    {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (A i)))
    (reg : ∀ i, Binary.Regular (space (A i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (budget : ∀ i, score (Cap.rowSpace (H i)) (space (A i)) ≤ h+1)
    (drop : ∀ i, smaller (Cap.rowSpace (H i)) (space (A i)) (↑(X i)) p) :
    Procedure src (fun i ↦ prepared t h _ (segment (Cap.rowSpace (H i)) (X i) p)) := by
  have both : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin (X i).card) ℤ) (B : RecoverRegular.Mat (X i).card),
        y = .pair (OddPivot.input M) (SignTable.source B) ∧
        Cap.rowSpace M = segment (Cap.rowSpace (H i)) (X i) p ∧
        space B = segment (space (A i)) (X i) p) := by
    refine Gain.Reading.Core.chooseAct arg.fst ((arg.snd.pair bin).pair mask) fun _ data ↦ ?_
    obtain ⟨d,M,m,em⟩ := rationalSegment p (H := H) data.fst.fst data.snd
    obtain ⟨B,b,eb⟩ := binarySegment p (A := A) data.fst.snd data.snd
    exact ⟨_,m.both b,fun i ↦ ⟨_,M i,B i,rfl,em i,eb i⟩⟩
  obtain ⟨_,code,ok⟩ := both
  choose d M B eq em eb using ok
  have data : Binary src (fun i ↦ .pair (OddPivot.input (M i)) (SignTable.source (B i))) :=
    actCongr code eq
  have valid (i) : Binary.Regular (space (B i)) := by
    rw [eb]
    exact segmentRegular _ _ (reg i)
  have low (i) : score (Cap.rowSpace (M i)) (space (B i)) ≤ h := by
    rw [em,eb,(segmentScore _ _ _ _).1]
    have dec := drop i
    unfold smaller at dec
    convert Nat.lt_succ_iff.mp (lt_of_lt_of_le dec (budget i)) using 2
  have run := bitRun_iff.mp (plan (H := M) (A := B)
    (bitData_iff.mpr (arg.fst.pair data.fst)) (bitData_iff.mpr data.snd) valid low)
  exact run.mono fun i _ hi ↦ by rw [← em]; exact hi

theorem children :
    open Finset Matrix Module Function in
    open Binary Saturation Cap in
    open Assembly Packing Stable in
    open Gain in
    ∀ (t h : ℕ), h+1 ≤ t → Plan t h → ∀ (p q : Bool)
      {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)} {X : ∀ i, Finset (Fin (n i))},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, Regular (BinaryCode.space (A i))) →
      BitData src (fun i ↦ .mask (X i)) →
      (∀ i, score (Cap.rowSpace (H i)) (BinaryCode.space (A i)) ≤ h+1) →
      (∀ i, split (Cap.rowSpace (H i)) (BinaryCode.space (A i)) (X i) p q) →
      BitRun src (fun i ↦ prepared t (h+1) _ (Cap.rowSpace (H i))) := by
  intro t h ht plan p q Ω src n r a H A X data cmp reg sel budget parts
  have arg := bitData_iff.mp data
  have bin := bitData_iff.mp cmp
  have mask := bitData_iff.mp sel
  have other : Binary src (fun i ↦ .mask (X i)ᶜ) := by
    refine Binary.map arg.fst mask fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  obtain ⟨l,left,hl⟩ := Procedure.iff_binary.mp (child plan p (H := H) (A := A)
    arg bin reg mask budget fun i ↦ (parts i).2.1)
  obtain ⟨r',right,hr⟩ := Procedure.iff_binary.mp (child plan q (H := H) (A := A)
    (X := fun i ↦ (X i)ᶜ) arg bin reg other budget fun i ↦ by
      rw [Finset.coe_compl]
      exact (parts i).2.2)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  apply bitRun_iff.mpr
  refine (yes.pair (mask.pair (left.pair right))).result fun i ↦ ?_
  obtain ⟨V,v,hv⟩ := hl i
  obtain ⟨Y,y,hy⟩ := hr i
  refine ⟨assemble (X i) V Y, .inr ⟨X i,V,Y,l i,r' i,rfl,v,y,rfl⟩,?_⟩
  apply (joinCost _ _ p q V Y).trans
  rw [loss]
  have cut := (parts i).1
  have bound := (budget i).trans ht
  omega

end GroupOptimization.DeltaModularIP.Shared.DisplayTree
