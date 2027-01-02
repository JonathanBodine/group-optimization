import GroupOptimization.DeltaModularIP.Shared.PortChart.PortNormalize
import GroupOptimization.DeltaModularIP.Shared.PortSign.PortProgram

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart.ReadersProof

open Matrix IP GroupSFM GroupSFM.Machine Binary
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

variable {p n : ℕ}

private def selector (J : Fin p → Fin n) : Matrix (Fin n) (Fin p) ℤ :=
  (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id J

private theorem right {H : Matrix (Fin p) (Fin n) ℤ}
    (full : LinearIndependent ℚ (overQ H).row) (tu : H.IsTotallyUnimodular) :
    H * (selector (Normal.cols full) * IP.Lattice.numerator (Normal.block full)) = 1 := by
  have eq : H * selector (Normal.cols full) = Normal.block full := by
    ext i j
    simp [Normal.block,selector,Matrix.mul_apply,Matrix.one_apply]
  have unit : (Normal.block full).det.natAbs = 1 := by
    refine le_antisymm ?_ (Int.natAbs_pos.mpr (Normal.nonsingular full))
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin p) id (Normal.cols full)
    rw [Normal.block,← hs]
    cases s <;> decide
  rw [← Matrix.mul_assoc,eq,← mul_eq_one_comm,IP.Lattice.numerator_mul,unit]
  simp

private theorem transfer {r : ℕ} {H : Matrix (Fin r) (Fin n) ℤ}
    {x y : Fin n → ℤ} (eq : independent H *ᵥ x = independent H *ᵥ y) :
    H *ᵥ x = H *ᵥ y := by
  have ker {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : A *ᵥ (x-y) = 0 ↔
      (fun i ↦ ((x-y) i : ℚ)) ∈ dual (Cap.rowSpace A) := by
    rw [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply,funext_iff,funext_iff]
    exact forall_congr' fun i ↦ by
      rw [Pi.zero_apply,Pi.zero_apply,← Int.cast_eq_zero (α := ℚ)]
      exact iff_of_eq (congrArg (· = (0 : ℚ)) ((Int.castRingHom ℚ).map_mulVec A (x-y) i))
  rw [← sub_eq_zero,← mulVec_sub,ker H,← (sameRows H).2,← ker,mulVec_sub,eq,sub_self]

variable {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}

private theorem rightCode {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    (size : SP E (fun i ↦ .idx (N i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (tu : ∀ i, (H i).IsTotallyUnimodular) :
    ∃ X : ∀ i, Matrix (Fin (N i)) (Fin (r i)) ℤ,
      SP E (fun i ↦ .integerMatrix (X i)) ∧ ∀ i, H i * X i = 1 := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data
  have tr := mat.transposed size
  have ids := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have sel : SP E (fun i ↦ .mat (overQ (selector (Normal.cols (full i))))) := by
    refine (size.identityMatrix.pickColumns ids).congr fun i ↦ congrArg Value.mat ?_
    ext a b
    simp [selector,Normal.cols,overQ,Matrix.one_apply]
  have block : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := mat.pickColumns ids
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Normal.nonsingular (full i)))
  refine ⟨_,?_,fun i ↦ right (full i) (tu i)⟩
  exact (sel.matrixMul inv.snd block.len).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

theorem solve {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {b : ∀ i, Fin (r i) → ℤ}
    (size : SP E (fun i ↦ .idx (N i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (rhs : SP E (fun i ↦ .integerVector (b i)))
    (tu : ∀ i, (H i).IsTotallyUnimodular)
    (consistent : ∀ i, ∃ x, H i *ᵥ x = b i) :
    ∃ x : ∀ i, Fin (N i) → ℤ, SP E (fun i ↦ .integerVector (x i)) ∧
      ∀ i, H i *ᵥ x i = b i ∧ (b i = 0 → x i = 0) := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data
  let J i := Greedy.order (overQ (H i)) ∅ rfl
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  obtain ⟨X,Xcode,inv⟩ := rightCode (H := fun i ↦ independent (H i)) size (mat.pickRows ids)
    (fun i ↦ (sameRows _).1) (fun i ↦ (tu i).submatrix _ _)
  let u := fun i ↦ b i ∘ J i
  have ucode : SP E (fun i ↦ .integerVector (u i)) := by
    refine ids.len.vector fun F l j ↦ ?_
    exact (rhs.pull l).get (i := fun i ↦ J i.1 i.2) ((ids.pull l).get (i := fun i ↦ i.2) j)
  refine ⟨fun i ↦ X i *ᵥ u i, ?_, ?_⟩
  · have xm : SP E (fun i ↦ .mat (overQ (X i))) := Xcode
    refine size.vector fun F l j ↦ ?_
    exact (((xm.pull l).line j).dot (ucode.pull l)).congr fun i ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_mulVec (X i.1) (u i.1) i.2).symm
  intro i
  constructor
  · obtain ⟨y,hy⟩ := consistent i
    refine Eq.trans (transfer (H := H i) ?_) hy
    rw [mulVec_mulVec,inv,one_mulVec]
    change b i ∘ J i = _
    rw [← hy]
    rfl
  intro h
  simp [u,h]

end GroupOptimization.DeltaModularIP.Shared.PortChart.ReadersProof

end

/-! # Choosing a common signing for the private and extended row spaces -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix Binary PortSign Saturation

theorem reduce_mat {E : Type} {r : ℕ} (A : Table E r ℤ) :
    A.reduce.mat = A.mat.map (Int.castRingHom Bin) := by
  ext i j
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem signChoice :
    open Finset Module Function in
    open PortMinor PortMap in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ)),
      A.signed → cleanPair Q P → A.reduce.spans (modTwo Q) (modTwo P) →
      ∃ X, Matches X (Cap.rowSpace A.T) Q ∧ Matches X (Cap.rowSpace A.mat) P := by
  intro E _ r A Q P signed clean spans
  obtain ⟨sub,capQ,capP,link⟩ := clean
  obtain ⟨privateRows,allRows⟩ := spans
  rw [reduce_mat] at allRows
  have tu : (layout A.T A.a A.b).IsTotallyUnimodular := signed
  have base : A.T.IsTotallyUnimodular := tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl
  obtain ⟨bound,eq⟩ := tu_lift base
  have cap : Cap.rho (Cap.rowSpace A.T) = 1 :=
    le_antisymm (Cap.rho_le_iff.mpr bound) (Cap.rho_pos _)
  obtain ⟨_,matchQ⟩ := singleMatch _ Q cap capQ (eq.trans privateRows)
  have connected := (linkSigns (dualMatch matchQ)).mpr link
  exact layoutMatch A.T A.a A.b Q P tu connected capQ capP sub privateRows allRows

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Recovering a private block from binary and rational data -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

theorem realize :
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ)),
      A.signed → A.reduce.valid → cleanPair Q P → A.reduce.spans (modTwo Q) (modTwo P) →
      ∃ B : Board E r, B.Valid ∧ spanRows ℚ B.T = Q ∧ spanRows ℚ (twin B.T B.a B.b) = P := by
  intro E _ r A Q P tu valid clean spans
  obtain ⟨X,sub,total⟩ := signChoice A Q P tu clean spans
  obtain ⟨good,⟨q,p⟩,reduce⟩ := applySigns A Q P X tu sub total
  have exact : (A.alter X).proper :=
    full _ good (by rw [reduce]; exact valid) (by rw [q]; exact clean.2.2.2)
  obtain ⟨x,y,ok⟩ := reader exact.1 exact.2
  exact ⟨_,ok,q,p⟩

theorem obtainBoard :
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin) (Q P : Submodule ℚ (E → ℚ)),
      A.valid → supported A → cleanPair Q P → A.spans (modTwo Q) (modTwo P) →
      ∃ B : Board E r, B.Valid ∧ spanRows ℚ B.T = Q ∧ spanRows ℚ (twin B.T B.a B.b) = P := by
  intro E _ r A Q P valid reg clean spans
  obtain ⟨T,tu,eq⟩ := lift A valid reg
  obtain ⟨signed,red⟩ := normalize_ok A T tu eq
  exact realize _ _ _ signed (by rwa [red]) clean (by rwa [red])

theorem plug :
    ∀ {E : Type} [Fintype E] (W : Space (E ⊕ Fin 3)) (a b : Triple),
      Regular W → (∀ w ∈ W, even (w ∘ Sum.inr)) → even a → even b →
      ∃ Z : Space (E ⊕ Fin 3), Regular Z ∧ ∀ z,
        z ∈ Z ↔ even (z ∘ Sum.inr) ∧
          Sum.elim (z ∘ Sum.inl) (z (.inr 0) • a + z (.inr 1) • b) ∈ W := plugOf adapter

theorem supported_table :
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin) (U V : Space E),
      A.spans U V → tagged U V → supported A := supportedOf plug

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! # Turning a regular marked extension into the two integral readers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open BinaryCode Replication

theorem makeTable_ok :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), space A ≤ space B →
      finrank Bin (space B) ≤ finrank Bin (space A) + 2 →
      (makeTable A B).valid ∧ (makeTable A B).spans (space A) (space B) := makeTable_ok_of extra_ok

theorem canonical :
    ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), tagged (space A) (space B) →
      (makeTable A B).valid ∧ (makeTable A B).spans (space A) (space B) ∧
      supported (makeTable A B) := by
  intro q p n A B h
  obtain ⟨le,dim⟩ := taggedRank _ _ h
  obtain ⟨valid,spans⟩ := makeTable_ok A B le dim
  exact ⟨valid,spans,supported_table _ _ _ spans h⟩

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! Reading the two channel rows and applying a common column sign mask. -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem matCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
    (h : SP E (fun i ↦ integral (A i))) : SP E (fun i ↦ .integerMatrix (A i).mat) := by
  refine ((h.fst.prepend h.snd.snd).prepend h.snd.fst).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem alterRow {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {a : ∀ i, Fin (n i) → ℤ} {X : ∀ i, Set (Fin (n i))}
    (v : SP E (fun i ↦ .integerVector (a i))) (mask : SP E (fun i ↦ .mask (X i).toFinset)) :
    SP E (fun i ↦ .integerVector (fun j ↦ if j ∈ X i then -a i j else a i j)) := by
  refine mask.len.vector fun _ l j ↦ ?_
  have x := (v.pull l).entry j
  refine (((mask.pull l).mem j).ite x.negQ x).congr fun i ↦ ?_
  by_cases h : i.2 ∈ X i.1 <;> simp [h]

theorem alterCode :
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open BinaryCode in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
      {X : ∀ i, Set (Fin (n i))}, SP E (fun i ↦ integral (A i)) →
      SP E (fun i ↦ .mask (X i).toFinset) → SP E (fun i ↦ integral ((A i).alter (X i))) := by
  intro Ω E n r A X data mask
  have rows : SP E (fun i ↦ .integerMatrix ((A i).alter (X i)).T) := by
    refine data.fst.len.vec fun _ l j ↦ ?_
    exact alterRow (a := fun i : Steps r ↦ (A i.1).T i.2)
      ((data.fst.pull l).get (i := fun i ↦ i.2) j) (mask.pull l)
  exact rows.both ((alterRow (a := fun i ↦ (A i).a) data.snd.fst mask).both
    (alterRow (a := fun i ↦ (A i).b) data.snd.snd mask))

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Orient both rational spaces and solve for the readers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

theorem alignOf (get : (
    open BinaryCode in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) ℤ},
      SP E (fun i ↦ integral (A i)) → (∀ i, (A i).proper) →
      ∃ (x y : ∀ i, Fin (n i) → ℤ),
        SP E (fun i ↦ .integerVector (x i)) ∧ SP E (fun i ↦ .integerVector (y i)) ∧
        ∀ i, Board.Valid (⟨(A i).T,(A i).a,(A i).b,x i,y i⟩ : Board (Fin (n i)) (r i)))) :
    ∀ {Ω : Type} {E : Env Ω} {n r q p : Ω → ℕ}
      {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
      {U : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
      {V : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ integral (A i)) →
      SP E (fun i ↦ .integerMatrix (U i)) → SP E (fun i ↦ .integerMatrix (V i)) →
      (∀ i, (A i).signed ∧ (A i).reduce.valid ∧ cleanPair (Cap.rowSpace (U i)) (Cap.rowSpace (V i)) ∧
        (A i).reduce.spans (modTwo (Cap.rowSpace (U i))) (modTwo (Cap.rowSpace (V i)))) →
      ∃ B : ∀ i, Board (Fin (n i)) (r i), SP E (fun i ↦ boardData (B i)) ∧
        ∀ i, realizes (B i) (Cap.rowSpace (U i)) (Cap.rowSpace (V i)) := by
  intro Ω E n r q p A U V tab left right good
  have fullMat := matCode (A := A) tab
  obtain ⟨X,mask,agree⟩ := PortSign.locate (A := fun i ↦ (A i).T)
    (B := U) (C := fun i ↦ (A i).mat) (D := V) tab.snd.fst.len tab.fst left fullMat right
    (fun i ↦ signChoice _ _ _ (good i).1 (good i).2.2.1 (good i).2.2.2)
  let T := fun i ↦ (A i).alter (X i)
  have data := alterCode (A := A) tab mask
  have ok (i) := applySigns _ _ _ _ (good i).1 (agree i).1 (agree i).2
  have proper (i) : (T i).proper := by
    obtain ⟨tu,⟨sub,_⟩,red⟩ := ok i
    apply full _ tu
    · rw [red]
      exact (good i).2.1
    rw [sub]
    exact (good i).2.2.1.2.2.2
  obtain ⟨x,y,cx,cy,ok'⟩ := get (A := T) data proper
  exact ⟨fun i ↦ ⟨(T i).T,(T i).a,(T i).b,x i,y i⟩,data.both (cx.both cy),
    fun i ↦ ⟨ok' i,(ok i).2.1.1,(ok i).2.1.2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open GroupSFM GroupSFM.Machine PortMap ReadersProof
open scoped Classical

private theorem targetCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {a : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (r i + 2)}
    (v : SP E (fun i ↦ .integerVector (a i))) (rows : SP E (fun i ↦ .idx (r i + 2)))
    (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector (target (a i) (j i))) := by
  have zero : SP E (fun i ↦ .bit (decide (a i = 0))) := by
    refine (v.len.all (R := fun i p ↦ a i p = 0) ?_).iff (fun i ↦ funext_iff.symm)
    intro F l k
    exact (((v.pull l).entry k).eqQ (Run.zeroQ F)).iff (fun i ↦ by simp)
  refine rows.vector fun F l k ↦ ?_
  have one := (k.eqFin (key.pull l)).ite (Run.oneQ F) (Run.zeroQ F)
  refine ((zero.pull l).ite (Run.zeroQ F) one).congr fun i ↦ ?_
  by_cases h : a i.1 = 0 <;> simp [target,h,Pi.single_apply,apply_ite Value.rat]

theorem readers :
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation in
    open GroupConstrainedIP BinaryCode in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) ℤ},
      SP E (fun i ↦ integral (A i)) → (∀ i, (A i).proper) →
      ∃ (x y : ∀ i, Fin (n i) → ℤ),
        SP E (fun i ↦ .integerVector (x i)) ∧ SP E (fun i ↦ .integerVector (y i)) ∧
        ∀ i, Board.Valid (⟨(A i).T,(A i).a,(A i).b,x i,y i⟩ : Board (Fin (n i)) (r i)) := by
  intro Ω E n r A data proper
  have mat := matCode (A := A) data
  have size := data.snd.fst.len
  have left := targetCode (r := r) (a := fun i ↦ (A i).a) (j := fun _ ↦ 0)
    data.snd.fst mat.len (Run.zero E)
  have right := targetCode (r := r) (a := fun i ↦ (A i).b) (j := fun _ ↦ Fin.succ 0)
    data.snd.snd mat.len (Run.one E)
  choose x y h using fun i ↦ reader (proper i).1 (proper i).2
  have witness (i) : good (A i) (x i) (y i) := h i
  have signed (i) := ReadersProof.tu (proper i)
  obtain ⟨u,codeU,hu⟩ := solve (H := fun i ↦ (A i).mat)
    (b := fun i ↦ target (A i).a 0) size mat left signed
    (fun i ↦ ⟨x i, (goals (witness i)).1⟩)
  obtain ⟨v,codeV,hv⟩ := solve (H := fun i ↦ (A i).mat)
    (b := fun i ↦ target (A i).b (Fin.succ 0)) size mat right signed
    (fun i ↦ ⟨y i, (goals (witness i)).2⟩)
  exact ⟨u,v,codeU,codeV,fun i ↦ ReadersProof.rebuild (witness i) (hu i) (hv i)⟩

end GroupOptimization.DeltaModularIP.Shared.PortChart

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

theorem signTableOK :
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open BinaryCode in
    ∀ {n r : ℕ} (A : Table (Fin n) r Bin), A.valid → supported A →
      (signTable A).signed ∧ (signTable A).reduce = A := by
  intro n r A valid supp
  obtain ⟨T, tu, red⟩ := lift A valid supp
  have signable : SignTable.Signable (orderCols A) := by
    refine ⟨T.submatrix id finSumFinEquiv.symm, tu.submatrix _ _, ?_⟩
    exact congrArg (fun M ↦ M.submatrix id finSumFinEquiv.symm) red
  obtain ⟨modTwo, _, test⟩ := SignTable.signing (orderCols A)
  refine normalize_ok A ((SignTable.signed (orderCols A)).submatrix id finSumFinEquiv)
    ((test.mp signable).submatrix _ _) ?_
  have h := congrArg (fun M ↦ M.submatrix id finSumFinEquiv) modTwo
  refine h.trans ?_
  ext i j
  simp [orderCols]

theorem signCode :
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open BinaryCode in
    ∀ {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) Bin},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ .idx (n i)) → BitData src (fun i ↦ encoded (A i)) →
      BitData src (fun i ↦ integral (signTable (A i))) := by
  intro Ω src n r A unit size arg
  have seed := bitData_iff.mp unit
  have width := bitData_iff.mp size
  have data := bitData_iff.mp arg
  have ordered := Binary.map seed (width.pair data) fun _ h ↦ orderCode (A := A) h.fst h.snd
  have cols := Binary.map seed width fun E h ↦ h.add (Run.const E 3)
  have result := SignTable.signedCode (A := fun i ↦ orderCols (A i)) seed cols ordered
  exact bitData_iff.mpr (Binary.map seed (width.pair result) fun _ h ↦
    normalizeCode (T := fun i ↦ SignTable.signed (orderCols (A i))) h.fst h.snd)

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Recovering both sets of rows without supplied markers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program

private theorem reduceCode {Ω : Type} {src : Ω → Value} {n q : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (dim : Binary src (fun i ↦ .idx (n i)))
    (data : Binary src (fun i ↦ .integerMatrix (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) = 1) :
    ∃ A : ∀ i, Data (overQ (H i)).rank (n i),
      Binary src (fun i ↦ matrix (A i)) ∧ ∀ i, space (A i) = modTwo (Cap.rowSpace (H i)) := by
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ A : Data (overQ (H i)).rank (n i), y = matrix A ∧ space A = modTwo (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct seed (dim.pair data) fun _ input ↦ ?_
    obtain ⟨A,out,ok⟩ := RecoverRegular.saturatedCode 1 (H := H) input
      (fun i ↦ Cap.rho_le_iff.mp (cap i).le)
    exact ⟨_,out,fun i ↦ ⟨A i,rfl,ok i⟩⟩
  obtain ⟨_,out,ok⟩ := run
  choose A enc eq using ok
  exact ⟨A,actCongr out enc,eq⟩

theorem align :
    ∀ {Ω : Type} {E : Env Ω} {n r q p : Ω → ℕ}
      {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
      {U : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
      {V : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ integral (A i)) →
      SP E (fun i ↦ .integerMatrix (U i)) → SP E (fun i ↦ .integerMatrix (V i)) →
      (∀ i, (A i).signed ∧ (A i).reduce.valid ∧ cleanPair (Cap.rowSpace (U i)) (Cap.rowSpace (V i)) ∧
        (A i).reduce.spans (modTwo (Cap.rowSpace (U i))) (modTwo (Cap.rowSpace (V i)))) →
      ∃ B : ∀ i, Board (Fin (n i)) (r i), SP E (fun i ↦ boardData (B i)) ∧
        ∀ i, realizes (B i) (Cap.rowSpace (U i)) (Cap.rowSpace (V i)) := alignOf readers

theorem blockProgram :
    ∀ {Ω : Type} {src : Ω → Value} {n q p : Ω → ℕ}
      {U : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
      {V : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ .idx (n i)) →
      BitData src (fun i ↦ .integerMatrix (U i)) → BitData src (fun i ↦ .integerMatrix (V i)) →
      (∀ i, ready (Cap.rowSpace (U i)) (Cap.rowSpace (V i))) →
      ∃ (r : Ω → ℕ) (B : ∀ i, Board (Fin (n i)) (r i)),
        BitData src (fun i ↦ boardData (B i)) ∧
        ∀ i, r i ≤ n i ∧ realizes (B i) (Cap.rowSpace (U i)) (Cap.rowSpace (V i)) := by
  intro Ω src n q p U V unit size l r good
  have seed := bitData_iff.mp unit
  have dim := bitData_iff.mp size
  have left := bitData_iff.mp l
  have right := bitData_iff.mp r
  obtain ⟨A,s,sa⟩ := reduceCode (H := U) seed dim left (fun i ↦ (good i).1.2.1)
  obtain ⟨B,t,sb⟩ := reduceCode (H := V) seed dim right (fun i ↦ (good i).1.2.2.1)
  let T := fun i ↦ makeTable (A i) (B i)
  let J := fun i ↦ signTable (T i)
  have tab : Binary src (fun i ↦ encoded (T i)) :=
    Binary.map seed (dim.pair (s.pair t)) fun _ h ↦ tabulate (A := A) (B := B) h.fst h.snd.fst h.snd.snd
  have data := bitData_iff.mp (signCode (A := T) unit size (bitData_iff.mpr tab))
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ D : Board (Fin (n i)) (keys (A i)).card, y = boardData D ∧
        realizes D (Cap.rowSpace (U i)) (Cap.rowSpace (V i))) := by
    refine Gain.Reading.Core.chooseAct seed (data.pair (left.pair right)) fun _ h ↦ ?_
    obtain ⟨D,out,ok⟩ := align (A := J) (U := U) (V := V) h.fst h.snd.fst h.snd.snd (fun i ↦ by
      obtain ⟨val,spans,reg⟩ := canonical (A i) (B i)
        (by rw [sa,sb]; exact (good i).2)
      obtain ⟨tu,red⟩ := signTableOK (T i) val reg
      refine ⟨tu,?_,(good i).1,?_⟩
      · rw [show (J i).reduce = T i from red]; exact val
      rw [show (J i).reduce = T i from red,← sa,← sb]
      exact spans)
    exact ⟨_,out,fun i ↦ ⟨D i,rfl,ok i⟩⟩
  obtain ⟨_,out,spec⟩ := run
  choose D enc ok using spec
  refine ⟨_,D,bitData_iff.mpr (actCongr out enc),fun i ↦ ⟨?_,ok i⟩⟩
  simpa using card_le_univ (keys (A i))

end GroupOptimization.DeltaModularIP.Shared.PortChart

end
