import GroupOptimization.DeltaModularIP.Shared.SignTable.SignRegular
import GroupOptimization.RAM.Simulation
import GroupOptimization.Statements.TreePaths
import GroupOptimization.TU.TreePathRecognition
import GroupOptimization.Tape.Input
import GroupOptimization.Tape.Machine
import GroupOptimization.Tape.Output

/-! # Binary path matrices and their realizations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def IsPath (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  ∃ (T : TreeEdges r) (P : ColumnPairs r n),
    T.Tree ∧ (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = A

def IsGraphic (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  ∃ (m : ℕ) (a z : Fin n → Fin m), U = tension (ZMod 2) a z

def points (a : Fin n → Fin m) := Value.vec n fun i ↦ .idx (a i).val

def encode (T : TreeEdges r) (P : ColumnPairs r n) :=
  Value.pair (.pair (points T.tail) (points T.head))
    (.pair (points P.tail) (points P.head))

def valid (A : Matrix (Fin r) (Fin n) (ZMod 2)) (z : Value) :=
  (¬ IsPath A ∧ z = noResult) ∨
    ∃ (T : TreeEdges r) (P : ColumnPairs r n), T.Tree ∧
      (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = A ∧ z = withResult (encode T P)

end GroupOptimization.DeltaModularIP.Shared.PathTest

end

/-! # Computing a graph on the original ground set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def graph (a z : Fin n → Fin m) := Value.pair (.idx m) (.pair (points a) (points z))

def graphicAnswer (A : Matrix (Fin r) (Fin n) (ZMod 2)) (y : Value) :=
  (¬ IsGraphic (BinaryCode.space A) ∧ y = noResult) ∨
    ∃ (a z : Fin n → Fin ((BinaryCode.keys A).card + 1)),
      BinaryCode.space A = tension (ZMod 2) a z ∧ y = withResult (graph a z)

end GroupOptimization.DeltaModularIP.Shared.PathTest

end

/-! # Transferring signed path recognition to the integer machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def word (xs : List Bool) := Value.vec xs.length fun i ↦ .bit (xs.get i)

def numbers (xs : List ℚ) := Value.vec xs.length fun i ↦ .rat (xs.get i).num

def witness (B : Matrix (Fin r) (Fin n) ℤ) (o : TreePaths.Output) :=
  (¬ TreePaths.Realizable B ∧ o.1.headD false = false) ∨
    ∃ (T : TreeEdges r) (P : ColumnPairs r n),
      T.Tree ∧ pathMatrix T P = B ∧ o = ([true],TreePaths.endpoints T P)

end GroupOptimization.DeltaModularIP.Shared.PathTest

end

/-! # Recovering the four endpoint arrays from tape numerators -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open GroupSFM GroupSFM.Machine TreePaths IntegerTape
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

private theorem split {x y : Ω → List ℚ}
    (left : SP E (fun i ↦ .idx (x i).length))
    (right : SP E (fun i ↦ .idx (y i).length))
    (all : SP E (fun i ↦ numbers (x i ++ y i))) :
    SP E (fun i ↦ numbers (x i)) ∧ SP E (fun i ↦ numbers (y i)) := by
  constructor
  · refine left.vec fun _ l j ↦ ?_
    let p (i : Steps fun i ↦ (x i).length) : Fin (x i.1 ++ y i.1).length :=
      ⟨i.2.val, by rw [List.length_append]; exact Nat.lt_add_right _ i.2.isLt⟩
    refine ((all.pull l).get (i := p) j).congr fun i ↦ ?_
    simp [p,List.getElem_append_left i.2.isLt]
  · refine right.vec fun _ l j ↦ ?_
    let p (i : Steps fun i ↦ (y i).length) : Fin (x i.1 ++ y i.1).length :=
      ⟨(x i.1).length + i.2.val, by rw [List.length_append]; exact Nat.add_lt_add_left i.2.isLt _⟩
    refine ((all.pull l).get (i := p) ((left.pull l).add j)).congr fun i ↦ ?_
    simp [p,List.getElem_append_right]

private theorem recover {a : ∀ i, Fin (n i) → Fin (m i)}
    (size : SP E (fun i ↦ .idx (m i))) (width : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ numbers (idArray (a i)))) :
    SP E (fun i ↦ points (a i)) := by
  refine width.vec fun _ l j ↦ ?_
  let p (i : Steps n) : Fin (idArray (a i.1)).length :=
    ⟨i.2.val, by simp [idArray]⟩
  have value : SP _ (fun i : Steps n ↦ Value.rat (a i.1 i.2).val) :=
    ((data.pull l).get (i := p) j).congr fun i ↦ by simp [p,idArray]
  have ex (i : Steps n) : ∃ k : Fin (m i.1), k = a i.1 i.2 := ⟨_,rfl⟩
  refine ((size.pull l).selectIndex (R := fun i k ↦ k = a i.1 i.2) ex ?_).congr fun i ↦ ?_
  · intro _ h k
    exact (k.castQ.eqQ (value.pull h)).iff fun _ ↦ by simp [Fin.ext_iff]
  · rw [pick_spec (ex i)]

theorem endpoints_ok :
    open Finset Matrix Module Function in
    open GroupConstrainedIP Polyhedra Subdivision in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {T : ∀ i, TreeEdges (r i)} {P : ∀ i, ColumnPairs (r i) (n i)},
      SP E (fun i ↦ .idx (r i)) → SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ numbers (TreePaths.endpoints (T i) (P i))) →
      SP E (fun i ↦ encode (T i) (P i)) := by
  intro Ω E r n T P rows cols all
  have m := rows.add (Run.const E 1)
  have last := split (x := fun i ↦ idArray (T i).tail ++ idArray (T i).head ++ idArray (P i).tail)
    (y := fun i ↦ idArray (P i).head) (by simpa [idArray] using rows.add (rows.add cols))
    (by simpa [idArray] using cols) all
  have mid := split (x := fun i ↦ idArray (T i).tail ++ idArray (T i).head)
    (y := fun i ↦ idArray (P i).tail) (by simpa [idArray] using rows.add rows)
    (by simpa [idArray] using cols) last.1
  have first := split (x := fun i ↦ idArray (T i).tail) (y := fun i ↦ idArray (T i).head)
    (by simpa [idArray] using rows) (by simpa [idArray] using rows) mid.1
  exact ((recover m rows first.1).both (recover m rows first.2)).both
    ((recover m cols mid.2).both (recover m cols last.2))

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Reading the public result of the signed path recognition machine -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Matrix GroupSFM GroupSFM.Machine TreePaths

private theorem phase_witness {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ}
    {support signs : IntegerTape.Program} {t u : IntegerTape.Trace}
    {mid : IntegerTape.Store} {out : TreePaths.Output}
    (phase : PhaseResult B support signs t u mid out) :
    witness B (publicResult out t u) := by
  by_cases reject : out = rejected
  · exact Or.inl ⟨phase.1 reject, by rw [publicResult, ite_eq_left reject]; rfl⟩
  rw [publicResult, ite_eq_right reject]
  obtain ⟨_, failure | success⟩ := phase.2
  · exact (reject failure.2.2.2.2).elim
  obtain ⟨T, P, _, _, _, _, _, _, _, ok | conflict⟩ := success
  · obtain ⟨x, y, _, tree, eq, result⟩ := ok
    exact Or.inr ⟨reorient T x, reorient P y, tree, eq, result⟩
  exact (reject conflict.2).elim

theorem machine :
    open Finset Module Function in
    open GroupConstrainedIP Polyhedra Subdivision in
    open scoped Classical in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (B i)) →
      (∀ i j k, Polyhedra.Ternary (B i j k)) →
      ∃ o : Ω → TreePaths.Output, SP E (fun i ↦ word (outputBits (o i))) ∧
        ∀ i, witness (B i) (o i) := by
  intro Ω E r n B cols data valid
  obtain ⟨_, _, _, tm, _, c, d, _, _, _, run⟩ := TreePaths.main
  have exists_out (i : Ω) : ∃ o, tm.returns (inputBits (B i)) (outputBits o)
      (c * (1 + r i + n i) ^ d) ∧ witness (B i) o := by
    obtain ⟨t, _, u, halt, _, _, _, phase, _, ret⟩ := (run _ _ (B i) (valid i)).2
    exact ⟨publicResult halt.result t u, ret, phase_witness phase⟩
  choose o returns correct using exists_out
  have src := Run.matrixWord cols data valid
  have clock := (Run.const E c).mul ((((Run.one E).add data.len).add cols).powIndex d)
  exact ⟨o, Run.bitMachineReturns tm src clock returns, correct⟩

end GroupOptimization.DeltaModularIP.Shared.PathTest

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths
open Turing.MultiTapeTM

theorem readOutput :
    open Finset Matrix Module Function in
    open Polyhedra Subdivision in
    open scoped Classical in
    ∀ {Ω : Type} {E : Env Ω} {o : Ω → TreePaths.Output},
      SP E (fun i ↦ word (outputBits (o i))) →
      SP E (fun i ↦ .bit ((o i).1.headD false)) ∧ SP E (fun i ↦ numbers (o i).2) := by
  intro Ω E o h
  change SP E (fun i ↦ Tape.bits (outputBits (o i))) at h
  constructor
  · refine ((h.bitFields.listHead (Run.fixedBits E [])).listHead (Run.no E)).congr fun i ↦ ?_
    simp only [outputBits, encPair_apply, Tape.fields_frame, encBits_apply, List.headD_cons]
  · refine h.outputIntegers.congr fun i ↦ ?_
    rw [Tape.integers_output, Value.list_map]
    rfl

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Binary row spaces of incidence and tree path matrices -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Matrix Polyhedra Subdivision
open scoped Classical

theorem incidence_tension {n m : ℕ} (G : Digraph m n) :
    Binary.rowSpace G.incidence = tension (ZMod 2) G.tail G.head := by
  have eval (x : Fin m → ZMod 2) :
      (∑ i, x i • (G.incidence.map (Int.castRingHom (ZMod 2))).row i) =
        diff (ZMod 2) G.tail G.head x := by
    funext j
    simp [Finset.sum_apply, Digraph.incidence, diff, mul_sub, Finset.sum_sub_distrib, mul_ite]
  ext y
  simp only [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun, eval,
    tension, LinearMap.mem_range]

theorem pathSpace :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths in
    ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
      Binary.rowSpace (pathMatrix T P) = tension (ZMod 2) P.tail P.head := by
  intro r n T P tree
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨fun v ↦ if T.joined {k | k ≠ i} (T.head i) v then 1 else 0,?_⟩
    funext j
    simp [diff,pathMatrix]
  rw [← incidence_tension P,
    ← incidence_mul_path (T := T) (G := P) ⟨tree.1,fun _ ↦ tree.2 _ _⟩]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change _ ∈ Binary.rowSpace (pathMatrix T P)
  rw [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j ↦ (T.incidence i j : ZMod 2),?_⟩
  funext j
  simp [Finset.sum_apply,Matrix.mul_apply]

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Combining components at a common ground vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def site (f : Fin r → Fin m) (v : Fin m) : Fin (r+1) :=
  if h : ∃ i, f i = v then (Classical.choose h).succ else 0

def identify (G : Digraph m n) (f : Fin r → Fin m) : Digraph (r+1) n :=
  ⟨site f ∘ G.tail,site f ∘ G.head⟩

end GroupOptimization.DeltaModularIP.Shared.PathTest

end

/-! # Identifying the unselected vertices at a common root -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Matrix Polyhedra
open scoped Classical

variable {r m n : ℕ}

theorem site_succ {f : Fin r → Fin m} (inj : Function.Injective f)
    (v : Fin m) (i : Fin r) : site f v = i.succ ↔ v = f i := by
  by_cases h : ∃ j, f j = v
  · simp only [site,dite_eq_left h,Fin.succ_inj]
    exact ⟨fun eq ↦ eq ▸ h.choose_spec.symm,fun eq ↦ inj (h.choose_spec.trans eq)⟩
  have ne : v ≠ f i := fun eq ↦ h ⟨i,eq.symm⟩
  simp [site,h,ne,Ne.symm (Fin.succ_ne_zero i)]

theorem identify_ok :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Subdivision in
    ∀ {m n r : ℕ} (G : Digraph m n) (f : Fin r → Fin m) (s : Fin r → Fin n),
      Injective f → ((G.incidence.map (Int.castRingHom (ZMod 2))).submatrix f s).det ≠ 0 →
      let P := identify G f
      (P.select s).Tree ∧ Binary.rowSpace P.incidence ≤ Binary.rowSpace G.incidence := by
  intro m n r G f s inj nz
  have minor : ((identify G f).select s).reducedIncidence 0 = G.incidence.submatrix f s := by
    ext i j
    simp [Digraph.reducedIncidence,Digraph.select,identify,Digraph.incidence,site_succ inj]
  constructor
  · apply (reduced_det_iff_tree _ 0).mp
    rw [minor]
    have cast : ((G.incidence.submatrix f s).det : ZMod 2) ≠ 0 := by
      rw [Int.cast_det]
      exact nz
    exact fun eq ↦ cast (by rw [eq,Int.cast_zero])
  rw [incidence_tension,incidence_tension]
  rintro _ ⟨u,rfl⟩
  exact ⟨u ∘ site f,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Selecting independent vertex rows at a prescribed column basis -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Matrix Module Function GroupConstrainedIP

theorem pickRows :
    open Finset in
    open GroupSFM GroupSFM.Machine TreePaths Polyhedra Subdivision in
    open scoped Classical in
    ∀ {m n r : ℕ} (G : Digraph m n) (s : Fin r → Fin n),
      Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ s) →
      ∃ f : Fin r → Fin m, Injective f ∧
        ((G.incidence.map (Int.castRingHom (ZMod 2))).submatrix f s).det ≠ 0 := by
  intro m n r G s bij
  let A := G.incidence.map (Int.castRingHom (ZMod 2))
  let B := A.submatrix id s
  let read : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun x ↦ x ∘ s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have span : Submodule.span (ZMod 2) (Set.range B.row) = ⊤ := by
    have eq : B.row = read ∘ A.row := rfl
    rw [eq, Set.range_comp, ← Submodule.map_span]
    apply top_unique
    intro y _
    obtain ⟨x, hx⟩ := bij.2 y
    exact ⟨x.val, x.property, hx⟩
  have independent : LinearIndependent (ZMod 2) B.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, span,
      finrank_top, finrank_pi]
  obtain ⟨f, nz⟩ := (MinorBounds.independent_iff_square B).mp independent
  refine ⟨f, ?_, nz⟩
  intro i j eq
  by_contra ne
  exact nz (det_zero_of_row_eq ne (by ext; simp [eq]))

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Realizing a graphic space at a given coordinate basis -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Matrix Polyhedra TreePaths

theorem pathBasis :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision in
    open scoped Classical in
    ∀ {m n r : ℕ} (G : Digraph m n) (s : Fin r → Fin n),
      Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ s) →
      ∃ P : ColumnPairs r n, (P.select s).Tree ∧
        (pathMatrix (P.select s) P).submatrix id s = 1 ∧
        Binary.rowSpace (pathMatrix (P.select s) P) = Binary.rowSpace G.incidence := by
  intro m n r G s bij
  obtain ⟨f, inj, nz⟩ := pickRows G s bij
  let P := identify G f
  obtain ⟨tree, sub⟩ := identify_ok G f s inj nz
  let M := pathMatrix (P.select s) P
  have unit : M.submatrix id s = 1 := by
    obtain ⟨det, _, eq, _⟩ := networkMatrices r n (P.select s) P 0 tree
    unfold M
    rw [eq, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    exact nonsing_inv_mul _ (Int.isUnit_iff_natAbs_eq.mpr det)
  refine ⟨P, tree, unit, ?_⟩
  have le : Binary.rowSpace M ≤ Binary.rowSpace G.incidence := by
    rw [show M = pathMatrix (P.select s) P from rfl, pathSpace _ _ tree, ← incidence_tension P]
    exact sub
  apply le_antisymm le
  intro y hy
  let z := (y ∘ s) ᵥ* (M.map (Int.castRingHom (ZMod 2)))
  have hz : z ∈ Binary.rowSpace M := (BinaryCode.mem_space_iff _ _).mpr ⟨y ∘ s, rfl⟩
  have same : z ∘ s = y ∘ s := by
    change (y ∘ s) ᵥ* ((M.submatrix id s).map (Int.castRingHom (ZMod 2))) = _
    rw [unit]
    simp
  have eq : (⟨z, le hz⟩ : Binary.rowSpace G.incidence) = ⟨y, hy⟩ := bij.1 same
  have zy : z = y := congrArg Subtype.val eq
  exact zy ▸ hz

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Graphicness in an arbitrary binary presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

open BinaryCode

theorem atBasis :
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      IsGraphic (BinaryCode.space A) ↔ IsPath (BinaryCode.basis A) := by
  intro r n A
  obtain ⟨span,pivot,_⟩ := basisResult A
  constructor
  · rintro ⟨m,a,z,eq⟩
    let G : Digraph m n := ⟨a,z⟩
    have rows : Binary.rowSpace G.incidence = space A :=
      (incidence_tension G).trans eq.symm
    have bij := SignTable.order_bijective A
    have read : Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ order A) := by
      rw [rows]
      exact bij
    obtain ⟨P,tree,eye,hspace⟩ := pathBasis G (order A) read
    refine ⟨_,P,tree,?_⟩
    let U := pathMatrix (P.select (order A)) P
    have rowU (i) : (U.map (Int.castRingHom (ZMod 2))).row i ∈ space A := by
      rw [← rows,← hspace]
      exact Submodule.subset_span ⟨i,rfl⟩
    have rowB (i) : (basis A).row i ∈ space A := by
      rw [← span]
      exact Submodule.subset_span ⟨i,rfl⟩
    have same (i) : (U.map (Int.castRingHom (ZMod 2))).row i = (basis A).row i := by
      refine congrArg Subtype.val (bij.1 (a₁ := ⟨_,rowU i⟩) (a₂ := ⟨_,rowB i⟩) ?_)
      funext j
      change ((U.submatrix id (order A) i j : ℤ) : ZMod 2) =
        (basis A).submatrix id (order A) i j
      rw [show U.submatrix id (order A) = 1 from eye,pivot]
      simp [Matrix.one_apply]
    exact Matrix.ext fun i j ↦ congrFun (same i) j
  rintro ⟨T,P,tree,eq⟩
  refine ⟨_,P.tail,P.head,?_⟩
  rw [← pathSpace T P tree,Binary.rowSpace,eq]
  exact span.symm

end GroupOptimization.DeltaModularIP.Shared.PathTest

end
