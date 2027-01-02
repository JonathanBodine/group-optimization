import GroupOptimization.DeltaModularIP.Shared.Gain.PairPricing
import Mathlib

/-! # Listing panel right sides

Dimension zero has one row, the empty tuple. Each further dimension
pairs the previous row index with one coordinate in the signed interval.
A finite branch on the input dimension selects among the programs up
to the fixed rank bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin

namespace Tuples

def values (m : ℕ) : (j : ℕ) → Fin ((m+m+1)^j) → Fin j → ℤ
  | 0, _ => Fin.elim0
  | j+1, a => Fin.cons ((Graphic.Grid.col a).val - (m : ℤ))
      (values m j (Graphic.Grid.row a))

theorem covers {m j : ℕ} (y : Fin j → ℤ) (hy : ∀ a, |y a| ≤ (m : ℤ)) :
    ∃ b, values m j b = y := by
  induction j with
  | zero => exact ⟨⟨0,by simp⟩,funext fun i ↦ Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih (fun i ↦ y i.succ) (fun i ↦ hy i.succ)
    have h := abs_le.mp (hy 0)
    let a : Fin (m+m+1) := ⟨(y 0 + m).toNat,by omega⟩
    refine ⟨Graphic.Grid.pack b a,?_⟩
    change Fin.cons ((Graphic.Grid.col (Graphic.Grid.pack b a)).val - (m : ℤ))
      (values m j (Graphic.Grid.row (Graphic.Grid.pack b a))) = y
    rw [Graphic.Grid.row_pack,Graphic.Grid.col_pack,hb]
    funext i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; dsimp only [a]; omega
    | succ i => rw [Fin.cons_succ]

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ}

theorem code (bound : SP E (fun i ↦ .idx (m i))) (j : ℕ) :
    SP E (fun i ↦ .integerMatrix (Matrix.of (values (m i) j))) := by
  induction j with
  | zero =>
    refine (Run.one E).vec fun D _ _ ↦ ?_
    exact (Run.zero D).vector fun F _ _ ↦ (Run.zeroQ F).congr fun i ↦ Fin.elim0 i.2
  | succ j ih =>
    have side := (bound.add bound).add (Run.one E)
    refine (ih.len.mul side).vec fun _ l a ↦ ?_
    have row := (ih.len.pull l).gridRow (side.pull l) a
    have col := (side.pull l).unpackVertex (ih.len.pull l) a
    have tail := (ih.pull l).get row
    have head := col.castQ.subQ (bound.pull l).castQ
    refine (head.consQ tail).congr fun i ↦ congrArg Value.rats ?_
    funext t
    induction t using Fin.cases with
    | zero =>
      change ((Graphic.Grid.col i.2).val : ℚ) - m i.1 =
        (((Graphic.Grid.col i.2).val - (m i.1 : ℤ) : ℤ) : ℚ)
      simp
    | succ t => rfl

end Tuples

theorem tuplesCode {Ω : Type} {src : Ω → Value} {j m : Ω → ℕ}
    (k : ℕ) (hj : ∀ i, j i ≤ k)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (dim : Binary src (fun i ↦ .idx (j i))) (bound : Binary src (fun i ↦ .idx (m i))) :
    ∃ (l : Ω → ℕ) (v : ∀ i, Fin (l i) → Fin (j i) → ℤ),
      Binary src (fun i ↦ .integerMatrix (Matrix.of (v i))) ∧
        ∀ i (y : Fin (j i) → ℤ), (∀ a, |y a| ≤ (m i : ℤ)) → ∃ b, v i b = y := by
  refine ⟨fun i ↦ (m i+m i+1)^(j i),fun i ↦ Tuples.values (m i) (j i),?_,
    fun _ ↦ Tuples.covers⟩
  refine Binary.map seed (dim.pair bound) fun D h ↦ ?_
  let key := fun i ↦ (⟨j i,Nat.lt_succ_of_le (hj i)⟩ : Fin (k+1))
  refine Run.finiteBranch (key := key)
    (body := fun a i ↦ .integerMatrix (Matrix.of (Tuples.values (m i) a.val)))
    (fun a ↦ ?_) (fun a ↦ Tuples.code h.snd a.val)
  exact (h.fst.eq (Run.const D a.val)).iff fun _ ↦
    ⟨fun e ↦ Fin.ext e,fun e ↦ congrArg Fin.val e⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

/-! # Uniform composition of the comparison branches -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

theorem Panel.solve {Ω : Type} {D : Ω → Panel} {k L M : ℕ} {P : Task → Prop}
    (solver : UniformExact P) (h : ∀ i, (D i).Valid k L)
    (hw : ∀ i a j, |(D i).J.W a j| ≤ (M : ℤ)) (cover : ∀ i, (D i).Covers P M)
    (I : ∀ i, Box (D i).J.n) (c : ∀ i, Fin (D i).J.n → ℤ) :
    Procedure (fun i ↦ (D i).input (I i) (c i)) (fun i ↦ (D i).optimal (I i) (c i)) := by
  let src := fun i ↦ (D i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  have bound : Binary src (fun i ↦ .idx ((D i).J.n * L)) :=
    Binary.map seed arg.fst.snd.snd fun E a ↦ a.len.mul (Run.const E L)
  obtain ⟨l,v,list,covers⟩ := Panel.tuplesCode k (fun i ↦ (h i).few) seed
    (Act.len arg.snd.snd.snd) bound
  have a := Binary.arg (fun i : Steps l ↦ src i.1) (fun i ↦ .idx i.2.val)
  have val : Binary (fun i : Steps l ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .integerVector (v i.1 i.2)) :=
    Binary.map (a.fst.seq (seed.pull Sigma.fst)) ((a.fst.seq (list.pull Sigma.fst)).pair a.snd)
      fun _ g ↦ g.fst.get (i := fun i ↦ i.2) g.snd
  have run := Panel.offerCode (D := fun i : Steps l ↦ D i.1) (I := fun i ↦ I i.1)
    (c := fun i ↦ c i.1) (v := fun i ↦ v i.1 i.2) solver (fun i ↦ h i.1)
    (fun i ↦ hw i.1) (fun i ↦ cover i.1) a.fst val
  obtain ⟨ys,items,hy⟩ := Procedure.tab
    (p := fun i j ↦ (D i).Offer (I i) (c i) (v i j)) (Act.len list) run
  have best := Panel.bestCode (c := c) (v := ys) seed arg.fst.snd.snd items
    fun i j ↦ (hy i j).candidate
  exact best.mono fun i _ hb ↦ Panel.combine (h i) (covers i) (hy i) hb

theorem panelTransfer :
    ∀ (P : Task → Prop) (k L M : ℕ), UniformExact P →
      PanelPricing fun D ↦ D.Valid k L ∧ (∀ a i, |D.J.W a i| ≤ (M : ℤ)) ∧ D.Covers P M := by
  intro P k L M solver
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ D : Panel, (D.Valid k L ∧
      (∀ i j, |D.J.W i j| ≤ (M : ℤ)) ∧ D.Covers P M) ∧
      ∃ (I : Box D.J.n) (c : Fin D.J.n → ℤ),
      ¬ Runs a.1 a.2.1 a.2.2 (cost (D.input I c)) (D.input I c) (D.optimal I c) := by
    by_contra h
    exact bad ⟨a.1,a.2.1,a.2.2,fun D hd I c ↦ not_not.mp fun hf ↦ h ⟨D,hd,I,c,hf⟩⟩
  choose D h I c hn using failure
  obtain ⟨q,d,e,run⟩ := Panel.solve (D := D) solver (fun i ↦ (h i).1)
    (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2) I c
  exact hn (q,d,e) (run (q,d,e))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Completing a nonsingular submatrix on an arbitrary subset of rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.RestrictionMinor

open Matrix GroupConstrainedIP.MinorBounds

variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] {N d : ℕ}

theorem extend (A : Matrix I (Fin N) ℤ) (h : MaxMinors A d)
    (e : J ⊕ R ≃ I) (K : J → Fin N)
    (hk : (A.submatrix (e ∘ Sum.inl) K).det ≠ 0) :
    ∃ L : R → Fin N, (A.submatrix e (Sum.elim K L)).det ≠ 0 := by
  let M := A.map (Int.castRingHom ℚ)
  have full : LinearIndependent ℚ M.row := by
    obtain ⟨U, hu⟩ := h.pivot
    apply (independent_iff_square Mᵀ).mpr
    refine ⟨U, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    change ((A.submatrix id U).map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hu
  let Z := M.submatrix (e ∘ Sum.inl) id
  let X := M.submatrix (e ∘ Sum.inr) id
  have hz : (Z.submatrix id K).det ≠ 0 := by
    change ((A.submatrix (e ∘ Sum.inl) K).map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hk
  have eq : fromRows Z X = M.submatrix e id := by
    ext (i | i) j <;> rfl
  have hi : LinearIndependent ℚ (fromRows Z X).row := by
    rw [eq]
    exact full.comp e e.injective
  obtain ⟨L, hl⟩ := Intersection.extend_pivot Z X K hz hi
  rw [eq] at hl
  change ((A.submatrix e (Sum.elim K L)).map fun x ↦ (x : ℚ)).det ≠ 0 at hl
  rw [← Int.cast_det] at hl
  exact ⟨L, by exact_mod_cast hl⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.RestrictionMinor

/-! # Bounding a minor when all other rows are integral combinations

On the selected columns the full row set factors through the retained
rows. Extend these columns to a full pivot and factor out the retained
minor, padding it by the identity on the new columns.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {N d : ℕ}

private theorem factor_dvd {R : Type} [Fintype R] [DecidableEq R]
    (P : Matrix (J ⊕ R) J ℤ) (B : Matrix J J ℤ) (C : Matrix (J ⊕ R) R ℤ) :
    B.det ∣ (fromCols (P * B) C).det := by
  have eq : fromCols (P * B) C =
      fromCols P C * fromBlocks B 0 0 (1 : Matrix R R ℤ) := by
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [eq, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one]
  exact dvd_mul_left _ _

theorem restriction_minor (A : Matrix I (Fin N) ℤ) (h : MaxMinors A d)
    (f : J ↪ I) (K : J → Fin N) (P : Matrix I J ℤ)
    (eq : A.submatrix id K = P * A.submatrix f K) : (A.submatrix f K).det.natAbs ≤ d := by
  classical
  by_cases hk : (A.submatrix f K).det = 0
  · simp [hk]
  let R := {i : I // i ∉ Set.range f}
  let e : J ⊕ R ≃ I :=
    ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl R)).trans
      (Equiv.sumCompl (fun i ↦ i ∈ Set.range f))
  obtain ⟨L, hl⟩ := RestrictionMinor.extend A h e K hk
  have bound : (A.submatrix e (Sum.elim K L)).det.natAbs ≤ d := by
    have hb := h.bound (Sum.elim K L ∘ e.symm)
    rw [← det_submatrix_equiv_self e] at hb
    simpa only [submatrix_submatrix, Function.id_comp, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id] using hb
  have div : (A.submatrix f K).det ∣ (A.submatrix e (Sum.elim K L)).det := by
    have he : A.submatrix e (Sum.elim K L) =
        fromCols (P.submatrix e id * A.submatrix f K) (A.submatrix e L) := by
      ext i (j | j)
      · exact congrFun (congrFun eq (e i)) j
      · rfl
    rw [he]
    exact factor_dvd _ _ _
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) (Int.natAbs_dvd_natAbs.mpr div)).trans bound

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Preserving every gain row on a restriction of full gain rank

Reconstruct the original restricted stack by an integral block matrix
that fixes the gain rows. The restriction minor bound then applies to
the selected rows with the original determinant bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap

variable {N h r d t : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

private theorem bound_selected (s : BoundedStack T W d) (F : Finset (Fin N))
    (f : Fin t ↪ Fin h) (C : Matrix (Fin h) (Fin t) ℤ)
    (eq : restrictCols F T = C * (restrictCols F T).submatrix f id)
    (I : Fin t ⊕ Fin r → Fin F.card) :
    ((fromRows ((restrictCols F T).submatrix f id) (restrictCols F W)).submatrix id I).det.natAbs
      ≤ d := by
  let U := (restrictCols F T).submatrix f id
  let V := restrictCols F W
  let g := f.sumMap (Function.Embedding.refl (Fin r))
  let K := F.orderEmbOfFin rfl ∘ I
  let P : Matrix (Fin h ⊕ Fin r) (Fin t ⊕ Fin r) ℤ := fromBlocks C 0 0 1
  have mult : fromRows (restrictCols F T) V = P * fromRows U V := by
    unfold P
    rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul, zero_add,
      add_zero]
    exact congrArg (fun H ↦ fromRows H V) eq
  have orig : (fromRows T W).submatrix id K = (fromRows (restrictCols F T) V).submatrix id I := by
    ext (i | i) j <;> rfl
  have sel : (fromRows T W).submatrix g K = (fromRows U V).submatrix id I := by
    ext (i | i) j <;> rfl
  have fact : (fromRows T W).submatrix id K = P * (fromRows T W).submatrix g K := by
    rw [orig, mult, sel, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  have bound := restriction_minor (fromRows T W) ⟨s.pivot, s.bound⟩ g K P fact
  rw [sel] at bound
  exact bound

/-- Full gain rank on a restriction allows the original gains to be
retained. Only the dependent equation rows are removed. -/
theorem fullRestriction :
    open Finset in
    ∀ {N h r d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → ∀ F : Finset (Fin N), gainRank T W F = r →
      ∃ (t : ℕ) (U : Matrix (Fin t) (Fin F.card) ℤ),
        Cap.rowSpace U = Cap.rowSpace (restrictCols F T) ∧
        BoundedStack U (restrictCols F W) d := by
  intro N h r d T W s F rank
  obtain ⟨t, f, basis⟩ := exists_presentation_submatrix (restrictCols F T)
  let U := (restrictCols F T).submatrix f id
  have tu : U.IsTotallyUnimodular := (s.tu.submatrix id (F.orderEmbOfFin rfl)).submatrix f id
  obtain ⟨C, he⟩ := FullRestriction.integral_factor tu basis
  exact ⟨t, U, basis.2, tu, basis.1, FullRestriction.pivot (restrictCols F W) basis rank,
    bound_selected s F f C he⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Extending a row restriction to a full minor

On the transpose, the pivot extension in `restriction_minor` completes the
chosen rows to a nonsingular full minor. The integral factorization makes
the chosen determinant divide that full determinant.
-/


/-! # A signed pivot inherits the determinant bound of the whole input -/


/-! # The largest attainable number of nonempty kernel parts -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

/-- Each nonempty binary part contributes at least one to the total
coordinate sum. The ambient kernel may have any rank. -/
theorem Partition.count_le (hf : Partition T z f) : m ≤ (∑ j, z j).toNat := by
  have one (i : Fin m) : 1 ≤ ∑ j, f i j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hf.nonempty i)
    have he : f i j = 1 := (hf.binary i j).resolve_left hj
    rw [← he]
    exact single_le_sum (f := f i) (fun k _ ↦ by have := hf.binary i k; omega) (mem_univ j)
  have bound : (m : ℤ) ≤ ∑ j, z j := by
    calc
      _ ≤ ∑ i, ∑ j, f i j := by simpa using sum_le_sum (s := univ) (fun i _ ↦ one i)
      _ = ∑ j, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j, z j := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← hf.total, Finset.sum_apply]
  omega

theorem maximum_parts (hz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0) (hne : z ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f := by
  classical
  let P (m : ℕ) := ∃ f : Fin m → Fin N → ℤ, Partition T z f
  have bound {m : ℕ} (hp : P m) : m ≤ (∑ j, z j).toNat := by
    obtain ⟨_, hf⟩ := hp
    exact hf.count_le
  have start : P 1 := ⟨fun _ ↦ z, fun _ ↦ hz, fun _ ↦ ht, fun _ ↦ hne, by simp⟩
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (bound start) start
  refine ⟨_, f, hf, ?_⟩
  intro t g hg
  exact Nat.le_findGreatest hg.count_le (show P t from ⟨g, hg⟩)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Minimizing squared gains at the maximum number of parts

This is the choice of partition in the splitting argument.
The secondary objective is a nonnegative integer,
so its minimum exists without any bound on the gain coefficients.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem optimal_parts {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) (z : Fin N → ℤ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0) (hne : z ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f ∧
      ∀ g : Fin m → Fin N → ℤ, Partition T z g →
        ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i) := by
  obtain ⟨m, f, hf⟩ := maximum_parts hz ht hne
  let P (e : ℤ) := ∃ g : Fin m → Fin N → ℤ, Partition T z g ∧
    e = ∑ i, energy (readings W g i)
  have lower : ∀ e, P e → 0 ≤ e := by
    rintro _ ⟨g, _, rfl⟩
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨_, ⟨g, hg, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, lower⟩ ⟨_, f, hf.toPartition, rfl⟩
  exact ⟨m, g, ⟨hg, hf.maximal⟩, fun u hu ↦ hmin _ ⟨u, hu, rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Computing a bounded chart with a designated scalar pivot

A greedy column basis gives a square pivot. Multiply by its rational
inverse and the fixed factorial. The cap guarantees integrality of every
resulting register by the exact division identity in Normal.matrix_cast.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin
open GroupOptimization.DeltaModularIP.Shared.Normal (cols block)

private theorem chartCode_pivot {p n C : ℕ} {A : Matrix (Fin p) (Fin n) ℤ}
    (full : LinearIndependent ℚ (overQ A).row) (cap : Cap.AtMost (Cap.rowSpace A) C) :
    (Normal.matrix C full).submatrix id (cols full) =
      (C.factorial : ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) := by
  have he := congrArg (fun B ↦ B.submatrix id (cols full)) (Normal.matrix_cast full cap)
  change overQ ((Normal.matrix C full).submatrix id (cols full)) =
    (C.factorial : ℚ) • ((overQ (block full))⁻¹ * overQ (block full)) at he
  rw [nonsing_inv_mul _ (Normal.unit full)] at he
  ext i j
  apply Int.cast_injective (α := ℚ)
  change overQ ((Normal.matrix C full).submatrix id (cols full)) i j = _
  rw [he]
  simp [Matrix.one_apply]

/-- Compute a presentation with all entries bounded solely in terms of the
cap, retaining a full square block equal to the factorial times identity. -/
theorem chartCode {Ω : Type} {src : Ω → Value} {n p : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ} (C : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (dim : Binary src (fun i ↦ .idx (n i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (A i)).row)
    (cap : ∀ i, Cap.rho (Cap.rowSpace (A i)) ≤ C) :
    ∃ K : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ,
      Binary src (fun i ↦ .integerMatrix (K i)) ∧
      ∀ i, Cap.rowSpace (K i) = Cap.rowSpace (A i) ∧
        (∀ a j, |K i a j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
        ∃ I, (K i).submatrix id I =
          (C.factorial : ℤ) • (1 : Matrix (Fin (p i)) (Fin (p i)) ℤ) := by
  have bound := fun i ↦ Cap.rho_le_iff.mp (cap i)
  refine ⟨fun i ↦ Normal.matrix C (full i),?_,fun i ↦
    ⟨(Normal.presentation (full i) (bound i)).2,Normal.matrix_bound (full i) (bound i),
      cols (full i),chartCode_pivot (full i) (bound i)⟩⟩
  refine Binary.map seed (dim.pair mat) fun E g ↦ ?_
  have ha : SP E (fun i ↦ .mat (overQ (A i))) := g.snd
  have tr := ha.transposed g.fst
  have order := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have pivot : SP E (fun i ↦ .mat (overQ (block (full i)))) := ha.pickColumns order
  have inv := pivot.invertQ fun i ↦ (Normal.unit (full i)).ne_zero
  have scaled := (inv.matrixMul ha g.fst).matrixScale (Run.const E C.factorial).castQ
  exact scaled.congr fun i ↦ congrArg Value.mat (Normal.matrix_cast (full i) (bound i)).symm

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Computing both row complements and packing an internal panel -/


/-! # The supplied TU comparison, including the case of at most one gain -/


/-! # Packing and computing both charts with the supplied display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Comparison

open Finset Matrix Module Cap
open scoped Classical

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {z : Ω → Value} {src : Ω → Value} {F : Ω → Comparison}
    {I : ∀ i, Box (F i).n} {c : ∀ i, Fin (F i).n → ℤ}

theorem packDisplay {j r : Ω → ℕ} {P : ∀ i, Matrix (Fin (j i)) (Fin (F i).n) ℤ}
    {W : ∀ i, Matrix (Fin (r i)) (Fin (F i).n) ℤ}
    (arg : Binary src (fun i ↦ (F i).encoded (z i) (I i) (c i)))
    (branch : Binary src (fun i ↦ .integerMatrix (P i)))
    (gain : Binary src (fun i ↦ .integerMatrix (W i))) :
    Binary src (fun i ↦ ((F i).package (z i) (P i) (W i)).input (I i) (c i)) := by
  refine Binary.map arg.fst.fst ((arg.pair branch).pair gain) fun E data ↦ ?_
  have fixed := data.fst.fst.fst
  have eq := fixed.snd.fst
  have T := fixed.snd.snd.fst
  have rest := fixed.snd.snd.snd
  have tail := T.both ((zeroProgram T.len).both data.fst.fst.snd)
  have l := (Run.zero E).both (rest.fst.both tail)
  have head := fixed.fst.both ((data.snd.both (zeroProgram data.snd.len)).both l)
  exact (head.both rest.snd).both (eq.fst.both (eq.snd.both data.fst.snd))

theorem buildDisplay {E : Encoding} {D g k B : ℕ} (ok : Certified E D k B)
    (h : ∀ i, (F i).Close E D g k (z i))
    (arg : Binary src (fun i ↦ (F i).encoded (z i) (I i) (c i))) :
    ∃ (j r : Ω → ℕ) (P : ∀ i, Matrix (Fin (j i)) (Fin (F i).n) ℤ)
      (W : ∀ i, Matrix (Fin (r i)) (Fin (F i).n) ℤ),
      Binary src (fun i ↦ ((F i).package (z i) (P i) (W i)).input (I i) (c i)) ∧
      ∀ i, let Q := (F i).package (z i) (P i) (W i)
           Q.Valid k (maxEntry D) ∧ (∀ a x, |Q.J.W a x| ≤ (maxEntry (capJoint D k) : ℤ)) ∧
           Q.Covers (SplitData E D k (maxEntry (capJoint D k)) g B (capStack D k))
             (maxEntry (capJoint D k)) := by
  have seed := arg.fst.fst
  have H := arg.fst.snd.fst.fst
  have T := arg.fst.snd.snd.fst
  have dim := Act.len arg.fst.snd.snd.snd.snd.snd
  obtain ⟨U,uc,hU⟩ := chartCode D seed dim T (fun i ↦ (h i).basis) (fun i ↦ (h i).small)
  obtain ⟨j,P,pc,hp⟩ := complementCode seed H uc (fun i ↦ (h i).full)
  have joint (i) : rowSpace (stack (F i).H (P i)) = (F i).joint := by
    rw [(hp i).span,(hU i).1]
    rfl
  obtain ⟨K,kc,hK⟩ := chartCode (capJoint D k) seed dim
    (stackCode seed H pc) (fun i ↦ (hp i).full)
    (fun i ↦ by rw [joint]; exact (h i).capJoint_le)
  obtain ⟨r,W,wc,hw⟩ := complementCode seed T kc (fun i ↦ (h i).basis)
  refine ⟨j,r,P,W,packDisplay arg pc wc,fun i ↦ ?_⟩
  have hs := (hK i).1.trans (joint i)
  exact ⟨(h i).valid (hU i).1 (hU i).2.1 (hp i) hs (hw i),
    (h i).covered ok (P i) hs (hK i).2.1 (hK i).2.2 (hw i)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Comparison

end

/-! # Choosing an exchange with two nonzero resulting gains

A transfer fails only at the two vectors `v` and `-w`. The candidates
for consecutive denominators are different and their sum is not
`v - w`, so they cannot both fail.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

private theorem avoid_zero {r : ℕ} {v w a b : Fin r → ℤ}
    (different : a ≠ b) (sum : a + b ≠ v - w) :
    (v - a ≠ 0 ∧ w + a ≠ 0) ∨ (v - b ≠ 0 ∧ w + b ≠ 0) := by
  have bad (t : Fin r → ℤ) (h : ¬ (v - t ≠ 0 ∧ w + t ≠ 0)) : t = v ∨ t = -w := by
    by_cases he : v - t = 0
    · exact Or.inl (sub_eq_zero.mp he).symm
    exact Or.inr (eq_neg_of_add_eq_zero_right (by_contra fun hn ↦ h ⟨he,hn⟩))
  by_contra h
  obtain ⟨ha,hb⟩ := not_or.mp h
  rcases bad a ha with rfl|rfl <;> rcases bad b hb with rfl|rfl
  · exact different rfl
  · exact sum (sub_eq_add_neg ..).symm
  · exact sum ((add_comm ..).trans (sub_eq_add_neg ..).symm)
  · exact different rfl

theorem exchange_fraction {r L Q : ℕ} (hL : 0 < L) (hQ : 2 < Q)
    {v w : Fin r → ℤ} (hne : v ≠ w)
    (cong : ∀ i, ((L * Q * (Q+1) : ℕ) : ℤ) ∣ v i - w i) :
    ∃ (J : ℕ) (p : Fin r → ℤ), Q ≤ J ∧ v - w = (J : ℤ) • ((L : ℤ) • p) ∧
      v - (L : ℤ) • p ≠ 0 ∧ w + (L : ℤ) • p ≠ 0 ∧
      energy (v - (L : ℤ) • p) + energy (w + (L : ℤ) • p) < energy v + energy w := by
  choose u hu using cong
  have he : v - w = ((L * Q * (Q+1) : ℕ) : ℤ) • u := funext hu
  have h : u ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (he.trans (smul_zero _)))
  let x := (L : ℤ) • u
  have hx : x ≠ 0 := smul_ne_zero (show (L : ℤ) ≠ 0 by omega) h
  have diff : v - w = ((Q : ℤ) * (Q+1)) • x := by
    unfold x
    rw [he,smul_smul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,
      mul_comm (L : ℤ)]
  have inj := smul_left_injective ℤ hx
  have different : ((Q : ℤ)+1) • x ≠ (Q : ℤ) • x :=
    fun e ↦ (show (Q : ℤ)+1 ≠ Q by omega) (inj e)
  have sum : ((Q : ℤ)+1) • x + (Q : ℤ) • x ≠ v - w := by
    rw [← add_smul,diff]
    intro e
    have hq : 2 < (Q : ℤ) := by omega
    have := inj e
    nlinarith
  rcases avoid_zero different sum with ⟨hv,hw⟩|⟨hv,hw⟩
  · have eq : v - w = (Q : ℤ) • (((Q : ℤ)+1) • x) := by rw [smul_smul,diff]
    refine ⟨Q,((Q : ℤ)+1) • u,le_rfl,?_⟩
    rw [smul_comm (L : ℤ) ((Q : ℤ)+1)]
    exact ⟨eq,hv,hw,energy_decrease (by omega) hne eq⟩
  · have eq : v - w = ((Q+1 : ℕ) : ℤ) • ((Q : ℤ) • x) := by
      rw [smul_smul,Nat.cast_add,Nat.cast_one,mul_comm,diff]
    refine ⟨Q+1,(Q : ℤ) • u,Nat.le_succ _,?_⟩
    rw [smul_comm (L : ℤ) (Q : ℤ)]
    exact ⟨eq,hv,hw,energy_decrease (by omega) hne eq⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Boundedly many gains in a maximum partition

Two different gains agreeing modulo L Q (Q+1) admit a signed exchange
that strictly reduces the sum of the squared norms while retaining
the number of parts.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset Exchange

theorem Exchange.distinct {N h r m L Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}
    {ε : ℝ} (hz : ∀ l, z l = 0 ∨ z l = 1) (hf : Partition T z f)
    (low : ∀ g : Fin m → Fin N → ℤ, Partition T z g →
      ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i))
    (round : OnParts T W f 2 L ε) (hL : 0 < L) (hQ : 2 < Q)
    (small : 1 / (Q : ℝ) ≤ ε) (i j : Fin m)
    (cong : ∀ t, ((L * Q * (Q+1) : ℕ) : ℤ) ∣ readings W f i t - readings W f j t) :
    readings W f i = readings W f j := by
  by_contra ne
  have ij : i ≠ j := fun e ↦ ne (congrArg (readings W f) e)
  obtain ⟨J,p,hJ,diff,hi,hj,drop⟩ := exchange_fraction hL hQ ne cong
  have tiny := (one_div_le_one_div_of_le (show (0 : ℝ) < Q by exact_mod_cast (by omega : 0 < Q))
    (show (Q : ℝ) ≤ J by exact_mod_cast hJ)).trans small
  obtain ⟨u,ht,hw,box⟩ := pair round (by omega : 0 < J) tiny diff
  have bound := low _ (exchange (W := W) ij hz hf ht (by rw [hw]; exact hi)
    (by rw [hw]; exact hj) box)
  have value := account ij u f (fun x ↦ energy (W *ᵥ x))
  simp only [mulVec_add,mulVec_sub,hw] at value
  unfold readings at bound drop
  omega

theorem mod_count {m r M : ℕ} (hM : 0 < M) (v : Fin m → Fin r → ℤ)
    (inj : ∀ i j, (∀ t, (M : ℤ) ∣ v i t - v j t) → v i = v j) :
    (univ.image v).card ≤ M ^ r := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let code : (Fin r → ℤ) → Fin r → ZMod M := fun x t ↦ x t
  have bound : (univ.image v).card ≤ (univ : Finset (Fin r → ZMod M)).card := by
    refine card_le_card_of_injOn code (fun _ _ ↦ mem_univ _) ?_
    intro x hx y hy same
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine inj i j fun t ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_
    rw [Int.cast_sub, sub_eq_zero]
    exact congrFun same t
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] using bound

theorem typeReduction :
    ∀ a d, UnionRounding a d → BoundedTypes a d := by
  intro a d round
  obtain ⟨ε,L,hε,hL,apply⟩ := round 2
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / ε)
  let Q := q + 3
  have hQ : 2 < Q := by unfold Q; omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hs : 1 / (Q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hQ',mul_comm]
    exact (div_le_iff₀ hε).mp (hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega)))
  let M := L * Q * (Q + 1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M ^ a,?_⟩
  intro N h r T W hr stack z hz ht hne
  obtain ⟨m,f,hf,low⟩ := optimal_parts T W z hz ht hne
  refine ⟨m,f,hf,le_trans (mod_count hM _ ?_) (Nat.pow_le_pow_right hM hr)⟩
  exact Exchange.distinct hz hf.toPartition low (apply T W hr stack z hz ht f hf) hL hQ hs

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # The grid of supported binary words is finite and contains zero -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
  (F : Finset (Fin N)) (Q : ℕ)

/-- The witnesses are binary words even when Q is zero. -/
theorem sites_finite : (sites T W F Q).Finite := by
  let f (b : Fin N → Bool) := realGain (W *ᵥ (fun i ↦ if b i then 1 else 0))
  apply (Set.finite_range f).subset
  rintro _ ⟨p, ⟨x, _, hx, _, he⟩, rfl⟩
  refine ⟨fun i ↦ decide (x i = 1), ?_⟩
  have eq : (fun i ↦ if decide (x i = 1) then (1 : ℤ) else 0) = x := by
    funext i
    rcases hx i with hi | hi <;> simp [hi]
  unfold f
  rw [eq, he]

theorem zero_site : (0 : Fin r → ℝ) ∈ sites T W F Q := by
  refine ⟨0, ⟨0, fun _ _ ↦ rfl, fun _ ↦ Or.inl rfl, mulVec_zero _, ?_⟩, ?_⟩
  · rw [smul_zero, mulVec_zero]
  · ext
    simp [realGain]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Lattice interpolation on the hull of supported words

Extract a finite convex combination of sites. Interpolation with the
trivial label and zero cost recovers the target while pins enforce the
support restriction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

private def pins (F : Finset (Fin N)) : Box N where
  lower := 0
  upper := fun i ↦ if i ∈ F then 1 else 0
  bounds := by intro i; split <;> simp

private theorem pins_iff {F : Finset (Fin N)} {x : Fin N → ℤ} :
    (pins F).Contains x ↔ On F x ∧ ∀ i, x i = 0 ∨ x i = 1 := by
  simp only [Box.Contains, pins, Pi.zero_apply]
  constructor
  · intro h
    constructor
    · intro i hi
      have := h i
      rw [ite_eq_right hi] at this
      exact le_antisymm this.2 this.1
    · intro i
      have := h i
      split at this <;> omega
  rintro ⟨hs, hb⟩ i
  split
  · have := hb i
    omega
  · simp [hs i ‹i ∉ F›]

theorem ClosedGrid.of_interpolation (solve : InterpolationAt T W (0 : Fin N → Unit) Q)
    (F : Finset (Fin N)) : ClosedGrid T W F Q := by
  intro p hp
  obtain ⟨ι, hι, q, w, hq, _, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have mem (i : ι) : q i ∈ sites T W F Q := hq ⟨i, rfl⟩
  have rep (i : ι) : ∃ x : Fin N → ℤ, (pins F).Contains x ∧ T *ᵥ x = 0 ∧
      (∃ z : Fin r → ℤ, W *ᵥ x = (Q : ℤ) • p + (Q : ℤ) • z) ∧
      realGain (W *ᵥ x) = q i := by
    obtain ⟨u, ⟨x, hx, bx, ht, hu⟩, eq⟩ := mem i
    exact ⟨x, pins_iff.mpr ⟨hx, bx⟩, ht, ⟨u - p, by rw [hu, smul_sub, add_sub_cancel]⟩,
      by rw [hu, eq]⟩
  choose x hx ht hu eq using rep
  have mean (j : Fin r) : ∑ i, w i * ((W *ᵥ x i) j : ℝ) = (((Q : ℤ) • p) j : ℝ) := by
    rw [← funext eq] at he
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realGain] using congrFun he j
  obtain ⟨y, hy, hty, _, hwy, _⟩ := solve (pins F) 0 ((Q : ℤ) • p) 0 0 x w
    (fun i ↦ ⟨hx i, ht i, Subsingleton.elim _ _, hu i⟩) (fun i ↦ (hw i).le) hs mean
  exact ⟨y, (pins_iff.mp hy).1, (pins_iff.mp hy).2, hty, hwy⟩

theorem gridInterpolation :
    ∀ {N h r B d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      0 < r → 0 < B → 0 < d → Splits T W B → BoundedStack T W d →
      ∀ F : Finset (Fin N), ClosedGrid T W F (modulus r 1 B d) := by
  intro N h r B d T W hr hB hd split s F
  obtain ⟨J, hj⟩ := s.pivot
  have full := fullGains_of_pivot T W J d hj (s.bound J)
  have solve := interpolation T W (0 : Fin N → Unit) B d hB hd hr split full
  rw [Fintype.card_unit] at solve
  exact ClosedGrid.of_interpolation solve F

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# One exchange suffices for the support comparison

Let u and w maximize and minimize a linear form on the residue words.
An interior point admits a perturbation of value twice the contracted
width. Flatness gives a residue word near u congruent to an optimizer
of the perturbed objective. Moving Q steps out of 2Q+1 towards that
optimizer still gives a residue word, so the interior value is at most
the value at u.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Hull

open Matrix Finset

private theorem estimate {q η u w x v y z t : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η)
    (gap : w ≤ u) (low : w ≤ y) (gain : t + 2 * η * (u - w) ≤ v)
    (affine : x = (1-η) * u + η * y) (step : x + q * z ≤ u)
    (target : x + (2*q+1) * z = v) : t ≤ u := by
  have h : u - x ≤ η * (u - w) := by
    nlinarith only [affine,mul_le_mul_of_nonneg_left low hη]
  have hq' : 0 < q := by linarith only [hq]
  have first : q * (v-u) ≤ (q+1) * (u-x) := by
    rw [← target]
    nlinarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*q+1 by positivity)]
  have last : q * (v-u) ≤ 2*q * (η * (u - w)) :=
    (first.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hq]) (mul_nonneg hη (sub_nonneg.mpr gap)))
  apply le_of_mul_le_mul_left _ hq'
  nlinarith only [last,mul_le_mul_of_nonneg_left gain hq'.le]

theorem frac_pos (d : ℕ) : 0 < fraction d := by
  unfold fraction
  have := Nat.factorial_pos d
  positivity

theorem frac_le_one (d : ℕ) : fraction d ≤ 1 := by
  unfold fraction
  have hh : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  exact div_le_one_of_le₀ (by linarith) (by positivity)

variable {N h r d B Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {x : Fin N → ℝ}

theorem inside (stack : BoundedStack T W d) (hx : InFace T F d x)
    (split : Splits T W B) (hB : 0 < B) (hq : B * B.factorial ∣ Q) (pos : 0 < Q)
    (closed : ClosedGrid T W F Q) (hits : Hits (sites T W F Q) Q (fraction d)) :
    realMatrix W *ᵥ x ∈ convexHull ℝ (sites T W F Q) := by
  have fin := sites_finite T W F Q
  refine support fin _ fun c ↦ ?_
  obtain ⟨u,hu,w,hw,gap,top,low⟩ := extrema fin ⟨_,zero_site T W F Q⟩ c
  obtain ⟨v,hv,gain⟩ := face_support stack hx hu hw c
  obtain ⟨p,z,y,eq,hy,aff⟩ := hits u hu v
  have near : realGain ((Q : ℤ) • p) ∈ convexHull ℝ (sites T W F Q) := by
    rw [aff]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu) hy
      (sub_nonneg.mpr (frac_le_one d)) (frac_pos d).le (sub_add_cancel _ _)
  have step := top _ ((closed p near).move hv eq split hB hq pos)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at step
  have cast : realGain ((Q : ℤ) • p) + (2*(Q : ℝ)+1) • realGain z = realGain v := by
    rw [← eq]
    ext
    simp [realGain]
  have target := congrArg (c ⬝ᵥ ·) cast
  have affine := congrArg (c ⬝ᵥ ·) aff
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at target affine
  exact ⟨u,hu,estimate (by exact_mod_cast pos) (frac_pos d).le gap (low y hy)
    gain affine step target⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Hull

/-!
# A primitive null direction from a narrow residue hull

Take a multiple `M` of the original modulus larger than the width threshold.
The value of a narrow row on a word of gain divisible by `M` must vanish.
Removing the content preserves vanishing and gives a row that is nonzero
modulo every prime.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r Q M : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {K : ℝ} {a : Fin r → ℤ}

private theorem dot_divisible {m : ℤ} (u : Fin r → ℤ) {v : Fin r → ℤ}
    (hv : ∀ i, m ∣ v i) : m ∣ u ⬝ᵥ v :=
  dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hv i) _

/-- Comparing a site with zero in both orders bounds the absolute value. -/
private theorem narrow_null (hQ : Q ∣ M) (hM : K < (M : ℝ))
    (small : ∀ v ∈ sites T W univ Q, ∀ w ∈ sites T W univ Q,
      realGain a ⬝ᵥ (v - w) < K) :
    NullValue T W (a ᵥ* W) M := by
  intro x bx tx hx
  have site : realGain (W *ᵥ x) ∈ sites T W univ Q := by
    choose y hy using fun i ↦ (Int.natCast_dvd_natCast.mpr hQ).trans (hx i)
    have eq : W *ᵥ x = (Q : ℤ) • y := funext hy
    exact ⟨y, ⟨x, fun i hi ↦ by simp at hi, bx, tx, eq⟩, congrArg realGain eq⟩
  have zero := zero_site T W univ Q
  have upper := small _ site _ zero
  have lower := small _ zero _ site
  rw [sub_zero] at upper
  rw [zero_sub, dotProduct_neg] at lower
  have bound : |realGain a ⬝ᵥ realGain (W *ᵥ x)| < (M : ℝ) :=
    (abs_lt.mpr ⟨neg_lt.mp lower, upper⟩).trans hM
  have cast : realGain a ⬝ᵥ realGain (W *ᵥ x) = ((a ⬝ᵥ W *ᵥ x : ℤ) : ℝ) := by
    simp [realGain, dotProduct]
  rw [cast, ← Int.cast_abs] at bound
  rw [← dotProduct_mulVec]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dot_divisible a hx)
  rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
  exact_mod_cast bound

/-- A narrow row on the zero-residue hull gives a nontrivial value that
vanishes on words labelled zero for one fixed larger modulus. -/
theorem nullDirection :
    ∀ Q : ℕ, 0 < Q → ∀ K : ℝ, 0 < K → ∃ M : ℕ, 0 < M ∧
      ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
        ¬ Wide (sites T W univ Q) K → ∀ p : ℕ, p.Prime →
        ∃ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) ∧ NullValue T W (a ᵥ* W) M := by
  intro Q hQ K hK
  obtain ⟨m, hm⟩ := exists_nat_gt K
  have large : K < ((Q * m : ℕ) : ℝ) :=
    hm.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left m hQ)
  refine ⟨Q * m, Nat.cast_pos.mp (hK.trans large), ?_⟩
  intro N h r T W narrow p hp
  unfold Wide at narrow
  push Not at narrow
  obtain ⟨b, hb, small⟩ := narrow
  have vanish := narrow_null (dvd_mul_right Q m) large small
  obtain ⟨a, q, n, hn, dual, eq⟩ := primitive_gain b hb
  refine ⟨a, ?_, ?_⟩
  · by_contra! h
    have d := dot_divisible q h
    rw [dual] at d
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using d))
  · intro x bx tx hx
    have e := vanish x bx tx hx
    rw [← dotProduct_mulVec, eq, smul_dotProduct, smul_eq_mul, dotProduct_mulVec] at e
    exact (mul_eq_zero.mp e).resolve_left (by omega)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Width transfer from a uniform centered packing estimate

The larger modulus and the prime are chosen before the instance.
The primitive direction may depend on it. Only the binary word gains
and the marked packing bound enter the concluding contradiction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix SignedCopies

theorem transfer_width (lower : (
    ∀ r d p b : ℕ, p.Prime → d < p → ∃ K : ℝ, 0 < K ∧
      ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
        BoundedStack T W d → Wide (sites T W univ 1) K →
        ∀ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) → ¬ Packed (Marked T (a ᵥ* W) p) b)) (center : (
    ∀ {N h n e r d M : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n) (W : Matrix (Fin r) (Fin N) ℤ),
      0 < M → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      Coupled T E π → (∃ y, InFace T univ d y) →
      ∃ z : Fin N → ℤ, (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧
        (∀ i, (M : ℤ) ∣ (W *ᵥ z) i) ∧ Near T E π z d (M^r))) :
    CenteredPacking → ResidueWidth := by
  intro estimates r d Q hr hd hQ K hK
  obtain ⟨M,hM,rule⟩ := nullDirection Q hQ K hK
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (max d M + 1)
  obtain ⟨b,upper⟩ := estimates r d M p hd hM (by omega) hp
  obtain ⟨H,hH,lower⟩ := lower r d p b hp (by omega)
  refine ⟨H,hH,?_⟩
  intro N h T W stack face wide
  by_contra narrow
  obtain ⟨a,ha,null⟩ := rule T W narrow p hp
  have hn : 0 < N := by
    obtain ⟨I,_⟩ := stack.pivot
    exact Nat.zero_lt_of_lt (I (.inr ⟨0,by omega⟩)).isLt
  obtain ⟨n,e,E,π,lift,pack⟩ := upper T hn stack.tu stack.full
  obtain ⟨z,bz,ker,hz,near⟩ := center T E π W hM stack.tu stack.full lift face
  have s := stack.reorient (around_unit bz)
  exact lower _ _ s (around_wide bz ker wide) a ha
    (pack z bz ker near _ _ (around_null bz ker hz null))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Spending half the face margin on a perturbation

The difference of two binary word lifts has coordinates in [-1,1].
Perturbing by one quarter of the reciprocal factorial leaves exactly
the margin required by the scaled support hypothesis. The objective
comparison then divides out the original scaling factor.
-/


/-!
# The scaled target belongs to the residue hull

Flatness supplies a point close to the maximizing site from which
a single admissible move approaches the perturbed word. Maximality
bounds the value of this move. The perturbation pays the difference
between the perturbed word and the original target.
-/


/-!
# A row dependence lowers the gain rank

Parametrize the joint space by the top row space and the coefficients
of the gain rows. A nonzero coefficient vector producing a top row
gives a nonzero kernel element in this parametrization.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap

variable {N h r : ℕ}

private theorem strict_range {E G : Type} [AddCommGroup E] [Module ℚ E]
    [Module.Finite ℚ E] [AddCommGroup G] [Module ℚ G]
    (g : E →ₗ[ℚ] G) {z : E} (hz : z ∈ LinearMap.ker g) (hne : z ≠ 0) :
    finrank ℚ (LinearMap.range g) < finrank ℚ E := by
  have : Nontrivial (LinearMap.ker g) :=
    ⟨⟨⟨z, hz⟩, 0, fun e ↦ hne (congrArg Subtype.val e)⟩⟩
  have hker : 0 < finrank ℚ (LinearMap.ker g) := Module.finrank_pos
  exact (Nat.lt_add_of_pos_right hker).trans_eq g.finrank_range_add_finrank_ker

private theorem rank_drop (U : Submodule ℚ (Fin N → ℚ))
    (f : (Fin r → ℚ) →ₗ[ℚ] (Fin N → ℚ)) {c : Fin r → ℚ} (hc : c ≠ 0) (dep : f c ∈ U) :
    finrank ℚ ↥(U ⊔ LinearMap.range f) - finrank ℚ U < r := by
  let g := U.subtype.coprod f
  let z : U × (Fin r → ℚ) := (⟨-f c, U.neg_mem dep⟩, c)
  have hz : z ∈ LinearMap.ker g := neg_add_cancel (f c)
  have hne : z ≠ 0 := fun e ↦ hc (congrArg Prod.snd e)
  have hr : 0 < r := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hc
    exact Nat.zero_lt_of_lt i.isLt
  have dim := strict_range g hz hne
  have range : LinearMap.range g = U ⊔ LinearMap.range f := by
    unfold g
    rw [LinearMap.range_coprod, U.range_subtype]
  rw [range, finrank_prod, finrank_pi, Fintype.card_fin] at dim
  omega

/-- A nontrivial integral combination of gain rows in the rational top
row space forces rank loss on the retained columns. -/
theorem gainRank_lt {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    (F : Finset (Fin N)) (a : Fin r → ℤ) (ha : a ≠ 0)
    (dep : (fun i ↦ ((a ᵥ* W) (F.orderEmbOfFin rfl i) : ℚ)) ∈ rowSpace (restrictCols F T)) :
    gainRank T W F < r := by
  let c : Fin r → ℚ := fun i ↦ (a i : ℚ)
  have hc : c ≠ 0 := by
    intro e
    apply ha
    funext i
    have hi : (a i : ℚ) = 0 := congrFun e i
    exact_mod_cast hi
  let A := (restrictCols F W).map (Int.castRingHom ℚ)
  have eq : rowSpace (restrictCols F W) = LinearMap.range Aᵀ.mulVecLin := by
    rw [range_mulVecLin]
    rfl
  rw [gainRank, eq]
  apply rank_drop _ _ hc
  rw [mulVecLin_apply, mulVec_transpose]
  have cast : c ᵥ* A = fun i ↦ ((a ᵥ* W) (F.orderEmbOfFin rfl i) : ℚ) :=
    funext fun i ↦ ((Int.castRingHom ℚ).map_vecMul W a (F.orderEmbOfFin rfl i)).symm
  rwa [cast]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Deleting the support of a sparse residual -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

/-- The nonzero gain combination lies in the TU row space after deleting
the columns carrying its residual.  The original row coefficients still
witness membership after the remaining columns are reindexed. -/
theorem sparse_drop (sparse : (
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
      ∀ (c : Fin N → ℤ) (K : ℕ),
        (∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
          realGain c ⬝ᵥ x ≤ (K : ℝ)) →
        ∃ z : Fin N → ℤ, (univ.filter (fun i ↦ z i ≠ 0)).card ≤ K ∧
          (fun i ↦ ((c i - z i : ℤ) : ℚ)) ∈ Cap.rowSpace T)) {N h r K : ℕ}
    {T : Matrix (Fin h) (Fin N) ℤ} (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (tu : T.IsTotallyUnimodular) (a : Fin r → ℤ) (ha : a ≠ 0)
    (small : ∀ x : Fin F.card → ℝ, (∀ i, |x i| ≤ 1) →
      realMatrix (restrictCols F T) *ᵥ x = 0 →
      realGain (a ᵥ* restrictCols F W) ⬝ᵥ x ≤ (K : ℝ)) :
    ∃ S : Finset (Fin N), S.card ≤ K ∧ gainRank T W (F \ S) < r := by
  obtain ⟨z, hz, dep⟩ := sparse (restrictCols F T) (tu.submatrix id (F.orderEmbOfFin rfl))
    (a ᵥ* restrictCols F W) K small
  let R := univ.filter fun i ↦ z i ≠ 0
  let S := R.image (F.orderEmbOfFin rfl)
  let G := F \ S
  refine ⟨S, card_image_le.trans hz, gainRank_lt G a ha ?_⟩
  rw [Cap.rowSpace_eq_range] at dep ⊢
  obtain ⟨c, hc⟩ := dep
  refine ⟨c, funext fun i ↦ ?_⟩
  have mem : G.orderEmbOfFin rfl i ∈ F ∧ G.orderEmbOfFin rfl i ∉ S :=
    mem_sdiff.mp (G.orderEmbOfFin_mem rfl i)
  obtain ⟨j, hj⟩ : ∃ j, F.orderEmbOfFin rfl j = G.orderEmbOfFin rfl i := by
    change G.orderEmbOfFin rfl i ∈ Set.range (F.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact mem.1
  have zero : z j = 0 := by
    by_contra nz
    exact mem.2 (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, nz⟩, hj⟩)
  have eq := congrFun hc j
  change ((T.map (Int.castRingHom ℚ))ᵀ *ᵥ c) (F.orderEmbOfFin rfl j) =
    (((a ᵥ* W) (F.orderEmbOfFin rfl j) - z j : ℤ) : ℚ) at eq
  rw [zero, sub_zero, hj] at eq
  exact eq

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A price annihilating the cone forces gain rank loss

A real vector on the restricted columns extends by zeros. On the
collective support the shift lemma makes this extension a difference
of cone points. Apply the price and pass to the rational perpendicular.
-/


/-! # Width left in a central lattice slice

Complete a nonzero integer row on the last n coordinates by rounding
the coefficient of the first coordinate. The rounding loss is at most
half the width of that coordinate, which is at most three quarters of D.
The affine section then costs a factor of four.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Flat

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {D : ℝ}

theorem tail_reading (k : ℤ) (b : Fin n → ℤ) (x : Fin (n+1) → ℝ) :
    realGain (Fin.cons k b) ⬝ᵥ x = (k : ℝ) * x 0 + realGain b ⬝ᵥ (x ∘ Fin.succ) := by
  rw [dotProduct,Fin.sum_univ_succ]
  simp [realGain,dotProduct]

theorem tail_width (wide : Wide S D)
    (short : ∀ x ∈ S, ∀ y ∈ S, x 0 - y 0 ≤ (3/2 : ℝ) * D)
    {e : Fin (n+1) → ℝ} {p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (diff : ∀ x ∈ S, ∀ y ∈ S, p x - p y =
      (1/4 : ℝ) • (x - y - (x 0 - y 0) • e)) :
    Wide ((fun x ↦ p x ∘ Fin.succ) '' S) (D/16) := by
  intro b hb
  let α := realGain b ⬝ᵥ (e ∘ Fin.succ)
  let k := round α
  have ne : (Fin.cons (-k) b : Fin (n+1) → ℤ) ≠ 0 := by
    intro h
    exact hb (funext fun i ↦ by simpa using congrFun h i.succ)
  obtain ⟨x,hx,y,hy,h⟩ := wide _ ne
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  have bound : |x 0 - y 0| ≤ 3/2 * D :=
    abs_le.mpr ⟨by linarith only [short y hy x hx],short x hx y hy⟩
  have loss : (x 0 - y 0) * (α - (k : ℝ)) ≤ (3/2 * D) * (1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul bound (abs_sub_round _) (abs_nonneg _) ((abs_nonneg _).trans bound)
  rw [tail_reading,Int.cast_neg,Pi.sub_apply] at h
  change D/16 ≤ realGain b ⬝ᵥ ((p x - p y) ∘ Fin.succ)
  rw [diff x hx y hy]
  change D/16 ≤ realGain b ⬝ᵥ ((1/4 : ℝ) •
    ((x - y) ∘ Fin.succ - (x 0 - y 0) • (e ∘ Fin.succ)))
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change D/16 ≤ 1/4 * (realGain b ⬝ᵥ ((x - y) ∘ Fin.succ) - (x 0 - y 0) * α)
  linarith only [loss,h]

end GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-!
# A finite hull of large integer width contains a lattice point

Choose a primitive row with width less than three halves of a common
width bound. Turn it into the first coordinate, take a central integral
slice and recurse on the remaining coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Flat

theorem Wide.lower {n : ℕ} {S : Set (Fin n → ℝ)} {K D : ℝ} (h : Wide S D)
    (le : K ≤ D) : Wide S K := by
  intro a ha
  obtain ⟨x,hx,y,hy,b⟩ := h a ha
  exact ⟨x,hx,y,hy,le.trans b⟩

theorem flatness : Flatness := by
  intro r
  induction r with
  | zero =>
    refine ⟨1,zero_lt_one,fun S _ ne _ ↦ ?_⟩
    obtain ⟨x,hx⟩ := ne
    exact ⟨0,subset_convexHull ℝ _ (show realGain (0 : Fin 0 → ℤ) ∈ S by rw [Subsingleton.elim (realGain (0 : Fin 0 → ℤ)) x]; exact hx)⟩
  | succ n ih =>
    obtain ⟨K,hK,inside⟩ := ih
    refine ⟨4 + 16 * K,by positivity,?_⟩
    intro S fin _ wide
    obtain ⟨D,le,bound,a,b,prim,short⟩ := short_row fin (by positivity) wide
    obtain ⟨R,finite,hw,first,back⟩ := turn prim bound short
    have hr := finite fin
    obtain ⟨t,e,p,hp,diff⟩ := slice hr (hw.lower (by linarith))
    have width := tail_width hw first diff
    have ne : R.Nonempty := by
      obtain ⟨x,hx,_⟩ := hw 1 (by simp)
      exact ⟨x,hx⟩
    obtain ⟨z,hz⟩ := inside _ (hr.image _) (ne.image _) (width.lower (by linarith))
    exact back (slice_pull hp hz)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Simultaneous fractional-part approximation

For at most K coordinates there are at most P^K patterns of fractional
parts binned at precision 1/P. A repeated pattern supplies a positive
multiplier bounded independently of the entries.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.WordApprox

variable {P K : ℕ}

private def bin (hp : 0 < P) (x : ℝ) : Fin P :=
  ⟨⌊Int.fract x * P⌋₊,by
    have pos : (0 : ℝ) < P := by exact_mod_cast hp
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) pos.le)]
    exact mul_lt_of_lt_one_left pos (Int.fract_lt_one _)⟩

private theorem near {hp : 0 < P} {x y : ℝ} (he : bin hp x = bin hp y) :
    |Int.fract y - Int.fract x| < 1 / (P : ℝ) := by
  have pos : (0 : ℝ) < P := by exact_mod_cast hp
  have eq : ⌊Int.fract x * P⌋₊ = ⌊Int.fract y * P⌋₊ := congrArg Fin.val he
  have hx := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) pos.le)
  have hy := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) pos.le)
  have ux := Nat.lt_floor_add_one (Int.fract x * P)
  have uy := Nat.lt_floor_add_one (Int.fract y * P)
  rw [eq] at hx ux
  rw [lt_div_iff₀ pos, ← abs_of_pos pos, ← abs_mul, sub_mul, abs_lt]
  constructor <;> linarith

theorem simultaneous {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ K)
    (hp : 0 < P) (x : ι → ℝ) :
    ∃ (j : ℕ) (z : ι → ℤ), 0 < j ∧ j ≤ P^K ∧
      ∀ i, |(j : ℝ) * x i - z i| < 1 / (P : ℝ) := by
  classical
  let pattern := fun t : Fin (P^K + 1) ↦ fun i ↦ bin hp ((t.val : ℝ) * x i)
  have hc : Fintype.card (ι → Fin P) < Fintype.card (Fin (P^K + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hp hk)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt pattern hc
  obtain ⟨s,t,hst,eq⟩ : ∃ s t, s < t ∧ pattern s = pattern t := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,he⟩
    exact ⟨b,a,h,he.symm⟩
  have h : s.val < t.val := hst
  refine ⟨t.val - s.val, fun i ↦ ⌊(t.val : ℝ) * x i⌋ - ⌊(s.val : ℝ) * x i⌋,
    by omega,by omega,fun i ↦ ?_⟩
  have close := near (congrFun eq i)
  rw [Nat.cast_sub h.le, Int.cast_sub, sub_mul, sub_sub_sub_comm]
  exact close

end GroupOptimization.DeltaModularIP.Shared.Gain.WordApprox

end

/-! # Approximating all multiplicities by divisible counts

Bin at precision finer than both ε/L and 1/L. After scaling, the error
is strictly below one. An integer that close to a point of [0,m] is
itself in [0,m], including when m is zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

private theorem count_bounds {m : ℕ} {y : ℝ} {z : ℤ}
    (hl : 0 ≤ y) (hu : y ≤ m) (he : |y - z| < 1) : 0 ≤ z ∧ z ≤ (m : ℤ) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp he
  have h₁ : (-1 : ℤ) < z := by
    exact_mod_cast (show (-1 : ℝ) < z by linarith)
  have h₂ : z < (m : ℤ) + 1 := by
    exact_mod_cast (show (z : ℝ) < m + (1 : ℝ) by linarith)
  omega

/-- Uniform simultaneous rounding of counts at a proper multiple of L.
The threshold depends only on the type bound, the modulus and the error. -/
theorem approximate_counts (K L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ K →
      ∀ (m : ι → ℕ) (n : ℕ), B < n →
        ∃ (j : ℕ) (a : ι → ℕ), 0 < j ∧ j < n ∧ L ∣ j ∧
          ∀ i, a i ≤ m i ∧ L ∣ a i ∧ |(j : ℝ) / n * m i - a i| ≤ ε := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : 0 < min 1 ε := lt_min zero_lt_one hε
  obtain ⟨P,hP⟩ := exists_nat_gt ((L : ℝ) / min 1 ε)
  have hp : (0 : ℝ) < P := (div_pos hl hd).trans hP
  have pos : 0 < P := by exact_mod_cast hp
  have fine : (L : ℝ) * (1 / P) < min 1 ε := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hd).mp hP
  refine ⟨L * P^K, Nat.mul_pos hL (pow_pos pos K),?_⟩
  intro ι _ hk m n hn
  obtain ⟨t,z,ht,hb,approx⟩ :=
    WordApprox.simultaneous hk pos (fun i ↦ (m i : ℝ) / n)
  have hj : L * t < n := (Nat.mul_le_mul_left L hb).trans_lt hn
  have upper : (↑(L * t) : ℝ) / n ≤ 1 := by
    have lt : (↑(L * t) : ℝ) < n := by exact_mod_cast hj
    exact div_le_one_of_le₀ lt.le (by positivity)
  refine ⟨L * t, fun i ↦ ((L : ℤ) * z i).toNat, Nat.mul_pos hL ht, hj, dvd_mul_right ..,
    fun i ↦ ?_⟩
  have err : |(↑(L * t) : ℝ) / n * m i - ((L : ℤ) * z i : ℤ)| < min 1 ε := by
    have eq : (↑(L * t) : ℝ) / n * m i - ((L : ℤ) * z i : ℤ) =
        L * ((t : ℝ) * ((m i : ℝ) / n) - z i) := by
      push_cast
      ring
    rw [eq, abs_mul, abs_of_pos hl]
    exact (mul_lt_mul_of_pos_left (approx i) hl).trans fine
  obtain ⟨lo,hi⟩ := count_bounds (by positivity)
    (mul_le_of_le_one_left (Nat.cast_nonneg (m i)) upper) (lt_min_iff.mp err).1
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg lo]
    exact dvd_mul_right ..
  have cast : (((L : ℤ) * z i).toNat : ℝ) = (((L : ℤ) * z i : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg lo]
  rw [cast]
  exact (lt_min_iff.mp err).2.le

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # One signed correction in a class of parts

A positive error requires an unselected part, while a negative error
requires a selected part. A class with zero error needs no representative.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.WordQuota

open Finset

variable {m : ℕ}

theorem correction (U S : Finset (Fin m)) (hs : S ⊆ U)
    {θ ε e : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hε : 0 < ε)
    (err : e = θ * (U.card : ℝ) - S.card) (small : |e| ≤ ε) :
    ∃ (s : Fin m → ℤ) (b : ℝ),
      (∀ i, (i ∈ S → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ S → 0 ≤ s i ∧ s i ≤ 1)) ∧
      (∀ i j, s i ≠ 0 → s j ≠ 0 → i = j) ∧
      (0 ≤ b ∧ b ≤ ε) ∧ ∑ i ∈ U, b * (s i : ℝ) = e := by
  by_cases hz : e = 0
  · exact ⟨fun _ ↦ 0,0,by simp,by simp,⟨le_rfl,hε.le⟩,by simp [hz]⟩
  have rep : ∃ (j : Fin m) (d : ℤ), j ∈ U ∧
      ((j ∈ S ∧ d = -1) ∨ (j ∉ S ∧ d = 1)) ∧ |e| * (d : ℝ) = e := by
    rcases lt_or_gt_of_ne hz with hn|hp
    · have h : 0 < (S.card : ℝ) :=
        (mul_nonneg hθ.le (Nat.cast_nonneg _)).trans_lt (sub_neg.mp (err ▸ hn))
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast h)
      exact ⟨j,-1,hs hj,Or.inl ⟨hj,rfl⟩,by simp [abs_of_neg hn]⟩
    have h : (S.card : ℝ) < U.card :=
      (sub_pos.mp (err ▸ hp)).trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hθ'.le)
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < U.card by exact_mod_cast h)
    exact ⟨j,1,hj,Or.inr ⟨hj',rfl⟩,by simp [abs_of_pos hp]⟩
  obtain ⟨j,d,hj,sign,eq⟩ := rep
  refine ⟨fun i ↦ if i = j then d else 0,|e|,?_,?_,⟨abs_nonneg _,small⟩,?_⟩
  · intro i
    by_cases h : i = j
    · subst i
      rcases sign with ⟨hm,rfl⟩ | ⟨hm,rfl⟩ <;> simp [hm]
    simp [h]
  · intro i k hi hk
    exact (show i = j by by_contra h; simp [h] at hi).trans
      (show k = j by by_contra h; simp [h] at hk).symm
  rw [sum_eq_single_of_mem j hj]
  · simpa using eq
  exact fun i _ hi ↦ by simp [hi]

end GroupOptimization.DeltaModularIP.Shared.Gain.WordQuota

/-! # Realizing rounded type counts in a partition

Select the given count within each type independently. The type map
is injective on the nonzero corrections, so the resulting signed union
contains at most one part per type.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

theorem quota {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Fin m → ι) (a : ι → ℕ) (θ ε : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (hε : 0 < ε)
    (ha : ∀ t, a t ≤ (univ.filter (fun i ↦ g i = t)).card)
    (he : ∀ t, |θ * ((univ.filter (fun i ↦ g i = t)).card : ℝ) - a t| ≤ ε) :
    ∃ (A : Finset (Fin m)) (s : Fin m → ℤ) (b : Fin m → ℝ),
      (∀ i, (i ∈ A → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ A → 0 ≤ s i ∧ s i ≤ 1)) ∧
      (univ.filter (fun i ↦ s i ≠ 0)).card ≤ Fintype.card ι ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ ε) ∧
      (∀ t, (A.filter (fun i ↦ g i = t)).card = a t) ∧
      ∀ t, ∑ i ∈ univ.filter (fun i ↦ g i = t), b i * (s i : ℝ) =
        θ * ((univ.filter (fun i ↦ g i = t)).card : ℝ) - a t := by
  let U := fun t ↦ univ.filter (fun i ↦ g i = t)
  choose S sub count using fun t ↦ exists_subset_card_eq (ha t)
  let A := univ.filter (fun i ↦ i ∈ S (g i))
  have mem (i) : i ∈ A ↔ i ∈ S (g i) := by simp [A]
  have parts (t) : A.filter (fun i ↦ g i = t) = S t := by
    ext i
    rw [mem_filter,mem]
    exact ⟨fun ⟨hi,h⟩ ↦ h ▸ hi,fun hi ↦ by
      have h := (mem_filter.mp (sub t hi)).2
      exact ⟨by rwa [h],h⟩⟩
  choose σ w signs unique bounds total using fun t ↦
    WordQuota.correction (U t) (S t) (sub t) hθ hθ' hε (by rw [count]) (he t)
  let s := fun i ↦ σ (g i) i
  let b := fun i ↦ if s i = 0 then 0 else w (g i)
  refine ⟨A,s,b,?_,?_,?_,fun t ↦ by rw [parts,count],?_⟩
  · intro i
    rw [mem]
    exact signs (g i) i
  · rw [← card_univ]
    refine card_le_card_of_injOn g (fun _ _ ↦ mem_univ _) ?_
    intro i hi j hj h
    have vi : σ (g i) i ≠ 0 := (mem_filter.mp hi).2
    have vj : σ (g j) j ≠ 0 := (mem_filter.mp hj).2
    rw [h] at vi
    exact unique (g j) i j vi vj
  · intro i
    unfold b
    split
    · exact ⟨le_rfl,hε.le⟩
    exact bounds (g i)
  intro t
  refine Eq.trans (sum_congr rfl ?_) (total t)
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [b,s,h]
  split
  · next hz => simp [hz]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Arbitrary capacity in the fractional packing inequality -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PackingDual

open Finset

/-- A bound for unit capacities scales to any nonnegative capacity.
If the inequality fails, the capacity can first be increased strictly
while preserving the violation, even if it was zero. -/
theorem scale {N b : ℕ} {P : (Fin N → ℤ) → Prop} (bound : Packed P b)
    {ι : Type} [Fintype ι] (f : ι → Fin N → ℤ) (hf : ∀ j, P (f j))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (t : ℝ) (ht : 0 ≤ t)
    (load : ∀ i, ∑ j, w j * (f j i : ℝ) ≤ t) :
    ∑ j, w j ≤ (b : ℝ) * t := by
  by_contra! violation
  let u := ((∑ j, w j) + t) / ((b : ℝ) + 1)
  have pos : 0 < (b : ℝ) + 1 := by positivity
  have htu : t < u := by
    apply (lt_div_iff₀ pos).mpr
    linarith
  have hu : 0 < u := ht.trans_lt htu
  have unit (i : Fin N) : ∑ j, w j / u * (f j i : ℝ) ≤ 1 := by
    simp only [div_mul_eq_mul_div, ← sum_div]
    exact (div_le_one hu).mpr ((load i).trans htu.le)
  have sum := bound f (fun j ↦ w j / u) hf (fun j ↦ div_nonneg (hw j) hu.le) unit
  rw [← sum_div, div_le_iff₀ hu] at sum
  have eq : u * ((b : ℝ) + 1) = (∑ j, w j) + t := div_mul_cancel₀ _ pos.ne'
  linarith

end GroupOptimization.DeltaModularIP.Shared.Gain.PackingDual

/-! # Rational covering prices from a fractional packing bound -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PackingDual

open Matrix Finset

/-- The three blocks of rows impose the budget, nonnegativity of prices,
and a unit price for each word. A Farkas certificate would pack these
words with weight exceeding the scaled budget. -/
theorem feasible {N b : ℕ} {P : (Fin N → ℤ) → Prop} (bound : Packed P b)
    {ι : Type} [Fintype ι] (f : ι → Fin N → ℤ) (hf : ∀ j, P (f j)) :
    ∃ c : Fin N → ℚ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ (b : ℚ) ∧
      ∀ j, 1 ≤ ∑ i, c i * (f j i : ℚ) := by
  let A : Matrix (Unit ⊕ Fin N ⊕ ι) (Fin N) ℚ :=
    Matrix.of (Sum.elim (fun _ _ ↦ 1) (Sum.elim
      (fun i k ↦ if i = k then -1 else 0) (fun j k ↦ -(f j k : ℚ))))
  let d : Unit ⊕ Fin N ⊕ ι → ℚ :=
    Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1))
  suffices ∃ c, A *ᵥ c ≤ d by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · simpa [A, d, mulVec, dotProduct, ite_mul] using hc (.inr (.inl i))
    · simpa [A, d, mulVec, dotProduct] using hc (.inl ())
    · simpa [A, d, mulVec, dotProduct, mul_comm] using hc (.inr (.inr j))
  by_contra hn
  obtain ⟨y, hy, eq, strict⟩ := (Matrix.not_exists_mulVec_le_iff A d).mp hn
  let t := y (.inl ())
  let w := fun j ↦ y (.inr (.inr j))
  have load (i : Fin N) : ∑ j, w j * (f j i : ℚ) ≤ t := by
    have hi := congrFun eq i
    simp [vecMul, dotProduct, A, Fintype.sum_sum_type, mul_ite] at hi
    have nn : 0 ≤ y (.inr (.inl i)) := hy _
    unfold w t
    linarith
  have scaled : ∑ j, w j ≤ (b : ℚ) * t := by
    have hs := scale bound f hf (fun j ↦ (w j : ℝ))
      (fun _ ↦ Rat.cast_nonneg.mpr (hy _)) (t : ℝ) (Rat.cast_nonneg.mpr (hy _))
      (fun i ↦ by exact_mod_cast load i)
    exact_mod_cast hs
  simp [d, dotProduct, Fintype.sum_sum_type] at strict
  unfold w t at scaled
  linarith

end GroupOptimization.DeltaModularIP.Shared.Gain.PackingDual

/-! # Covering all positive words -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

/-- A bound on fractional packings of positive words gives a nonnegative
cover of at most the same cost. -/
theorem cover_of_packed {N h b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {F : Finset (Fin N)} (bound : Packed (PositiveWord T F) b) : WordCover T F b := by
  let I : Box N := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp⟩
  let Ω := {x // PositiveWord T F x}
  have : Finite Ω := by
    apply Box.finite (I := I) (Q := PositiveWord T F)
    intro x hx i
    change 0 ≤ x i ∧ x i ≤ 1
    rcases hx.2.1 i with hi | hi <;> simp [hi]
  let : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨c, hc, budget, cover⟩ := PackingDual.feasible bound
    (fun j : Ω ↦ j.val) (fun j ↦ j.property)
  refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Rat.cast_nonneg.mpr (hc i), ?_, ?_⟩
  · change (∑ i, (c i : ℝ)) ≤ (b : ℝ)
    exact_mod_cast budget
  · intro x hx
    change 1 ≤ ∑ i, (c i : ℝ) * (x i : ℝ)
    exact_mod_cast cover ⟨x, hx⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # From packing to a fractional cover of marked circuits -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem marked_cover {N h b p : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {a : Fin N → ℤ}
    (pack : Packed (Marked T a p) b) :
    ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ (b : ℝ) ∧
      ∀ y, Marked T a p y → 1 ≤ c ⬝ᵥ realGain y := by
  let I : Box N := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp⟩
  let Ω := {x // Marked T a p x}
  have : Finite Ω := by
    apply Box.finite (I := I) (Q := Marked T a p)
    intro x hx i
    change 0 ≤ x i ∧ x i ≤ 1
    rcases hx.1.1.2.1 i with hi | hi <;> simp [hi]
  let : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨c,hc,budget,cover⟩ := PackingDual.feasible pack
    (fun j : Ω ↦ j.val) (fun j ↦ j.property)
  refine ⟨fun i ↦ (c i : ℝ),fun i ↦ Rat.cast_nonneg.mpr (hc i),?_,?_⟩
  · change (∑ i, (c i : ℝ)) ≤ (b : ℝ)
    exact_mod_cast budget
  intro x hx
  change 1 ≤ ∑ i, (c i : ℝ) * (x i : ℝ)
  exact_mod_cast cover ⟨x,hx⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# An integral gain with a nonzero mark rules out cheap covers

Minimize the nonnegative cover cost on the fibre. After scaling
by d! we have a nonnegative integral point, and the prime is larger
than d. A marked circuit below the new point contradicts the cover.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

variable {N h r d p b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℝ} {v : Fin r → ℤ}

private theorem cheap_scaled (s : BoundedStack T W d)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = realGain v)
    {c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) (sum : (∑ i, c i) ≤ (b : ℝ)) :
    ∃ z : Fin N → ℤ, 0 ≤ z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • v ∧
      c ⬝ᵥ realGain z < 1 := by
  have stacked := stacked_reading (L := 1) (p := v) ht (by simpa using hw)
  obtain ⟨y,he,sign,price,den⟩ := absolute_preimage s.minors x c _ hc stacked
  obtain ⟨yt,yw⟩ := split_reading he
  simp only [Nat.cast_one,one_smul] at yw
  have pos (i) := (sign i).1 (box i).1
  choose z hz using den
  have eq : realGain z = (d.factorial : ℝ) • y := funext fun i ↦ (hz i).symm
  refine ⟨z,fun i ↦ ?_,?_,?_,?_⟩
  · have ge := (mul_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial) (pos i)).trans_eq (hz i)
    exact_mod_cast ge
  · have e := real_image T z
    rw [eq,mulVec_smul,yt,smul_zero] at e
    simpa [realGain,funext_iff] using e.symm
  · have e := real_image W z
    rw [eq,mulVec_smul,yw] at e
    ext i
    have hi := (congrFun e i).symm
    simp only [realGain,Pi.smul_apply,smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  rw [eq,dotProduct_smul,smul_eq_mul]
  have ep : c ⬝ᵥ y = ∑ i, c i * |y i| :=
    sum_congr rfl (fun i _ ↦ by rw [abs_of_nonneg (pos i)])
  rw [ep]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left price (by positivity)) (cover_bound hc sum box)

theorem marked_small (s : BoundedStack T W d) (hp : p.Prime) (hd : d < p)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = realGain v)
    {a : Fin r → ℤ} (mark : ¬ ((p : ℤ) ∣ a ⬝ᵥ v)) :
    ¬ Packed (Marked T (a ᵥ* W) p) b := by
  intro pack
  obtain ⟨c,hc,sum,hit⟩ := marked_cover pack
  obtain ⟨z,pos,ker,gain,cheap⟩ := cheap_scaled s box ht hw hc sum
  have nz : ¬ ((p : ℤ) ∣ (a ᵥ* W) ⬝ᵥ z) := by
    rw [← dotProduct_mulVec,gain,dotProduct_smul,smul_eq_mul]
    intro h
    have dvd := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_right mark
    exact hd.not_ge (hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp dvd))
  obtain ⟨y,hy,hm,le⟩ := marked_subcircuit s.tu s.full _ p z pos ker nz
  apply cheap.not_ge
  refine (hit y ⟨hy,hm⟩).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc i))
  change (y i : ℝ) ≤ z i
  exact_mod_cast le i

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Hitting a residue class by flatness

After translation and scaling, an integer point in the new hull gives a
point on the Q-grid with the required residue modulo 2Q+1. The uniform
width threshold only depends on the scale, since translations cancel.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {r : ℕ}

/-- The image of the original hull contains the hull of the image. -/
private theorem image_hull (S : Set (Fin r → ℝ)) (b : Fin r → ℝ) (c : ℝ) :
    convexHull ℝ ((fun y ↦ b + c • y) '' S) ⊆
      (fun y ↦ b + c • y) '' convexHull ℝ S := by
  apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  refine ⟨s • x + t • y, convex_convexHull ℝ S hx hy hs ht hst, ?_⟩
  dsimp only
  rw [smul_add, smul_add, smul_add, add_add_add_comm (s • b), ← add_smul, hst, one_smul,
    smul_comm c s, smul_comm c t]

private theorem wide_image {S : Set (Fin r → ℝ)} {H c : ℝ} (hc : 0 < c)
    (wide : Wide S (H / c)) (b : Fin r → ℝ) :
    Wide ((fun y ↦ b + c • y) '' S) H := by
  intro a ha
  obtain ⟨x, hx, y, hy, hxy⟩ := wide a ha
  refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
  dsimp only
  rw [add_sub_add_left_eq_sub, ← smul_sub, dotProduct_smul, smul_eq_mul]
  exact (div_le_iff₀' hc).mp hxy

theorem flatHits :
    open Finset in
    Flatness → ∀ r Q : ℕ, 0 < Q → ∀ η : ℝ, 0 < η →
      ∃ K : ℝ, 0 < K ∧ ∀ S : Set (Fin r → ℝ), S.Finite → Wide S K → Hits S Q η := by
  intro flat r Q hQ η hη
  obtain ⟨H, hH, hit⟩ := flat r
  let D : ℝ := Q * ((2 * Q + 1 : ℕ) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let c := D⁻¹ * η
  have hc : 0 < c := mul_pos (inv_pos.mpr hd) hη
  refine ⟨H / c, div_pos hH hc, ?_⟩
  intro S fin wide u hu v
  let shift := (2 * (Q : ℝ)) • realGain v
  let b := D⁻¹ • ((1 - η) • u + shift)
  let f := fun y : Fin r → ℝ ↦ b + c • y
  obtain ⟨w, hw⟩ := hit (f '' S) (fin.image f) ⟨f u, u, hu, rfl⟩ (wide_image hc wide b)
  obtain ⟨y, hy, e⟩ := image_hull S b c hw
  let p := ((2 * Q + 1 : ℕ) : ℤ) • w - (2 : ℤ) • v
  refine ⟨p, v - (Q : ℤ) • w, y, ?_, hy, ?_⟩
  · funext i
    simp [p]
    ring
  have scale : (1 - η) • u + η • y + shift = D • realGain w := by
    rw [add_right_comm, ← e]
    dsimp only [b, c]
    rw [smul_add D, mul_smul D⁻¹ η, smul_inv_smul₀ hd.ne', smul_inv_smul₀ hd.ne']
  rw [eq_sub_of_add_eq scale]
  funext i
  simp [realGain, p, D, shift]
  ring

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# A nonzero lattice gain in a small dilation

Use the class of the all-ones vector modulo three. Because the origin
is a word gain, a contraction towards zero is just a dilation. The
residue condition ensures that flatness cannot return only the origin.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}

theorem convex_lift {y : Fin r → ℝ} (inHull : y ∈ convexHull ℝ (sites T W F 1)) :
    ∃ x : Fin N → ℝ, On F x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = y := by
  let C : Set (Fin r → ℝ) := {v | ∃ x : Fin N → ℝ, On F x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = v}
  have sub : sites T W F 1 ⊆ C := by
    rintro _ ⟨p,⟨z,hz,bz,zt,zw⟩,rfl⟩
    refine ⟨realGain z,fun i hi ↦ by simp [realGain,hz i hi],?_,?_,?_⟩
    · intro i
      rcases bz i with e|e <;> simp [realGain,e]
    · rw [real_image,zt]
      ext
      simp [realGain]
    rw [real_image,zw]
  apply convexHull_min sub _ inHull
  rintro _ ⟨x,hx,bx,xt,rfl⟩ _ ⟨z,hz,bz,zt,rfl⟩ a b ha hb hab
  refine ⟨a • x + b • z,fun i hi ↦ by simp [hx i hi,hz i hi],?_,?_,?_⟩
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (bx i).1) (mul_nonneg hb (bz i).1),
      (add_le_add (mul_le_of_le_one_right ha (bx i).2)
        (mul_le_of_le_one_right hb (bz i).2)).trans_eq hab⟩
  · rw [mulVec_add,mulVec_smul,mulVec_smul,xt,zt,smul_zero,smul_zero,add_zero]
  rw [mulVec_add,mulVec_smul,mulVec_smul]

theorem wide_lift (r : ℕ) (hr : 0 < r) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ) (F : Finset (Fin N)), Wide (sites T W F 1) K →
      ∃ (x : Fin N → ℝ) (v : Fin r → ℤ), On F x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ τ) ∧
        realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain v ∧ v ≠ 0 := by
  obtain ⟨K,hK,hit⟩ := flatHits flatness r 1 zero_lt_one τ hτ
  refine ⟨K,hK,?_⟩
  intro N h T W F wide
  obtain ⟨p,z,y,residue,hy,eq⟩ := hit _ (sites_finite T W F 1) wide _ (zero_site T W F 1) 1
  obtain ⟨x,hx,bx,xt,xw⟩ := convex_lift hy
  simp only [Nat.cast_one,one_smul,smul_zero,zero_add] at eq
  refine ⟨τ • x,p,fun i hi ↦ by simp [hx i hi],fun i ↦ ?_,?_,?_,?_⟩
  · exact ⟨mul_nonneg hτ.le (bx i).1,mul_le_of_le_one_right hτ.le (bx i).2⟩
  · rw [mulVec_smul,xt,smul_zero]
  · rw [mulVec_smul,xw,eq]
  intro e
  have bad := congrFun residue ⟨0,hr⟩
  norm_num [e] at bad
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# A small lift with a prescribed nonzero pairing modulo p

Flatness applied to the image of the sites under `y ↦ (τ y - b) / p`
hits the class of any integral vector `b` in the dilated hull. Choosing
a coordinate vector detects a coefficient of the marking row modulo `p`.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

/-- The width threshold is independent of the chosen residue class. -/
private theorem residue_hit (r p : ℕ) (hp : 0 < p) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Set (Fin r → ℝ), S.Finite → S.Nonempty → Wide S K →
      ∀ b : Fin r → ℤ, ∃ (y : Fin r → ℝ) (z : Fin r → ℤ),
        y ∈ convexHull ℝ S ∧ τ • y = realGain ((p : ℤ) • z + b) := by
  obtain ⟨H, hH, hit⟩ := flatness r
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc := mul_pos (inv_pos.mpr hp') hτ
  refine ⟨_, div_pos hH hc, ?_⟩
  intro S fin ne wide b
  let f : (Fin r → ℝ) →ᵃ[ℝ] (Fin r → ℝ) :=
    (p : ℝ)⁻¹ • (τ • AffineMap.id ℝ _ - AffineMap.const ℝ _ (realGain b))
  have imageWide : Wide (f '' S) H := by
    intro a ha
    obtain ⟨x, hx, y, hy, hxy⟩ := wide a ha
    refine ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, ?_⟩
    change H ≤ realGain a ⬝ᵥ
      ((p : ℝ)⁻¹ • (τ • x - realGain b) - (p : ℝ)⁻¹ • (τ • y - realGain b))
    rw [← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, ← mul_smul,
      dotProduct_smul, smul_eq_mul]
    exact (div_le_iff₀' hc).mp hxy
  obtain ⟨z, hz⟩ := hit _ (fin.image f) (ne.image f) imageWide
  rw [← f.image_convexHull] at hz
  obtain ⟨y, hy, eq⟩ := hz
  change (p : ℝ)⁻¹ • (τ • y - realGain b) = realGain z at eq
  have he := congrArg ((p : ℝ) • ·) eq
  rw [smul_inv_smul₀ hp'.ne'] at he
  refine ⟨y, z, hy, ?_⟩
  rw [sub_eq_iff_eq_add.mp he]
  funext i
  simp [realGain]

/-- A marking row nonzero modulo `p` detects a gain in the small box. -/
theorem marked_lift (r p : ℕ) (hp : 0 < p) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), Wide (sites T W univ 1) K →
      ∀ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) →
        ∃ (x : Fin N → ℝ) (v : Fin r → ℤ), (∀ i, 0 ≤ x i ∧ x i ≤ τ) ∧
          realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain v ∧
          ¬ ((p : ℤ) ∣ a ⬝ᵥ v) := by
  obtain ⟨K, hK, hit⟩ := residue_hit r p hp τ hτ
  refine ⟨K, hK, ?_⟩
  rintro N h T W wide a ⟨i, hi⟩
  obtain ⟨y, z, hy, eq⟩ := hit _ (sites_finite T W univ 1)
    ⟨_, zero_site T W univ 1⟩ wide (Pi.single i 1)
  obtain ⟨x, _, bx, xt, xw⟩ := convex_lift hy
  refine ⟨τ • x, (p : ℤ) • z + Pi.single i 1, fun j ↦ ?_, ?_, ?_, ?_⟩
  · exact ⟨mul_nonneg hτ.le (bx j).1, mul_le_of_le_one_right hτ.le (bx j).2⟩
  · rw [mulVec_smul, xt, smul_zero]
  · rw [mulVec_smul, xw, eq]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
    dvd_add_right (dvd_mul_right _ _)]
  exact hi

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # From large residue width to interior recovery -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

theorem interiorViaWidth :
    open Finset in
    Flatness → RobustWidth → InteriorRecovery := by
  intro flat width r d hr hd split
  obtain ⟨B,hB,give⟩ := split
  let Q := modulus r 1 B d
  have pos : 0 < Q :=
    Nat.mul_pos (by omega : 0 < 4 * (r+1)) (period_pos (by decide : 0 < 1) hB d)
  have dvd : B * B.factorial ∣ Q := by
    unfold Q modulus period
    simp only [one_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  obtain ⟨K,hK,hits⟩ := flatHits flat r Q pos _ (Hull.frac_pos d)
  obtain ⟨c,w⟩ := width r d Q hr hd pos K hK
  refine ⟨c,Q,pos,?_⟩
  intro N h T W st F robust x p onF margin ht hw
  have face : InFace T F d x := ⟨onF,margin,ht⟩
  have ht' := w T W st F robust ⟨x,face⟩
  have sp := give T W le_rfl st.tu st.full st.pivot st.bound
  have closed := gridInterpolation T W (by omega) hB hd sp st F
  have inside := Hull.inside st face sp hB dvd pos closed
    (hits _ (sites_finite T W F Q) ht')
  have eq : realGain ((Q : ℤ) • p) = realMatrix W *ᵥ x := by
    rw [hw]
    ext
    simp [realGain]
  obtain ⟨y,_,yb,yt,yw⟩ := closed p (eq.symm ▸ inside)
  exact ⟨y,yb,yt,yw⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Width forces a large fractional packing of marked circuits -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

/-- A finite-threshold form.
The zero vector is always a word, and the width test uses ordinary words. -/
theorem markedWidth :
    open Finset Matrix in
    ∀ r d p b : ℕ, p.Prime → d < p → ∃ K : ℝ, 0 < K ∧
      ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
        BoundedStack T W d → Wide (sites T W univ 1) K →
        ∀ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) → ¬ Packed (Marked T (a ᵥ* W) p) b := by
  intro r d p b hp hd
  let τ := 1 / (((b : ℝ) + 1) * d.factorial)
  obtain ⟨K,hK,lift⟩ := marked_lift r p hp.pos τ (by
    have := Nat.factorial_pos d
    unfold τ
    positivity)
  refine ⟨K,hK,?_⟩
  intro N h T W s wide a ha
  obtain ⟨x,v,box,ht,hw,mark⟩ := lift T W wide a ha
  exact marked_small s hp hd box ht hw mark

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Recovering the scaled target as a binary word

The joint pivot supplies the integral gain lattice required for
interpolation. With the corresponding modulus, the support bound
and one exchange place the target in the hull. Grid closure then
recovers a word with that gain and the specified support.
-/


/-!
# Restoring labels in a reserved group of arms

For a partial sumset `S`, adding the next choice set `A` includes a
translate of `S` for every element of `A`. If cardinality does not grow,
all these translates coincide. Their differences then stabilize the
new sumset, which permits each required label correction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset
open scoped Pointwise

variable {G ι : Type} [AddCommGroup G]

/-- Splitting the sum of a fixed lift and each private word into a pair
of lifts at the requested trace supplies the generation hypothesis.
Subtract the pair obtained for the zero private label. -/
theorem paired_labels {A P : Set G} {b : G} (zero : 0 ∈ P)
    (pairs : ∀ p ∈ P, ∃ u ∈ A, ∃ v ∈ A, u + v = b + p) :
    AddSubgroup.closure P ≤ AddSubgroup.closure {x | ∃ u ∈ A, ∃ v ∈ A, x = u - v} := by
  obtain ⟨u, hu, v, hv, ref⟩ := pairs 0 zero
  rw [add_zero] at ref
  apply (AddSubgroup.closure_le _).mpr
  intro p hp
  obtain ⟨s, hs, t, ht, eq⟩ := pairs p hp
  have diff : p = (s - u) + (t - v) := by
    rw [sub_add_sub_comm, eq, ref, add_comm, add_sub_cancel_right]
  rw [diff]
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨s, hs, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨t, ht, v, hv, rfl⟩)

variable [Fintype G] {D : AddSubgroup G}

private theorem fixed_sumset {A S : Set G}
    (gen : D ≤ AddSubgroup.closure {x | ∃ u ∈ A, ∃ v ∈ A, x = u - v})
    (small : (A + S).ncard ≤ S.ncard) : D ≤ AddAction.stabilizer G (A + S) := by
  have fill (u : G) (hu : u ∈ A) : u +ᵥ S = A + S := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · exact Set.vadd_set_subset_iff.mpr fun _ hs ↦ Set.add_mem_add hu hs
    rwa [Set.ncard_vadd_set]
  apply gen.trans
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨u, hu, v, hv, rfl⟩
  apply AddAction.mem_stabilizer_iff.mpr
  calc
    (u - v) +ᵥ (A + S) = (u - v) +ᵥ (v +ᵥ S) := by rw [fill v hv]
    _ = A + S := by rw [← add_vadd, sub_add_cancel, fill u hu]

private theorem reach_or_grow (A : ι → Set G) (a : ι → G) (ha : ∀ i, a i ∈ A i)
    (gen : ∀ i, D ≤ AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u - v})
    {d : G} (hd : d ∈ D) (s : Finset ι) :
    (∑ i ∈ s, a i) + d ∈ ∑ i ∈ s, A i ∨ s.card < (∑ i ∈ s, A i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    right
    rw [card_empty, sum_empty]
    change 0 < ({0} : Set G).ncard
    simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi]
    rcases ih with reach | grow
    · left
      rw [add_assoc]
      exact Set.add_mem_add (ha i) reach
    rcases lt_or_ge (∑ j ∈ s, A j).ncard (A i + ∑ j ∈ s, A j).ncard with more | small
    · exact Or.inr (lt_of_le_of_lt grow more)
    have stable := AddAction.mem_stabilizer_iff.mp (fixed_sumset (gen i) small hd)
    have ref := (Set.mem_finsetSum s A _).mpr ⟨a, fun {j} _ ↦ ha j, rfl⟩
    left
    rw [← stable]
    exact Set.mem_vadd_set.mpr ⟨_, Set.add_mem_add (ha i) ref, add_comm _ _⟩

theorem reservedLabels :
    ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
      (D : AddSubgroup G) (A : ι → Set G) (a : ι → G),
      (∀ i, a i ∈ A i) →
      (∀ i, D ≤ AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u - v}) →
      Fintype.card G ≤ Fintype.card ι →
      ∀ d ∈ D, ∃ f : ι → G, (∀ i, f i ∈ A i) ∧ ∑ i, f i = ∑ i, a i + d := by
  intro G ι _ _ _ D A a ha gen many d hd
  have bound : (∑ i, A i).ncard ≤ (univ : Finset ι).card := by
    rw [card_univ]
    exact (Set.ncard_le_card _).trans (by simpa using many)
  have reach := (reach_or_grow A a ha gen hd univ).resolve_right bound.not_gt
  obtain ⟨f, hf, eq⟩ := (Set.mem_fintype_sum A _).mp reach
  exact ⟨f, hf, eq⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Reading the total error of the selected quotas

Group the selected parts by their gains. Their quotas and the desired
multiplier are divisible by the same integer. The real signed errors
sum to exactly the difference between the desired and selected gains.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

namespace WordTotals

variable {m r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Fin m → ι) (v : ι → Fin r → ℤ)

theorem counts (A : Finset (Fin m)) :
    ∑ i ∈ A, v (g i) = ∑ t, ((A.filter (fun i ↦ g i = t)).card : ℤ) • v t := by
  rw [← sum_fiberwise A g]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul,← sum_const]
  exact sum_congr rfl fun i hi ↦ congrArg v (mem_filter.mp hi).2

theorem real_counts (A : Finset (Fin m)) :
    realGain (∑ i ∈ A, v (g i)) =
      ∑ t, ((A.filter (fun i ↦ g i = t)).card : ℝ) • realGain (v t) := by
  rw [counts g v]
  funext j
  simp only [realGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast]

theorem weighted (c : Fin m → ℝ) :
    ∑ i, c i • realGain (v (g i)) =
      ∑ t, (∑ i ∈ univ.filter (fun i ↦ g i = t), c i) • realGain (v t) := by
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_smul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

theorem remainder {L j : ℕ} (A : Finset (Fin m)) (p : Fin r → ℤ)
    (hj : L ∣ j) (ha : ∀ t, L ∣ (A.filter (fun i ↦ g i = t)).card) :
    ∃ w : Fin r → ℤ, (∑ i ∈ A, v (g i)) + (L : ℤ) • w = (j : ℤ) • p := by
  obtain ⟨u,rfl⟩ := hj
  choose d hd using ha
  refine ⟨(u : ℤ) • p - ∑ t, (d t : ℤ) • v t,?_⟩
  rw [counts g v,smul_sub,smul_sum]
  simp only [hd,Nat.cast_mul,mul_smul,add_sub_cancel]

end WordTotals

open WordTotals

theorem quota_reading {m r L j n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Fin m → ι) (v : ι → Fin r → ℤ) (a : ι → ℕ) (A : Finset (Fin m))
    (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ) (hn : 0 < n) (hj : L ∣ j)
    (ha : ∀ t, L ∣ a t) (ht : ∑ i, v (g i) = (n : ℤ) • p)
    (hc : ∀ t, (A.filter (fun i ↦ g i = t)).card = a t)
    (he : ∀ t, ∑ i ∈ univ.filter (fun i ↦ g i = t), b i * (s i : ℝ) =
      (j : ℝ) / n * ((univ.filter (fun i ↦ g i = t)).card : ℝ) - a t) :
    ∃ w : Fin r → ℤ,
      (∑ i ∈ A, v (g i)) + (L : ℤ) • w = (j : ℤ) • p ∧
      (∑ i, (b i * (s i : ℝ)) • realGain (v (g i))) = (L : ℝ) • realGain w := by
  obtain ⟨w,hw⟩ := remainder g v A p hj fun t ↦ (hc t).symm ▸ ha t
  refine ⟨w,hw,?_⟩
  have total : realGain (∑ i, v (g i)) = (n : ℝ) • realGain p := by
    rw [ht]
    funext i
    simp [realGain]
  have selected : realGain (∑ i ∈ A, v (g i)) + (L : ℝ) • realGain w = (j : ℝ) • realGain p := by
    have h := congrArg realGain hw
    convert h using 1 <;> funext i <;> simp [realGain]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [weighted g v (fun i ↦ b i * (s i : ℝ))]
  simp only [he,sub_smul,mul_smul,sum_sub_distrib,← smul_sum]
  rw [← real_counts g v univ,total,smul_smul,div_mul_cancel₀ _ hn']
  apply sub_eq_of_eq_add'
  simpa only [real_counts,hc] using selected.symm

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Replacing a small lift by an interior one on its support

The half-vertex construction chooses a new support and multiplies the
gain by k. Scaling it back down returns a lift on that same support.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r d k L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem realGain_scale (k : ℕ) (p : Fin r → ℤ) :
    realGain ((k : ℤ) • p) = (k : ℝ) • realGain p := by
  ext
  simp [realGain]

theorem BoundedStack.interior (s : BoundedStack T W d) (hk : 0 < k)
    (x : Fin N → ℝ) (p : Fin r → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (2 * (k : ℝ)))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain p) :
    ∃ (F : Finset (Fin N)) (y : Fin N → ℝ), On F y ∧
      (∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ y i ∧ y i ≤ 1 / 2) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = ((k * L : ℕ) : ℝ) • realGain p := by
  obtain ⟨F,y,_,hy,margin,eq⟩ := interior_of_box basicBox s.minors univ x _
    (fun i hi ↦ False.elim (hi (mem_univ i))) hk box (stacked_reading ht hw)
  refine ⟨F,y,hy,margin,split_reading ?_⟩
  rw [eq]
  funext i
  cases i <;> simp [mul_assoc]

theorem rescale {F : Finset (Fin N)} (hk : 0 < k)
    (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ x i ∧ x i ≤ 1 / 2)
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = ((k * L : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1 / (2 * (k : ℝ))) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = (L : ℝ) • realGain p := by
  have pos : 0 < (k : ℝ) := by positivity
  refine ⟨(k : ℝ)⁻¹ • x,fun i hi ↦ by simp [hx i hi],?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ F
    · refine ⟨mul_nonneg (by positivity) (le_trans (by positivity) (box i hi).1),?_⟩
      calc
        _ ≤ (k : ℝ)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (box i hi).2 (by positivity)
        _ = _ := by field_simp
    rw [Pi.smul_apply,hx i hi,smul_zero]
    exact ⟨le_rfl,by positivity⟩
  · rw [mulVec_smul,ht,smul_zero]
  rw [mulVec_smul,hw,Nat.cast_mul,mul_smul,inv_smul_smul₀ pos.ne']

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# The two cases in the small-lift induction

One modulus serves the thin-support theorem, the interior conclusion
and batching. On the robust support the interior point has a larger
gain. A conformal partial step returns to the requested gain.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

private theorem divisible_direction {L M r : ℕ} (div : L ∣ M) (p : Fin r → ℤ) :
    ∃ q : Fin r → ℤ, (L : ℤ) • q = (M : ℤ) • p ∧
      (L : ℝ) • realGain q = (M : ℝ) • realGain p := by
  obtain ⟨b,rfl⟩ := div
  exact ⟨(b : ℤ) • p,by rw [Nat.cast_mul,mul_smul],
    by rw [realGain_scale,Nat.cast_mul,mul_smul]⟩

theorem interiorStep :
    ∀ a d, SmallLift a (roundCap a d) → TUSplitting (a + 1) d →
      InteriorWords (a + 1) d → SmallLift (a + 1) d := by
  intro a d lower split interior
  obtain ⟨B,hB,hs⟩ := split
  obtain ⟨c,J,hJ,inside⟩ := interior
  obtain ⟨ε,L,hε,hL,thin⟩ := thinReduction a d c lower
  let M := B * B.factorial * (L * J)
  have hm : 0 < M := Nat.mul_pos (Nat.mul_pos hB (Nat.factorial_pos B)) (Nat.mul_pos hL hJ)
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / ε)
  let k := q + 2
  have hk : 2 ≤ k := by unfold k; omega
  have pos : 0 < k := by omega
  have small : 1 / (2 * (k : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hε).mp (hq.le.trans (by exact_mod_cast (by omega : q ≤ 2*k)))
  refine ⟨1 / (2 * (k : ℝ)),M,by positivity,hm,?_⟩
  intro N h r T W hr s x p box ht hw
  obtain ⟨F,y,hy,margin,yt,yw⟩ := s.interior pos x p box ht hw
  by_cases loss : ∃ S : Finset (Fin N), S.card ≤ c ∧ gainRank T W (F \ S) ≤ a
  · obtain ⟨S,hc,rank⟩ := loss
    obtain ⟨u,hu,bound,ut,uw⟩ := rescale pos y p hy margin yt yw
    have dvd : L ∣ M := dvd_mul_of_dvd_right (dvd_mul_right ..) _
    obtain ⟨v,ve,vr⟩ := divisible_direction dvd p
    obtain ⟨z,_,hz,zt,zw⟩ := thin T W s F S hc rank u v hu
      (fun i ↦ ⟨(bound i).1,(bound i).2.trans small⟩) ut (uw.trans vr.symm)
    exact ⟨z,hz,zt,zw.trans ve⟩
  push Not at loss
  have rr : r = a + 1 := by
    have hi := (loss ∅ (by simp)).trans_le (gainRank_le T W _)
    omega
  subst r
  have robust (S : Finset (Fin N)) (hc : S.card ≤ c) : gainRank T W (F \ S) = a + 1 :=
    le_antisymm (gainRank_le ..) (loss S hc)
  have dvd : J ∣ k * M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left ..) _) _
  obtain ⟨v,ve,vr⟩ := divisible_direction dvd p
  obtain ⟨z,hz,zt,zw⟩ := inside T W s F robust y v hy margin yt (yw.trans vr.symm)
  have big : B * B.factorial + M ≤ k * M := by
    have le : B * B.factorial ≤ M := Nat.le_mul_of_pos_right _ (Nat.mul_pos hL hJ)
    exact (Nat.add_le_add_right le M).trans ((two_mul M).ge.trans (Nat.mul_le_mul_right M hk))
  have parts := hs T W (le_refl _) s.tu s.full s.pivot s.bound
  obtain ⟨u,ut,uw,sub⟩ := parts.advance_multiple hB z p (k*M) M zt (zw.trans ve)
    (dvd_mul_of_dvd_left (dvd_mul_left ..) _) big
  exact ⟨u,fun i ↦ by have := hz i; have := sub i; omega,ut,uw⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Interior replacement and changing the modulus

The joint minor bound suffices to replace a lift by a point strictly
inside its new face. The replacement multiplies the gain by k.
-/


/-!
# Returning from the amplified gain in the wide case

Interior replacement multiplies the original gain by C times q.
Scaled recovery cancels C. The surviving factor q is at least two,
allowing a conformal cut from qM back to M.
-/


/-! # Pricing below an encoded equation space -/

