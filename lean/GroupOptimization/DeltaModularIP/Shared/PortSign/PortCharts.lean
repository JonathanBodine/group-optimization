import GroupOptimization.DeltaModularIP.Shared.BinaryCode.BinaryAffine
import GroupOptimization.DeltaModularIP.Shared.Gain.PanelRead
import GroupOptimization.DeltaModularIP.Shared.OddPivot.OddReduce
import GroupOptimization.DeltaModularIP.Shared.PortSign.PortRigidity
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignRegular
import GroupOptimization.DeltaModularIP.Shared.Splitting.Sum

/-! # Matching rational lifts at cap one on a common binary basis -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Matrix Module Saturation Cap Splitting
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ} {K L : Submodule ℚ (ι → ℚ)}
    {A B : Matrix (Fin r) ι ℤ} {J : Fin r → ι}

private theorem secondChart (cap : AtMost L 1) (dim : finrank ℚ L = r)
    (onto : Function.Surjective (fun x : modTwo L ↦ fun i ↦ x.val (J i))) :
    ∃ B : Matrix (Fin r) ι ℤ, B.IsTotallyUnimodular ∧ B.submatrix id J = 1 ∧
      ∀ i, (fun j ↦ (B i j : ℚ)) ∈ L := by
  have top : (modTwo L).map (LinearMap.funLeft (ZMod 2) (ZMod 2) J) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x.val,x.property,hx⟩
  have ex := exists_presentation L
  rw [dim] at ex
  obtain ⟨P,hP⟩ := ex
  have odd := (odd_normalized_iff_binary_basis hP J).mpr top
  have nz := (normalized_ne_zero_iff P J).mp (fun h ↦ odd (h.symm ▸ dvd_zero _))
  obtain ⟨M,tu,piv,rows⟩ := exists_rational_tu_chart hP cap nz
  obtain ⟨B,hB,rfl⟩ := integral_of_rational_tu tu
  refine ⟨B,hB,?_,rows⟩
  ext i j
  apply Int.cast_injective (α := ℚ)
  simpa [Matrix.one_apply] using congrArg (fun N ↦ N i j) piv

omit [Fintype ι] in
private theorem zero_iff (tu : A.IsTotallyUnimodular) (i : Fin r) (j : ι) :
    A i j = 0 ↔ (A i j : ZMod 2) = 0 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [← hs]
  cases s <;> decide

omit [Fintype ι] in
private theorem pattern (pres : Presents A K) (tu : A.IsTotallyUnimodular)
    (piv : A.submatrix id J = 1) (good : B.IsTotallyUnimodular)
    (piv' : B.submatrix id J = 1) (rows : ∀ i, (fun j ↦ (B i j : ℚ)) ∈ L)
    (same : modTwo K = modTwo L)
    (inj : Function.Injective (fun x : modTwo K ↦ fun i ↦ x.val (J i))) :
    ∀ i j, A i j = 0 ↔ B i j = 0 := by
  intro i j
  have ax : (fun k ↦ (A i k : ZMod 2)) ∈ modTwo K := by
    refine mem_modTwo.mpr ⟨A i,?_,rfl⟩
    rw [← pres.2]
    exact Submodule.subset_span ⟨i,rfl⟩
  have bx : (fun k ↦ (B i k : ZMod 2)) ∈ modTwo K := by
    rw [same]
    exact mem_modTwo.mpr ⟨B i,rows i,rfl⟩
  have eq := inj (a₁ := ⟨_,ax⟩) (a₂ := ⟨_,bx⟩) (funext fun k ↦
    congrArg (Int.cast : ℤ → ZMod 2) (congrArg (fun M ↦ M i k) (piv.trans piv'.symm)))
  rw [zero_iff tu,zero_iff good]
  exact iff_of_eq (congrArg (fun x : modTwo K ↦ x.val j = 0) eq)

private theorem transfer (pres : Presents A K) (rows : ∀ i, (fun j ↦ (B i j : ℚ)) ∈ L)
    (dim : finrank ℚ L = r) (s : Fin r → ℤˣ) (t : ι → ℤˣ)
    (sign : ∀ i j, B i j = (s i : ℤ) * A i j * (t j : ℤ)) :
    ∃ X, Matches X K L := by
  let X := {j | (t j : ℤ) = -1}
  let f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := flip X
      map_add' := by
        intro x y
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj,add_comm]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj] }
  have inj : Function.Injective f := by
    intro x y eq
    funext j
    have h : flip X x j = flip X y j := congrFun eq j
    by_cases hj : j ∈ X <;> simpa [flip,hj] using h
  have image : K.map f = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← pres.2,Cap.rowSpace,Submodule.map_span,← Set.range_comp]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (L.smul_mem_iff (Int.cast_ne_zero.mpr (s i).ne_zero : ((s i : ℤ) : ℚ) ≠ 0)).mp
      suffices ((s i : ℤ) : ℚ) • flip X (fun j ↦ (A i j : ℚ)) =
          (fun j ↦ (B i j : ℚ)) by
        exact this.symm ▸ rows i
      funext j
      rcases Int.isUnit_iff.mp (t j).isUnit with h|h
      · have hj : j ∉ X := by change ¬ (t j : ℤ) = -1; rw [h]; decide
        simp [sign,flip,hj,h]
      · have hj : j ∈ X := h
        simp [sign,flip,hj,h]
    rw [← (Submodule.equivMapOfInjective _ inj K).finrank_eq,pres.dim,dim]
  refine ⟨X,fun x ↦ ?_⟩
  rw [← image]
  exact ⟨fun hx ↦ ⟨x,hx,rfl⟩,fun ⟨y,hy,e⟩ ↦ (inj (show f y = f x from e)) ▸ hy⟩

theorem singleMatch :
    open Finset Function in
    open Binary in
    ∀ {ι : Type} [Fintype ι] (K L : Submodule ℚ (ι → ℚ)),
      Cap.rho K = 1 → Cap.rho L = 1 → Saturation.modTwo K = Saturation.modTwo L →
      ∃ X, Matches X K L := by
  intro ι _ K L one two same
  have cap := rho_le_iff.mp one.le
  obtain ⟨r,A,J,pres,tu,piv⟩ := exists_tu_presentation_of_atMost_one cap
  have basis : CoordinateBasis K J := ⟨A,pres,by simp [magnitude,piv]⟩
  have bij := (basis.bijective cap).2
  have dim : finrank ℚ L = r := by
    rw [← finrank_modTwo,← same,finrank_modTwo,pres.dim]
  have onto := bij.2
  rw [same] at onto
  obtain ⟨B,good,piv',rows⟩ := secondChart (rho_le_iff.mp two.le) dim onto
  have zeros := pattern pres tu piv good piv' rows same bij.1
  let e := Fintype.equivFin ι
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _
    (tu.submatrix id e.symm) (good.submatrix id e.symm) (fun i j ↦ zeros i (e.symm j))
  refine transfer pres rows dim s (t ∘ e) ?_
  intro i j
  simpa using sign i (e j)

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # A common signing for both spaces on each connected block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open Saturation Cap

theorem combine :
    ∀ {ι : Type} [Fintype ι] {K R U V : Submodule ℚ (ι → ℚ)}
      {f g : Form ι} {X Y : Set ι},
      linked K → triangle K f g → R = silent K f g → V ≤ U →
      Matches X K U → Matches Y R V →
      ∃ Z, Matches Z K U ∧ Matches Z R V := combineOf stablePair

theorem simultaneous :
    ∀ {ι : Type} [Fintype ι] {K R U V : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      Cap.rho K = 1 → Cap.rho R = 1 → Cap.rho U = 1 → Cap.rho V = 1 →
      Saturation.modTwo K = Saturation.modTwo U → Saturation.modTwo R = Saturation.modTwo V →
      linked K → triangle K f g → R = silent K f g → V ≤ U →
      ∃ Z, Matches Z K U ∧ Matches Z R V := by
  intro ι _ K R U V f g k r u v m n link tri s sub
  obtain ⟨X,hx⟩ := singleMatch _ _ k u m
  obtain ⟨Y,hy⟩ := singleMatch _ _ r v n
  exact combine link tri s sub hx hy

theorem rowPair :
    ∀ {ι : Type} [Fintype ι] {Q P Q' P' : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      Cap.rho Q = 1 → Cap.rho P = 1 → Cap.rho Q' = 1 → Cap.rho P' = 1 →
      Saturation.modTwo Q = Saturation.modTwo Q' → Saturation.modTwo P = Saturation.modTwo P' →
      linked (dual Q) → triangle (dual Q) f g → dual P = silent (dual Q) f g → Q' ≤ P' →
      ∃ Z, Matches Z Q Q' ∧ Matches Z P P' := by
  intro ι _ Q P Q' P' f g a b c d eq eq' link tri read sub
  obtain ⟨Z,u,v⟩ := simultaneous (f := f) (g := g)
    ((rho_dual Q).trans a) ((rho_dual P).trans b)
    ((rho_dual Q').trans c) ((rho_dual P').trans d)
    (by simp only [modTwo_dual,eq]) (by simp only [modTwo_dual,eq'])
    link tri read (dual_antitone sub)
  refine ⟨Z,?_,?_⟩
  · simpa using dualMatch u
  simpa using dualMatch v

/-- Allow redundant port rows and arbitrary finite physical labels. -/
theorem layoutMatch :
    ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ)
      (Q' P' : Submodule ℚ (ι → ℚ)),
      (layout T a b).IsTotallyUnimodular → linked (dual (Cap.rowSpace T)) →
      Cap.rho Q' = 1 → Cap.rho P' = 1 → Q' ≤ P' →
      Binary.rowSpace T = Saturation.modTwo Q' →
      Binary.rowSpace (twin T a b) = Saturation.modTwo P' →
      ∃ Z, Matches Z (Cap.rowSpace T) Q' ∧ Matches Z (Cap.rowSpace (twin T a b)) P' := by
  intro ι _ r T a b Q' P' tu link c d sub bin bin'
  have tt : T.IsTotallyUnimodular := tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl
  have ta : (twin T a b).IsTotallyUnimodular := tu.submatrix id Sum.inl
  have one {m : ℕ} {B : Matrix (Fin m) ι ℤ} (h : B.IsTotallyUnimodular) :
      rho (Cap.rowSpace B) = 1 :=
    le_antisymm (rho_le_iff.mpr (tu_lift h).1) (rho_pos _)
  exact rowPair (one tt) (one ta) c d ((tu_lift tt).2.trans bin) ((tu_lift ta).2.trans bin')
    link (readTriangle T a b tu) (readPair T a b) sub

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Recognizing a relative sign with common pivot columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP OddPivot

variable {n r : ℕ}

def tag (X : Set (Fin n)) (i : Fin n) : ZMod 2 := if i ∈ X then 1 else 0

def rules (I : Fin r → Fin n) (A B : Matrix (Fin r) (Fin n) ℚ) : SignTable.labels n :=
  fun a b t ↦ ∀ i, I i = a → B i b = if t = 0 then A i b else -A i b

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Recovering relative signs from normalized pivot rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix GroupConstrainedIP OddPivot
open scoped Classical

variable {n r : ℕ} {I : Fin r → Fin n} {A B : Matrix (Fin r) (Fin n) ℤ}

private def switched (X : Set (Fin n)) (I : Fin r → Fin n) (M : Matrix (Fin r) (Fin n) ℚ) :=
  Matrix.of fun i j ↦ if tag X (I i) + tag X j = 0 then M i j else -M i j

private theorem switched_row (X : Set (Fin n)) (I : Fin r → Fin n)
    (M : Matrix (Fin r) (Fin n) ℚ) (i : Fin r) :
    (switched X I M).row i =
      if I i ∈ X then -flip X (M.row i) else flip X (M.row i) := by
  funext j
  by_cases hi : I i ∈ X <;> by_cases hj : j ∈ X <;>
    simp [switched,tag,flip,hi,hj,show (1 : ZMod 2) + 1 = 0 by decide]

private theorem pivot (v : valid A I) : (chart A I).submatrix id I = 1 := by
  exact nonsing_inv_mul ((overQ A).submatrix id I) (isUnit_iff_ne_zero.mpr v)

private theorem switched_pivot (v : valid A I) (X : Set (Fin n)) :
    (switched X I (chart A I)).submatrix id I = 1 := by
  ext i j
  have entry : chart A I i (I j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) (pivot v)
  by_cases ij : i = j
  · subst j
    by_cases hi : I i ∈ X <;> simp [switched,entry,tag,hi,show (1 : ZMod 2) + 1 = 0 by decide]
  simp [switched,entry,ij]

private theorem chartSpan (v : valid A I) :
    Submodule.span ℚ (Set.range (chart A I).row) = Cap.rowSpace A := by
  have span := Gain.chart_span (overQ A) ((overQ A).submatrix id I) v one_ne_zero
  rw [one_smul] at span
  exact span

private theorem switched_eq (v : valid A I) {X : Set (Fin n)}
    (h : Matches X (Cap.rowSpace A) (Cap.rowSpace B)) :
    valid B I ∧ switched X I (chart A I) = chart B I := by
  let M := switched X I (chart A I)
  have rows (i) : M.row i ∈ Cap.rowSpace B := by
    have row : (chart A I).row i ∈ Cap.rowSpace A := by
      rw [← chartSpan v]
      exact Submodule.subset_span (Set.mem_range_self i)
    have mem := (h _).mp row
    unfold M
    rw [switched_row]
    split
    · exact (Cap.rowSpace B).neg_mem mem
    exact mem
  simp only [Cap.rowSpace_eq_range,LinearMap.mem_range,mulVecLin_apply,
    mulVec_transpose] at rows
  choose c hc using rows
  let C := Matrix.of c
  have eq : C * overQ B = M := Matrix.ext fun i j ↦ congrFun (hc i) j
  have idM : M.submatrix id I = 1 := switched_pivot v X
  have unit : C * (overQ B).submatrix id I = 1 := by
    rw [← eq] at idM
    exact idM
  have validB : valid B I := by
    have det := congrArg Matrix.det unit
    rw [det_mul,det_one] at det
    exact right_ne_zero_of_mul_eq_one det
  have inv : C = ((overQ B).submatrix id I)⁻¹ := by
    rw [← Matrix.one_mul ((overQ B).submatrix id I)⁻¹,← unit,Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr validB), Matrix.mul_one]
  exact ⟨validB,eq.symm.trans (by rw [inv]; rfl)⟩

private theorem map_rows (va : valid A I) (vb : valid B I) {X : Set (Fin n)}
    (eq : switched X I (chart A I) = chart B I) :
    ∀ x ∈ Cap.rowSpace A, flip X x ∈ Cap.rowSpace B := by
  let f : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := flip X
      map_add' := by
        intro x y
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj,add_comm]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj] }
  change Cap.rowSpace A ≤ (Cap.rowSpace B).comap f
  rw [← chartSpan va]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have good : (chart B I).row i ∈ Cap.rowSpace B := by
    rw [← chartSpan vb]
    exact Submodule.subset_span (Set.mem_range_self i)
  rw [← eq,switched_row] at good
  split at good
  · exact (Cap.rowSpace B).neg_mem_iff.mp good
  exact good

theorem charts :
    open Module Function in
    open Binary in
    open GroupSFM GroupSFM.Machine in
    ∀ {r n : ℕ} (A B : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n),
      valid A I → LinearIndependent ℚ (overQ B).row →
      (∃ X, Matches X (Cap.rowSpace A) (Cap.rowSpace B)) →
      valid B I ∧ ∀ X, Matches X (Cap.rowSpace A) (Cap.rowSpace B) ↔
        SignTable.Admits univ (rules I (chart A I) (chart B I)) (tag X) := by
  rintro r n A B I va _ ⟨Y,matched⟩
  have vb := (switched_eq va matched).1
  refine ⟨vb,fun X ↦ ⟨?_,?_⟩⟩
  · rintro h _ _ b _ _ i rfl
    rw [← (switched_eq va h).2]
    rfl
  intro ok
  have eq : switched X I (chart A I) = chart B I := by
    ext i j
    by_cases ne : I i = j
    · subst j
      exact congrArg (fun M ↦ M i i) ((switched_pivot va X).trans (pivot vb).symm)
    exact (ok _ (mem_univ _) _ (mem_univ _) ne i rfl).symm
  have back : switched X I (chart B I) = chart A I := by
    rw [← eq]
    ext i j
    simp only [switched,Matrix.of_apply]
    split <;> simp
  intro x
  refine ⟨map_rows va vb eq x, fun h ↦ ?_⟩
  have inv : flip X (flip X x) = x := by
    funext j
    by_cases hj : j ∈ X <;> simp [flip,hj]
  exact inv ▸ map_rows vb va back _ h

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Reading and solving two simultaneous tables of relative signs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset OddPivot GroupSFM GroupSFM.Machine SignTable
open scoped Classical

private theorem entryCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {I : ∀ i, Fin (r i) → Fin (n i)}
    {A B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
    {a b : ∀ i, Fin (n i)} (ids : SP E (fun i ↦ indices (I i)))
    (left : SP E (fun i ↦ matrix (A i))) (right : SP E (fun i ↦ matrix (B i)))
    (x : SP E (fun i ↦ .idx (a i).val)) (y : SP E (fun i ↦ .idx (b i).val)) (t : ZMod 2) :
    SP E (fun i ↦ .bit (decide (rules (I i) (A i) (B i) (a i) (b i) t))) := by
  refine (ids.len.all (R := fun i j ↦ I i j = a i →
    B i j (b i) = if t = 0 then A i j (b i) else -A i j (b i)) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have id := (ids.pull l).get (i := fun i ↦ i.2) j
  have test := id.eq (x.pull l)
  have u := ((left.pull l).get (i := fun i ↦ i.2) j).entry (y.pull l)
  have v := ((right.pull l).get (i := fun i ↦ i.2) j).entry (y.pull l)
  by_cases h : t = 0
  · exact (test.neg.disj (v.eqQ u)).iff fun _ ↦ by simp [h,Fin.ext_iff,or_iff_not_imp_left]
  exact (test.neg.disj (v.eqQ u.negQ)).iff fun _ ↦ by simp [h,Fin.ext_iff,or_iff_not_imp_left]

theorem ruleCode :
    open Matrix Module Function in
    open Binary in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {I : ∀ i, Fin (r i) → Fin (n i)}
      {A B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ indices (I i)) →
      SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
      SP E (fun i ↦ SignTable.results (rules (I i) (A i) (B i))) := by
  intro Ω E r n I A B dim ids left right
  refine dim.vec fun _ l x ↦ (dim.pull l).vec fun _ m y ↦ ?_
  have get := entryCode (a := fun i ↦ i.1.2) (b := fun i ↦ i.2)
    (ids.pull (m.trans l)) (left.pull (m.trans l)) (right.pull (m.trans l)) (x.pull m) y
  exact (get 0).both (get 1)

private def joint {n : ℕ} (T U : labels n) : labels n := fun a b t ↦ T a b t ∧ U a b t

private theorem joint_iff {n : ℕ} (T U : labels n) (x : Fin n → ZMod 2) :
    Admits univ (joint T U) x ↔ Admits univ T x ∧ Admits univ U x := by
  constructor
  · intro h
    exact ⟨fun a ha b hb ne ↦ (h a ha b hb ne).1,fun a ha b hb ne ↦ (h a ha b hb ne).2⟩
  rintro ⟨left,right⟩ a ha b hb ne
  exact ⟨left a ha b hb ne,right a ha b hb ne⟩

private theorem jointCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {T U : ∀ i, labels (n i)} (dim : SP E (fun i ↦ .idx (n i)))
    (left : SP E (fun i ↦ results (T i))) (right : SP E (fun i ↦ results (U i))) :
    SP E (fun i ↦ results (joint (T i) (U i))) := by
  refine dim.vec fun _ l j ↦ (dim.pull l).vec fun _ m k ↦ ?_
  have u := (((left.pull l).get (i := fun i ↦ i.2) j).pull m).get (i := fun i ↦ i.2) k
  have v := (((right.pull l).get (i := fun i ↦ i.2) j).pull m).get (i := fun i ↦ i.2) k
  apply Run.both
  · exact (u.fst.conj v.fst).iff fun _ ↦ Iff.rfl
  exact (u.snd.conj v.snd).iff fun _ ↦ Iff.rfl

theorem equationCode :
    open Matrix Module Function in
    open Binary in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {T U : ∀ i, SignTable.labels (n i)},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ SignTable.results (T i)) → SP E (fun i ↦ SignTable.results (U i)) →
      (∀ i, ∃ X, SignTable.Admits univ (T i) (tag X) ∧ SignTable.Admits univ (U i) (tag X)) →
      ∃ X : ∀ i, Set (Fin (n i)), SP E (fun i ↦ .mask (X i).toFinset) ∧
        ∀ i, SignTable.Admits univ (T i) (tag (X i)) ∧ SignTable.Admits univ (U i) (tag (X i)) := by
  intro Ω E n T U dim left right ex
  let both := fun i ↦ joint (T i) (U i)
  let x := fun i ↦ BinaryCode.solution (equations univ (both i))
  let X := fun i ↦ {a | x i a ≠ 0}
  have mask : SP E (fun i ↦ marks (univ : Finset (Fin (n i)))) :=
    dim.mask fun F _ _ ↦ (Run.yes F).congr fun _ ↦ by simp
  have data := equationsCode (T := both) mask (jointCode dim left right)
  have bits : SP E (fun i ↦ BinaryCode.vector (x i)) := BinaryCode.affineCode dim data
  refine ⟨X,?_,fun i ↦ ?_⟩
  · refine dim.mask fun _ l j ↦ ?_
    exact ((bits.pull l).get (i := fun i ↦ i.2) j).iff fun _ ↦ by simp [X]
  obtain ⟨Y,hY⟩ := ex i
  have valid := (joint_iff _ _ _).mpr hY
  have rule := equations_ok univ (both i) ⟨tag Y,valid⟩
  have eq : tag (X i) = x i := by
    funext a
    by_cases h : x i a = 0
    · simp [tag,X,h]
    have one : x i a = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h
    simp [tag,X,one]
  rw [eq,← joint_iff]
  exact (rule _).mpr (BinaryCode.affine _ ⟨tag Y,(rule _).mp valid⟩)

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Computing a common physical signing on the integer machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n r u v : ℕ}

def request (T : Matrix (Fin r) (Fin n) ℤ) (a b : Fin n → ℤ)
    (Q : Matrix (Fin u) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.integerMatrix T)
    (.pair (.integerVector a) (.pair (.integerVector b)
      (.pair (.integerMatrix Q) (.integerMatrix P))))))

end GroupOptimization.DeltaModularIP.Shared.PortSign

end
