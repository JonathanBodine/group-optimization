import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Descent

/-! # Circuits detected by a proper subspace -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

/-- A nonzero rational dependency, considered up to scaling. -/
def atom (K : Submodule ℚ (ι → ℚ)) (x : ι → ℚ) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ ∀ y ∈ K, support y ⊆ support x → ∃ a : ℚ, y = a • x

/-- No nontrivial partition splits the dependency space. -/
def linked (K : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ X : Set ι, (∀ z ∈ K, X.indicator z ∈ K) → X = ∅ ∨ X = Set.univ

/-- Unit magnitude on each primitive circuit, stated without choosing its sign. -/
def uniform (K : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ x, atom K x → ∀ i j, x i ≠ 0 → x j ≠ 0 → |x i| = |x j|

abbrev Form (ι : Type) := (ι → ℚ) →ₗ[ℚ] ℚ

def channel (K : Submodule ℚ (ι → ℚ)) (f : Form ι) : Prop :=
  ∀ x, atom K x → ∀ i, x i ≠ 0 → f x = 0 ∨ |f x| = |x i|

def triangle (K : Submodule ℚ (ι → ℚ)) (f g : Form ι) : Prop :=
  channel K f ∧ channel K g ∧ channel K (f-g)

def inactive (K : Submodule ℚ (ι → ℚ)) (X : Set ι) : Submodule ℚ (ι → ℚ) where
  carrier := {x | x ∈ K ∧ X.indicator x ∈ K}
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    exact ⟨K.add_mem hx hy,by rw [Set.indicator_add']; exact K.add_mem px py⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx,px⟩
    exact ⟨K.smul_mem a hx,by convert K.smul_mem a px using 1; ext j; by_cases h : j ∈ X <;> simp [h]⟩

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Realizing every triangular direction by a private circuit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def active (K : Submodule ℚ (ι → ℚ)) (f : Form ι) := ∃ x ∈ K, f x ≠ 0

def named (i : Fin 3) : ℚ × ℚ := ![(1,0),(0,1),(1,1)] i

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Magnitudes of private circuits and one-row extensions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def observe (a : ι → ℤ) : Form ι where
  toFun x := (fun i ↦ (a i : ℚ)) ⬝ᵥ x
  map_add' := dotProduct_add _
  map_smul' _ _ := dotProduct_smul _ _ _

def append {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) : Matrix (Fin (r+1)) ι ℤ :=
  Matrix.of (Fin.cons a T)

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Uniform circuit magnitudes and a single slack coordinate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Matrix Function Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ}

/-- The section on the support is a line. A nonzero row of its TU
presentation gives a signed generator of this line. -/
private theorem uniform_of_cap {K : Submodule ℚ (ι → ℚ)} (cap : Cap.AtMost K 1) :
    uniform K := by
  intro x hx i j hi hj
  let S := support x
  have mem : restrictCoords ℚ S x ∈ sectionSpace K S := by
    refine mem_sectionSpace.mpr ⟨x,hx.1,?_,rfl⟩
    exact funext fun k ↦ not_not.mp k.property
  obtain ⟨m,B,_,pres,tu,_⟩ :=
    Saturation.exists_tu_presentation_of_atMost_one (cap.sectionSpace S)
  let R := (B.map (Int.castRingHom ℚ)).row
  have nonzero : ∃ u, R u ≠ 0 := by
    by_contra! h
    have vanishes : Cap.rowSpace B ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact h u
    rw [← pres.2] at mem
    have zero : restrictCoords ℚ S x = 0 := vanishes mem
    exact hi (congrFun zero ⟨i,hi⟩)
  obtain ⟨u,hu⟩ := nonzero
  have row : R u ∈ sectionSpace K S := pres.2 ▸ Submodule.subset_span (Set.mem_range_self u)
  obtain ⟨y,hy,off,eq⟩ := mem_sectionSpace.mp row
  obtain ⟨c,rfl⟩ := hx.2.2 y hy fun k hk ↦ by
    by_contra miss
    exact hk (congrFun off ⟨k,miss⟩)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hu (by simpa using eq.symm)
  have mag (k : S) : |c| * |x k| = 1 := by
    have e : c * x k = (B u k : ℚ) := congrFun eq k
    rw [← abs_mul,e]
    have ne := mul_ne_zero hc (show x k ≠ 0 from k.property)
    rw [e] at ne
    obtain ⟨s,hs⟩ := tu.apply u k
    rw [← hs] at ne ⊢
    cases s <;> norm_num
    norm_num at ne
  exact mul_left_cancel₀ (abs_ne_zero.mpr hc) ((mag ⟨i,hi⟩).trans (mag ⟨j,hj⟩).symm)

theorem uniformTU :
    open Finset Module in
    ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ),
      T.IsTotallyUnimodular → uniform (dual (Cap.rowSpace T)) := by
  intro ι _ r T tu
  exact uniform_of_cap (Cap.atMost_dual_iff.mpr (tu_lift tu).1)

private def slack (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) :
    Matrix (Fin (r+1)) (ι ⊕ Unit) ℤ :=
  ((append T a).fromCols 1).submatrix id (Sum.map id fun _ ↦ (0 : Fin (r+1)))

private theorem mem_slack (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) (z : ι ⊕ Unit → ℚ) :
    z ∈ dual (Cap.rowSpace (slack T a)) ↔
      z ∘ Sum.inl ∈ dual (Cap.rowSpace T) ∧ z (.inr ()) = -observe a (z ∘ Sum.inl) := by
  simp only [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  have first : ((slack T a).map (Int.castRingHom ℚ) *ᵥ z) 0 =
      observe a (z ∘ Sum.inl) + z (.inr ()) := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,slack,append,observe]
    rfl
  have other (i : Fin r) : ((slack T a).map (Int.castRingHom ℚ) *ᵥ z) i.succ =
      (T.map (Int.castRingHom ℚ) *ᵥ (z ∘ Sum.inl)) i := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,slack,append]
    rfl
  constructor
  · intro h
    rw [h,Pi.zero_apply] at first
    exact ⟨funext fun i ↦ (other i).symm.trans (congrFun h _),by linarith⟩
  rintro ⟨h,eq⟩
  funext i
  cases i using Fin.cases with
  | zero => rw [first,eq,add_neg_cancel,Pi.zero_apply]
  | succ i => rw [other,h,Pi.zero_apply,Pi.zero_apply]

/-- The slack is uniquely determined by the old coordinates, so lifting
an atom through the new equation preserves support minimality. -/
theorem channelTU :
    open Finset Module in
    ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ),
      (append T a).IsTotallyUnimodular → channel (dual (Cap.rowSpace T)) (observe a) := by
  intro ι _ r T a tu x hx i hi
  by_cases hz : observe a x = 0
  · exact .inl hz
  let z : ι ⊕ Unit → ℚ := Sum.elim x fun _ ↦ -observe a x
  have lifted : atom (dual (Cap.rowSpace (slack T a))) z := by
    refine ⟨(mem_slack T a z).mpr ⟨hx.1,rfl⟩,fun h ↦ hi (congrFun h (.inl i)),?_⟩
    intro w hw sub
    obtain ⟨mem,eq⟩ := (mem_slack T a w).mp hw
    obtain ⟨c,hc⟩ := hx.2.2 _ mem fun k hk ↦ sub (show Sum.inl k ∈ support w from hk)
    refine ⟨c,?_⟩
    funext k
    match k with
    | .inl j => exact congrFun hc j
    | .inr () =>
      rw [eq,hc,map_smul,← smul_neg]
      rfl
  have h : (slack T a).IsTotallyUnimodular := tu.fromCols_one.submatrix _ _
  have e := uniformTU _ h z lifted (.inr ()) (.inl i) (neg_ne_zero.mpr hz) hi
  exact .inr ((abs_neg _).symm.trans e)

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Rigidity of two signed triangular channels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def silent (K : Submodule ℚ (ι → ℚ)) (f g : Form ι) :=
  K ⊓ (LinearMap.ker f ⊓ LinearMap.ker g)

def sizeSq (f g : Form ι) (x : ι → ℚ) := f x ^ 2 + g x ^ 2 - f x * g x

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Two readings and the three columns of a triangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

variable {r : ℕ}
def twin (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) := append (append T b) a

def portColumns (r : ℕ) : Matrix (Fin (r+2)) (Fin 3) ℤ :=
  Matrix.of (Fin.cons ![1,0,1] (Fin.cons ![0,1,1] (fun _ : Fin r ↦ 0)))

def layout (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) :=
  (twin T a b).fromCols (portColumns r)

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Reading the three channels of a triangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Matrix Function Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ}

private theorem mem_append (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) (x : ι → ℚ) :
    x ∈ dual (Cap.rowSpace (append T a)) ↔
      x ∈ dual (Cap.rowSpace T) ∧ observe a x = 0 := by
  simp only [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  have top : ((append T a).map (Int.castRingHom ℚ) *ᵥ x) 0 = observe a x := rfl
  have rest (i : Fin r) : ((append T a).map (Int.castRingHom ℚ) *ᵥ x) i.succ =
      (T.map (Int.castRingHom ℚ) *ᵥ x) i := rfl
  constructor
  · intro h
    exact ⟨funext fun i ↦ (rest i).symm.trans (congrFun h _),top.symm.trans (congrFun h _)⟩
  rintro ⟨h,e⟩
  funext i
  cases i using Fin.cases with
  | zero => exact top.trans e
  | succ i => exact (rest i).trans (congrFun h i)

theorem readPair :
    open Finset Module in
    ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ),
      dual (Cap.rowSpace (twin T a b)) = silent (dual (Cap.rowSpace T)) (observe a) (observe b) := by
  intro ι _ r T a b
  ext x
  simp only [twin,mem_append,silent,Submodule.mem_inf,LinearMap.mem_ker]
  tauto

/-- Keep the first and third port columns. The two slack coordinates
are then forced to be the negative difference and the negative second reading. -/
private def two (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) :=
  twin (T.fromCols (0 : Matrix (Fin r) (Fin 2) ℤ))
    (Sum.elim a ![1,1]) (Sum.elim b ![0,1])

omit [Fintype ι] in
private theorem two_tu {T : Matrix (Fin r) ι ℤ} {a b : ι → ℤ}
    (tu : (layout T a b).IsTotallyUnimodular) : (two T a b).IsTotallyUnimodular := by
  have eq : two T a b = (layout T a b).submatrix id (Sum.map id ![0,2]) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j with
      | inl j => rfl
      | inr j => fin_cases j <;> rfl
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j with
        | inl j => rfl
        | inr j => fin_cases j <;> rfl
      | succ i => cases j <;> rfl
  rw [eq]
  exact tu.submatrix _ _

private theorem mem_two (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) (z : ι ⊕ Fin 2 → ℚ) :
    z ∈ dual (Cap.rowSpace (two T a b)) ↔
      z ∘ Sum.inl ∈ dual (Cap.rowSpace T) ∧
      z (.inr 0) = -(observe a - observe b) (z ∘ Sum.inl) ∧
      z (.inr 1) = -observe b (z ∘ Sum.inl) := by
  have base : z ∈ dual (Cap.rowSpace (T.fromCols (0 : Matrix (Fin r) (Fin 2) ℤ))) ↔
      z ∘ Sum.inl ∈ dual (Cap.rowSpace T) := by
    simp [Cap.dual_rowSpace,funext_iff,mulVec,dotProduct,Fintype.sum_sum_type]
  have left : observe (Sum.elim a ![1,1]) z =
      observe a (z ∘ Sum.inl) + (z (.inr 0) + z (.inr 1)) := by
    simp [observe,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  have right : observe (Sum.elim b ![0,1]) z =
      observe b (z ∘ Sum.inl) + z (.inr 1) := by
    simp [observe,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  rw [two,twin,mem_append,mem_append,base,left,right,LinearMap.sub_apply]
  constructor
  · rintro ⟨⟨h,e⟩,f⟩
    exact ⟨h,by linarith,by linarith⟩
  rintro ⟨h,e,f⟩
  exact ⟨⟨h,by linarith⟩,by linarith⟩

private theorem difference {T : Matrix (Fin r) ι ℤ} {a b : ι → ℤ}
    (tu : (layout T a b).IsTotallyUnimodular) :
    channel (dual (Cap.rowSpace T)) (observe a - observe b) := by
  intro x hx i hi
  by_cases hz : (observe a - observe b) x = 0
  · exact .inl hz
  let z : ι ⊕ Fin 2 → ℚ := Sum.elim x ![-(observe a - observe b) x,-observe b x]
  have lifted : atom (dual (Cap.rowSpace (two T a b))) z := by
    refine ⟨(mem_two T a b z).mpr ⟨hx.1,rfl,rfl⟩,fun h ↦ hi (congrFun h (.inl i)),?_⟩
    intro w hw sub
    obtain ⟨mem,e,f⟩ := (mem_two T a b w).mp hw
    obtain ⟨c,hc⟩ := hx.2.2 _ mem fun k hk ↦ sub (show Sum.inl k ∈ support w from hk)
    refine ⟨c,?_⟩
    funext k
    cases k with
    | inl j => exact congrFun hc j
    | inr j =>
      rw [hc,map_smul,← smul_neg] at e f
      fin_cases j
      · exact e
      · exact f
  have e := uniformTU _ (two_tu tu) z lifted (.inr 0) (.inl i) (neg_ne_zero.mpr hz) hi
  exact .inr ((abs_neg _).symm.trans e)

theorem readTriangle :
    open Finset Module in
    ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ),
      (layout T a b).IsTotallyUnimodular →
      triangle (dual (Cap.rowSpace T)) (observe a) (observe b) := by
  intro ι _ r T a b tu
  refine ⟨channelTU T a ?_,channelTU T b ?_,difference tu⟩
  · let f : Fin (r+1) → Fin (r+2) := Fin.cons 0 fun i ↦ i.succ.succ
    have h : append T a = (layout T a b).submatrix f Sum.inl := by
      ext i j
      cases i using Fin.cases <;> rfl
    rw [h]
    exact tu.submatrix _ _
  exact tu.submatrix Fin.succ Sum.inl

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Simultaneous column signs for two nested spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def flip (X : Set ι) (x : ι → ℚ) : ι → ℚ := fun i ↦ if i ∈ X then -x i else x i

def Matches (X : Set ι) (K L : Submodule ℚ (ι → ℚ)) := ∀ x, x ∈ K ↔ flip X x ∈ L

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Connectivity of the private chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

/-- A column basis whose private chart has no separating vertex partition. -/
def spans {p : ℕ} (T : Matrix (Fin p) ι ℤ) (J : Fin p → ι) :=
  ∀ S : Set ι, (∀ i j, T i j ≠ 0 → (J i ∈ S ↔ j ∈ S)) → S = ∅ ∨ S = Set.univ

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Indicator stability on private identity charts and signed copies -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Matrix Binary
open scoped Classical

private theorem indicator_dual {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)}
    {S : Set ι} (closed : ∀ z ∈ U, S.indicator z ∈ U) (x) (hx : x ∈ dual U) :
    S.indicator x ∈ dual U := by
  refine mem_dual.mpr fun z hz ↦ ?_
  rw [← mem_dual.mp hx _ (closed z hz)]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]

private theorem vanishes {ι : Type} {p : ℕ} {T : Matrix (Fin p) ι ℤ} {J : Fin p → ι}
    (pivot : T.submatrix id J = 1) {x : ι → ℚ} (mem : x ∈ Cap.rowSpace T)
    (zero : ∀ i, x (J i) = 0) : x = 0 := by
  rw [Cap.rowSpace_eq_range] at mem
  obtain ⟨c,rfl⟩ := mem
  have col (i j) : T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) pivot
  have eq : c = 0 := by
    funext j
    simpa [vecMul,dotProduct,col] using zero j
  rw [eq,map_zero]

theorem chartLinked :
    open Finset Module Function in
    ∀ {ι : Type} [Fintype ι] {p : ℕ} (T : Matrix (Fin p) ι ℤ) (J : Fin p → ι),
      T.submatrix id J = 1 → (linked (dual (Cap.rowSpace T)) ↔ spans T J) := by
  intro ι _ p T J pivot
  constructor
  · intro link S rule
    apply link
    rw [Cap.dual_rowSpace]
    intro x hx
    rw [LinearMap.mem_ker,mulVecLin_apply] at hx ⊢
    funext i
    by_cases hi : J i ∈ S
    · rw [← hx]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : T i j = 0
        · simp [h]
        rw [Set.indicator_of_mem ((rule i j h).mp hi)]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : T i j = 0
    · simp [h]
    rw [Set.indicator_of_notMem fun hj ↦ hi ((rule i j h).mpr hj),mul_zero]
  intro span S cut
  apply span S
  intro i j nz
  let x : ι → ℚ := fun k ↦ T i k
  have mem : x ∈ Cap.rowSpace T := Submodule.subset_span ⟨i,rfl⟩
  have onS : S.indicator x ∈ Cap.rowSpace T := by
    rw [← dual_dual (Cap.rowSpace T)] at mem ⊢
    exact indicator_dual cut _ mem
  have row (k) (ne : k ≠ i) : x (J k) = 0 := by
    have eq : T i (J k) = 0 := by
      simpa [Matrix.one_apply,ne.symm] using congrArg (fun M ↦ M i k) pivot
    simp [x,eq]
  have nonzero : x j ≠ 0 := Int.cast_ne_zero.mpr nz
  constructor
  · intro hi
    have eq : x - S.indicator x = 0 := by
      refine vanishes pivot ((Cap.rowSpace T).sub_mem mem onS) fun k ↦ ?_
      by_cases e : k = i
      · simp [e,hi]
      by_cases h : J k ∈ S <;> simp [h,row k e]
    by_contra hj
    exact nonzero (by simpa [hj] using congrFun eq j)
  intro hj
  by_contra hi
  have eq : S.indicator x = 0 := by
    refine vanishes pivot onS fun k ↦ ?_
    by_cases e : k = i
    · simp [e,hi]
    by_cases h : J k ∈ S <;> simp [h,row k e]
  exact nonzero (by simpa [hj] using congrFun eq j)

private theorem flip_invol {ι : Type} (X : Set ι) (x : ι → ℚ) : flip X (flip X x) = x := by
  funext j
  by_cases hj : j ∈ X <;> simp [flip,hj]

private theorem linked_of_match {ι : Type} [Fintype ι] {K R : Submodule ℚ (ι → ℚ)}
    {X : Set ι} (h : Matches X K R) (link : linked R) : linked K := by
  intro S cut
  apply link
  intro x hx
  have y := cut (flip X x) ((h _).mpr (by rwa [flip_invol]))
  have eq : flip X (S.indicator (flip X x)) = S.indicator x := by
    funext j
    by_cases a : j ∈ X <;> by_cases b : j ∈ S <;> simp [a,b,flip]
  exact eq ▸ (h _).mp y

theorem linkSigns :
    open Finset Module Function in
    ∀ {ι : Type} [Fintype ι] {K R : Submodule ℚ (ι → ℚ)} {X : Set ι},
      Matches X K R → (linked K ↔ linked R) := by
  intro ι _ K R X h
  refine ⟨linked_of_match (X := X) ?_,linked_of_match h⟩
  intro x
  rw [h,flip_invol]

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # Minimal supports outside a subspace -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Function
open scoped Classical

variable {ι : Type} [Fintype ι] {K H : Submodule ℚ (ι → ℚ)} {x y : ι → ℚ}

namespace DetectionProof

omit [Fintype ι] in
theorem supp {A : Set ι} (hx : support x ⊆ A) (hy : support y ⊆ A) (t : ℚ) :
    support (y - t • x) ⊆ A := by
  intro i hi
  by_contra ha
  have zx : x i = 0 := by_contra fun ne ↦ ha (hx ne)
  have zy : y i = 0 := by_contra fun ne ↦ ha (hy ne)
  exact hi (by simp [zx,zy])

omit [Fintype ι] in
/-- Wherever vanishing on one coordinate forces membership in H, all the
coordinate readings are proportional to the same nonzero reading modulo H. -/
theorem proportional {A J : Set ι} (ne : J.Nonempty)
    (hit : ∀ z ∈ K, support z ⊆ A → z ∉ H → J ⊆ support z)
    (hx : x ∈ K) (sx : support x ⊆ A) (out : x ∉ H)
    (hy : y ∈ K) (sy : support y ⊆ A) :
    ∃ t : ℚ, ∀ j ∈ J, y j = t * x j := by
  obtain ⟨i,hi⟩ := ne
  have elim (j) (hj : j ∈ J) : y - (y j / x j) • x ∈ H := by
    by_contra no
    have nz : x j ≠ 0 := hit x hx sx out hj
    exact hit _ (K.sub_mem hy (K.smul_mem _ hx)) (supp sx sy _) no hj
      (sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm)
  refine ⟨y i / x i,fun j hj ↦ ?_⟩
  have eq : y j / x j = y i / x i := by
    by_contra ne
    apply out
    apply (H.smul_mem_iff (sub_ne_zero.mpr ne)).mp
    rw [sub_smul]
    simpa only [sub_sub_sub_cancel_left] using H.sub_mem (elim i hi) (elim j hj)
  rw [← eq, div_mul_cancel₀ _ (show x j ≠ 0 from hit x hx sx out hj)]

theorem inside (hx : x ∈ K) (out : x ∉ H) :
    ∃ y, atom K y ∧ y ∉ H ∧ support y ⊆ support x := by
  let F : Set (Set ι) := {A | A ⊆ support x ∧ ∃ y ∈ K, y ∉ H ∧ support y = A}
  obtain ⟨A,⟨sub,y,hy,ny,rfl⟩,minA⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨support x,Set.Subset.rfl,x,hx,out,rfl⟩
  have nz : y ≠ 0 := fun e ↦ ny (e.symm ▸ H.zero_mem)
  have full (z) (hz : z ∈ K) (sz : support z ⊆ support y) (no : z ∉ H) :
      support y ⊆ support z :=
    (Set.eq_of_subset_of_ncard_le sz (minA _ ⟨sz.trans sub,z,hz,no,rfl⟩)).symm.subset
  refine ⟨y,⟨hy,nz,?_⟩,ny,sub⟩
  intro z hz sz
  have ne : (support y).Nonempty := Function.ne_iff.mp nz
  obtain ⟨t,ht⟩ := proportional ne full hy Set.Subset.rfl ny hz sz
  refine ⟨t,?_⟩
  funext i
  by_cases hi : i ∈ support y
  · exact ht i hi
  have zy : y i = 0 := by_contra fun h ↦ hi h
  have zz : z i = 0 := by_contra fun h ↦ hi (sz h)
  simp [zy,zz]

theorem of_atoms (h : ∀ x, atom K x → x ∈ H) : K ≤ H := by
  intro x hx
  by_contra no
  obtain ⟨y,hy,ny,_⟩ := inside hx no
  exact ny (h y hy)

end DetectionProof

theorem detect (h : H < K) : ∃ x, atom K x ∧ x ∉ H := by
  by_contra! no
  exact h.not_ge (DetectionProof.of_atoms no)

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # Propagation from atoms detected by a proper subspace -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Function
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {a b : ι → ℚ}

namespace DetectionProof

/-- For an outside atom with minimal support away from b, every outside
word on the union must use the entire part away from b. -/
private theorem full (ha : atom K a) (meet : (support a ∩ support b).Nonempty)
    (least : ∀ c, atom K c → c ∉ H → (support c ∩ support b).Nonempty →
      (support a \ support b).ncard ≤ (support c \ support b).ncard)
    (z) (hz : z ∈ K) (sz : support z ⊆ support a ∪ support b) (out : z ∉ H) :
    support a \ support b ⊆ support z := by
  obtain ⟨c,hc,nc,sc⟩ := inside hz out
  have sub := sc.trans sz
  have touch : (support c ∩ support b).Nonempty := by
    by_contra no
    have le : support c ⊆ support a := fun i hi ↦
      (sub hi).resolve_right fun hb ↦ no ⟨i,hi,hb⟩
    obtain ⟨t,rfl⟩ := ha.2.2 c hc.1 le
    have nt : t ≠ 0 := fun e ↦ hc.2.1 (by rw [e,zero_smul])
    obtain ⟨i,hi,hb⟩ := meet
    exact no ⟨i,mul_ne_zero nt hi,hb⟩
  have sub' : support c \ support b ⊆ support a \ support b :=
    fun _ h ↦ ⟨(sub h.1).resolve_right h.2,h.2⟩
  rw [← Set.eq_of_subset_of_ncard_le sub' (least c hc nc touch)]
  exact fun _ h ↦ sc h.1

private theorem propagate (known : ∀ x, atom K x → x ∉ H → x ∈ R)
    (hb : atom K b) (someMeet : ∃ x, atom K x ∧ x ∉ H ∧
        (support x ∩ support b).Nonempty) : b ∈ R := by
  by_cases old : b ∈ H
  swap
  · exact known b hb old
  let F : Set (Set ι) := {D | ∃ x, atom K x ∧ x ∉ H ∧ (support x ∩ support b).Nonempty ∧
    support x \ support b = D}
  have ne : F.Nonempty := by
    obtain ⟨x,hx,nx,h⟩ := someMeet
    exact ⟨_,x,hx,nx,h,rfl⟩
  obtain ⟨_,⟨a,ha,na,touch,rfl⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ne
  have all := full (H := H) ha touch fun c hc nc m ↦ least _ ⟨c,hc,nc,m,rfl⟩
  have outside : (support a \ support b).Nonempty := by
    by_contra no
    have le : support a ⊆ support b := fun i hi ↦ by_contra fun h ↦ no ⟨i,hi,h⟩
    obtain ⟨u,hu⟩ := hb.2.2 a ha.1 le
    exact na (hu.symm ▸ H.smul_mem u old)
  obtain ⟨i,ai,bi⟩ := touch
  let w := a - (a i / b i) • b
  have wk : w ∈ K := K.sub_mem ha.1 (K.smul_mem _ hb.1)
  have wn : w ∉ H := fun h ↦ na (by
    simpa only [w,sub_add_cancel] using H.add_mem h (H.smul_mem (a i / b i) old))
  have sw : support w ⊆ support a ∪ support b := supp Set.subset_union_right Set.subset_union_left _
  obtain ⟨c,hc,nc,sc⟩ := inside wk wn
  have ci : c i = 0 := by_contra fun h ↦ sc h
    (sub_eq_zero.mpr (div_mul_cancel₀ _ (show b i ≠ 0 from bi)).symm)
  obtain ⟨t,ht⟩ := proportional outside all hc.1 (sc.trans sw) nc ha.1 Set.subset_union_left
  have small : support (a - t • c) ⊆ support b := by
    intro j hj
    by_contra no
    have aj : j ∈ support a :=
      (supp (sc.trans sw) Set.subset_union_left t hj).resolve_right no
    exact hj (sub_eq_zero.mpr (ht j ⟨aj,no⟩))
  obtain ⟨u,hu⟩ := hb.2.2 _ (K.sub_mem ha.1 (K.smul_mem t hc.1)) small
  have nz : u ≠ 0 := by
    intro zero
    exact ai (by simpa [zero,ci] using congrFun hu i)
  apply (R.smul_mem_iff nz).mp
  rw [← hu]
  exact R.sub_mem (known a ha na) (R.smul_mem _ (known c hc nc))

end DetectionProof

open DetectionProof

theorem detection :
    open Finset Matrix Module in
    open Binary in
    ∀ {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)}, linked K → H < K →
      (∀ x, atom K x → x ∉ H → x ∈ R) → K ≤ R := by
  intro ι _ K H R conn lt known
  let X : Set ι := {i | ∃ a, atom K a ∧ a ∉ H ∧ i ∈ support a}
  have hit (b : ι → ℚ) (h : (support b ∩ X).Nonempty) :
      ∃ a, atom K a ∧ a ∉ H ∧ (support a ∩ support b).Nonempty := by
    obtain ⟨i,hi,a,ha,na,ia⟩ := h
    exact ⟨a,ha,na,i,ia,hi⟩
  have closed : K ≤ inactive K X := by
    apply of_atoms
    intro b hb
    by_cases yes : (support b ∩ X).Nonempty
    · refine propagate ?_ hb (hit b yes)
      intro a ha na
      refine ⟨ha.1,?_⟩
      have eq : X.indicator a = a := by
        funext i
        by_cases hi : i ∈ X
        · exact Set.indicator_of_mem hi _
        have hz : a i = 0 := by_contra fun ne ↦ hi ⟨a,ha,na,ne⟩
        rw [Set.indicator_of_notMem hi,hz]
      exact eq.symm ▸ ha.1
    refine ⟨hb.1,?_⟩
    have eq : X.indicator b = 0 := by
      funext i
      by_cases hi : i ∈ X
      · rw [Set.indicator_of_mem hi]
        exact by_contra fun ne ↦ yes ⟨i,ne,hi⟩
      exact Set.indicator_of_notMem hi _
    rw [eq]
    exact K.zero_mem
  rcases conn X (fun x hx ↦ (closed hx).2) with empty|all
  · obtain ⟨a,ha,na⟩ := detect lt
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha.2.1
    have mem : i ∈ X := ⟨a,ha,na,hi⟩
    exact absurd (empty ▸ mem) (Set.notMem_empty i)
  apply of_atoms
  intro b hb
  refine propagate known hb (hit b ?_)
  rw [all,Set.inter_univ]
  exact Function.ne_iff.mp hb.2.1

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # Splicing rational atoms at a cut of order one -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Function Module
open scoped Classical

variable {ι : Type} {K H : Submodule ℚ (ι → ℚ)} {X : Set ι} {x y z : ι → ℚ}

theorem cross (h : atom K x) (n : x ∉ inactive K X) :
    (∃ i ∈ X, x i ≠ 0) ∧ ∃ j ∉ X, x j ≠ 0 := by
  constructor
  · by_contra! zero
    have eq : X.indicator x = 0 := by
      funext i
      by_cases hi : i ∈ X
      · simp [hi,zero i hi]
      simp [hi]
    exact n ⟨h.1,eq.symm ▸ K.zero_mem⟩
  by_contra! zero
  have eq : X.indicator x = x := by
    funext i
    by_cases hi : i ∈ X
    · simp [hi]
    simp [hi,zero i hi]
  exact n ⟨h.1,by rw [eq]; exact h.1⟩

theorem normalize [Fintype ι] (h : H ≤ K) (d : finrank ℚ K = finrank ℚ H + 1)
    (m : x ∈ K) (n : x ∉ H) {z : ι → ℚ} (hz : z ∈ K) : ∃ a : ℚ, z - a • x ∈ H := by
  let P := H ⊔ Submodule.span ℚ {x}
  have inc : P ≤ K := sup_le h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m))
  have hit : x ∈ P := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have full : P = K := by
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [d]
    by_contra! small
    have eq : H = P := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    exact n (eq.symm ▸ hit)
  rw [← full] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨a,by rw [add_sub_cancel_right]; exact hu⟩

private theorem on_shore {a : ℚ} (atomX : atom K x) (outside : ∃ i ∉ X, x i ≠ 0)
    (mem : X.indicator (z - a • x) ∈ K) (sub : ∀ i ∈ X, z i ≠ 0 → x i ≠ 0) :
    ∀ i ∈ X, z i = a * x i := by
  have subset : support (X.indicator (z - a • x)) ⊆ support x := by
    intro i hi
    change X.indicator (z - a • x) i ≠ 0 at hi
    by_cases h : i ∈ X
    · intro zero
      have zero' : z i = 0 := not_not.mp fun ne ↦ sub i h ne zero
      exact hi (by simp [h,zero,zero'])
    exact (hi (by simp [h])).elim
  obtain ⟨b,eq⟩ := atomX.2.2 _ mem subset
  obtain ⟨j,hj,nz⟩ := outside
  have van : b * x j = 0 := by simpa [hj] using (congrFun eq j).symm
  have zero := (mul_eq_zero.mp van).resolve_right nz
  intro i hi
  exact sub_eq_zero.mp (by simpa [hi,zero] using congrFun eq i)

theorem splice :
    open Finset Matrix in
    open Binary in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι},
      finrank ℚ K = finrank ℚ (inactive K X) + 1 →
      ∀ x y, atom K x → atom K y → x ∉ inactive K X → x - y ∈ inactive K X →
        atom K (X.indicator x + Xᶜ.indicator y) := by
  intro ι _ K X d x y hx hy active agree
  have other : y ∉ inactive K X := by
    intro h
    exact active (by simpa using (inactive K X).add_mem agree h)
  obtain ⟨⟨i,hi,nz⟩,away⟩ := cross hx active
  have outside : ∃ i ∉ Xᶜ, y i ≠ 0 := by
    obtain ⟨j,hj,ne⟩ := (cross hy other).1
    exact ⟨j,by simpa using hj,ne⟩
  refine ⟨?_,?_,?_⟩
  · have eq : X.indicator x + Xᶜ.indicator y = X.indicator (x-y) + y := by
      funext j
      by_cases hj : j ∈ X <;> simp [hj]
    rw [eq]
    exact K.add_mem agree.2 hy.1
  · intro zero
    exact nz (by simpa [hi] using congrFun zero i)
  intro z hz sub
  obtain ⟨a,mem⟩ := normalize (K := K) (H := inactive K X) (fun _ h ↦ h.1) d hx.1 active hz
  have mem' : z - a • y ∈ inactive K X := by
    have sum := (inactive K X).add_mem mem ((inactive K X).smul_mem a agree)
    rwa [smul_sub,← add_sub_assoc,sub_add_cancel] at sum
  have right : Xᶜ.indicator (z - a • y) ∈ K := by
    have eq : Xᶜ.indicator (z - a • y) = (z - a • y) - X.indicator (z - a • y) := by
      funext j
      by_cases hj : j ∈ X <;> simp [hj]
    rw [eq]
    exact K.sub_mem mem'.1 mem'.2
  have left_eq := on_shore hx away mem.2 (fun j hj h ↦ by
    simpa [Function.mem_support,hj] using sub (show j ∈ support z from h))
  have right_eq := on_shore hy outside right (fun j hj h ↦ by
    simpa [Function.mem_support,show j ∉ X from hj] using sub (show j ∈ support z from h))
  refine ⟨a,?_⟩
  funext j
  by_cases hj : j ∈ X
  · simpa [hj] using left_eq j hj
  simpa [hj] using right_eq j hj

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # Varying one side of a normalized crossing circuit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

omit [Fintype ι] in
theorem atom.scale {x : ι → ℚ} (hx : atom K x) {a : ℚ} (ha : a ≠ 0) :
    atom K (a • x) := by
  refine ⟨K.smul_mem a hx.1,smul_ne_zero ha hx.2.1,?_⟩
  intro z hz sub
  obtain ⟨b,rfl⟩ := hx.2.2 z hz fun i hi h ↦ (sub hi) (by simp [show x i = 0 from h])
  exact ⟨b/a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩

def clip (S : Set ι) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun := S.indicator
  map_add' _ _ := Set.indicator_add' _ _ _
  map_smul' a x := by ext i; by_cases hi : i ∈ S <;> simp [hi]

theorem vary {x : ι → ℚ} (lk : linked K) (sub : H < K)
    (dim : finrank ℚ K = finrank ℚ H + 1) (ax : atom K x) (nx : x ∉ H)
    (bad : ¬ ∀ z ∈ H, X.indicator z ∈ R) :
    ∃ y, atom K y ∧ y - x ∈ H ∧ X.indicator (y-x) ∉ R := by
  by_contra! ok
  let A := H ⊓ R.comap (clip X)
  have cover : K ≤ A ⊔ Submodule.span ℚ {x} := by
    apply detection lk sub
    intro y ay ny
    obtain ⟨a,ha⟩ := normalize sub.le dim ax.1 nx ay.1
    have nz : a ≠ 0 := by rintro rfl; exact ny (by simpa using ha)
    have mem : a⁻¹ • y - x ∈ H := by
      simpa [smul_sub,inv_smul_smul₀ nz] using H.smul_mem a⁻¹ ha
    have c : a⁻¹ • y - x ∈ A := ⟨mem,ok _ (ay.scale (inv_ne_zero nz)) mem⟩
    have d : y - a • x ∈ A := by
      simpa [smul_sub,smul_inv_smul₀ nz] using A.smul_mem a c
    exact Submodule.mem_sup.mpr ⟨_,d,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
      sub_add_cancel _ _⟩
  apply bad
  intro z hz
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (cover (sub.le hz))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have m : c • x ∈ H := by rw [eq_sub_of_add_eq' e]; exact H.sub_mem hz hu.1
  have zero : c = 0 := by
    by_contra ne
    exact nx (by simpa [inv_smul_smul₀ ne] using H.smul_mem c⁻¹ m)
  rw [zero,zero_smul,add_zero] at e
  subst z
  exact hu.2

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # The three unoriented directions have the same quadratic norm -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

private theorem three {u v c : ℚ} (hu : u = 0 ∨ |u| = |c|)
    (hv : v = 0 ∨ |v| = |c|) (hd : u-v = 0 ∨ |u-v| = |c|) (ne : ¬ (u = 0 ∧ v = 0)) :
    u^2 + v^2 - u*v = c^2 := by
  simp only [abs_eq_abs] at hu hv hd
  rcases hu with h|h|h <;> rcases hv with k|k|k <;>
    first | (rw [h,k]; ring1) | (exfalso; apply ne; rcases hd with d|d|d <;> constructor <;> linarith)

theorem triangularNorm :
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      triangle K f g → ∀ x, atom K x → x ∉ silent K f g →
      ∀ i, x i ≠ 0 → sizeSq f g x = x i ^ 2 := by
  intro ι _ K f g tri x atx nz i hi
  exact three (tri.1 x atx i hi) (tri.2.1 x atx i hi) (tri.2.2 x atx i hi)
    (fun h ↦ nz ⟨atx.1,h⟩)

private theorem parallelogram {u v p q a : ℚ}
    (first : (u+p)^2 + (v+q)^2 - (u+p)*(v+q) = u^2 + v^2 - u*v)
    (second : (u+a*p)^2 + (v+a*q)^2 - (u+a*p)*(v+a*q) = u^2 + v^2 - u*v)
    (both : (u+p+a*p)^2 + (v+q+a*q)^2 - (u+p+a*p)*(v+q+a*q) = u^2 + v^2 - u*v)
    (ne : ¬ (p = 0 ∧ q = 0)) : a = 0 := by
  have eq : a * (p^2 + q^2 + (p-q)^2) = 0 := by linear_combination both - first - second
  exact (mul_eq_zero.mp eq).resolve_right fun h ↦ ne
    ⟨by nlinarith [sq_nonneg p,sq_nonneg q,sq_nonneg (p-q)],
     by nlinarith [sq_nonneg p,sq_nonneg q,sq_nonneg (p-q)]⟩

theorem rigid :
    ∀ {ι : Type} [Fintype ι] {K H : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      silent K f g ≤ H → H ≤ K → finrank ℚ H = finrank ℚ (silent K f g) + 1 →
      ∀ x p q, p ∈ H → q ∈ H →
        sizeSq f g (x+p) = sizeSq f g x → sizeSq f g (x+q) = sizeSq f g x →
        sizeSq f g (x+p+q) = sizeSq f g x →
        p ∈ silent K f g ∨ q ∈ silent K f g := by
  intro ι _ K H f g inc sub dim x p q hp hq first second both
  by_cases h : p ∈ silent K f g
  · exact Or.inl h
  right
  obtain ⟨a,ha⟩ := normalize inc dim hp h hq
  have fe : f q = a * f p := by simpa [sub_eq_zero] using
    (show f (q - a • p) = 0 from ha.2.1)
  have ge : g q = a * g p := by simpa [sub_eq_zero] using
    (show g (q - a • p) = 0 from ha.2.2)
  simp only [sizeSq,map_add,fe,ge] at first second both
  have z := parallelogram first second both (fun w ↦ h ⟨sub hp,w⟩)
  rw [z,zero_smul,sub_zero] at ha
  exact ha

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # All three directions occur on normalized atoms -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

theorem bothActive :
    open Finset Matrix Module Function in
    open Binary in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      linked K → active K f → active K g →
      ∃ x, atom K x ∧ f x ≠ 0 ∧ g x ≠ 0 := by
  rintro ι _ K f g lk ⟨u,hu,nu⟩ ⟨v,hv,nv⟩
  have lt : K ⊓ LinearMap.ker f < K :=
    lt_of_le_not_ge inf_le_left fun le ↦ nu (le hu).2
  by_contra! no
  have le : K ≤ LinearMap.ker g := by
    apply detection lk lt
    intro x hx out
    exact no x hx fun zero ↦ out ⟨hx.1,zero⟩
  exact nv (le hv)

private theorem agree {ι : Type} {K : Submodule ℚ (ι → ℚ)}
    {f g : Form ι} {x : ι → ℚ} (tri : triangle K f g) (hx : atom K x)
    (nf : f x ≠ 0) (ng : g x ≠ 0) : f x = g x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
  have a := (tri.1 x hx i hi).resolve_left nf
  have b := (tri.2.1 x hx i hi).resolve_left ng
  rcases abs_eq_abs.mp (a.trans b.symm) with eq | eq
  · exact eq
  rcases tri.2.2 x hx i hi with c | c
  · exact sub_eq_zero.mp c
  have d : |f x - g x| = |f x| := c.trans a.symm
  exfalso
  apply nf
  rcases abs_eq_abs.mp d with h | h <;> linarith

theorem directions :
    open Finset Matrix Module Function in
    open Binary in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      triangle K f g → ∀ x, atom K x → ∀ i, x i ≠ 0 →
      (f x = 0 ∧ g x = 0) ∨
        ∃ (j : Fin 3) (a : ℚ), |a| = |x i| ∧ (f x,g x) = a • named j := by
  intro ι _ K f g tri x hx i hi
  by_cases nf : f x = 0
  · by_cases ng : g x = 0
    · exact Or.inl ⟨nf,ng⟩
    exact Or.inr ⟨1,g x,(tri.2.1 x hx i hi).resolve_left ng,by simp [nf,named]⟩
  have hf := (tri.1 x hx i hi).resolve_left nf
  by_cases ng : g x = 0
  · exact Or.inr ⟨0,f x,hf,by simp [ng,named]⟩
  exact Or.inr ⟨2,f x,hf,by simp [named,agree tri hx nf ng]⟩

theorem attain :
    open Finset Matrix Module Function in
    open Binary in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {f g : Form ι},
      linked K → triangle K f g → active K f → active K g → active K (f-g) →
      ∀ j, ∃ x, atom K x ∧ (f x,g x) = named j := by
  intro ι _ K f g lk tri af ag ad j
  fin_cases j
  · obtain ⟨x,hx,nf,nd⟩ := bothActive lk af ad
    have z : g x = 0 := by_contra fun ng ↦ nd (sub_eq_zero.mpr (agree tri hx nf ng))
    exact ⟨_,hx.scale (inv_ne_zero nf),by simp [named,z,nf]⟩
  · obtain ⟨x,hx,ng,nd⟩ := bothActive lk ag ad
    have z : f x = 0 := by_contra fun nf ↦ nd (sub_eq_zero.mpr (agree tri hx nf ng))
    exact ⟨_,hx.scale (inv_ne_zero ng),by simp [named,z,ng]⟩
  obtain ⟨x,hx,nf,ng⟩ := bothActive lk af ag
  exact ⟨_,hx.scale (inv_ne_zero ng),by simp [named,agree tri hx nf ng,ng]⟩

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # Stability of the simultaneous kernel across a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Module Binary
open scoped Classical

theorem gap_two {ι : Type} [Fintype ι] (K : Submodule ℚ (ι → ℚ)) (f g : Form ι) :
    finrank ℚ K ≤ finrank ℚ (silent K f g) + 2 := by
  have eq := finrank_map_add_finrank_inf_ker K (f.prod g)
  have bound := (K.map (f.prod g)).finrank_le
  rw [finrank_prod,finrank_self] at bound
  rw [LinearMap.ker_prod] at eq
  unfold silent
  omega

theorem stableOf (h : (
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
      linked K → triangle K f g → silent K f g ≤ inactive K X →
      finrank ℚ K = finrank ℚ (inactive K X) + 1 →
      finrank ℚ (inactive K X) = finrank ℚ (silent K f g) + 1 →
      (∀ z ∈ inactive K X, X.indicator z ∈ silent K f g) ∨
      (∀ z ∈ inactive K X, Xᶜ.indicator z ∈ silent K f g))) :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
      linked K → triangle K f g → silent K f g ≤ inactive K X →
      inactive K X = K ∨ ∀ z ∈ silent K f g, X.indicator z ∈ silent K f g := by
  intro ι _ K X f g linkedK tri le
  have sub : inactive K X ≤ K := fun _ hz ↦ hz.1
  by_cases full : finrank ℚ K ≤ finrank ℚ (inactive K X)
  · exact .inl (Submodule.eq_of_le_of_finrank_le sub full)
  right
  intro z hz
  by_cases small : finrank ℚ (inactive K X) ≤ finrank ℚ (silent K f g)
  · have eq := Submodule.eq_of_le_of_finrank_le le small
    rw [eq]
    exact ⟨(le hz).2,by rw [Set.indicator_indicator,Set.inter_self]; exact (le hz).2⟩
  have bound := gap_two K f g
  rcases h linkedK tri le (by omega) (by omega) with left|right
  · exact left z (le hz)
  have eq : X.indicator z = z - Xᶜ.indicator z := by
    funext i
    by_cases hi : i ∈ X <;> simp [hi]
  rw [eq]
  exact (silent K f g).sub_mem hz (right z (le hz))

end GroupOptimization.DeltaModularIP.Shared.PortSign

/-! # A common choice of shore at a one-dimensional cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

private theorem square {f g : Form ι} (tri : triangle K f g)
    (le : silent K f g ≤ inactive K X) {x y : ι → ℚ}
    (ax : atom K x) (ay : atom K y) (nx : x ∉ inactive K X) (mem : y - x ∈ inactive K X)
    {i} (nz : x i ≠ 0) (same : y i = x i) : sizeSq f g y = sizeSq f g x := by
  have ny : y ∉ inactive K X := by
    intro h
    exact nx (by simpa using (inactive K X).sub_mem h mem)
  rw [triangularNorm tri y ay (fun h ↦ ny (le h)) i (same ▸ nz),
    triangularNorm tri x ax (fun h ↦ nx (le h)) i nz,same]

theorem oneShore :
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
      linked K → triangle K f g → silent K f g ≤ inactive K X →
      finrank ℚ K = finrank ℚ (inactive K X) + 1 →
      finrank ℚ (inactive K X) = finrank ℚ (silent K f g) + 1 →
      (∀ z ∈ inactive K X, X.indicator z ∈ silent K f g) ∨
      (∀ z ∈ inactive K X, Xᶜ.indicator z ∈ silent K f g) := by
  intro ι _ K X f g lk tri le dim gap
  have sub : inactive K X < K := by
    refine lt_of_le_of_ne (fun _ hz ↦ hz.1) fun e ↦ ?_
    rw [e] at dim
    omega
  obtain ⟨x,ax,nx⟩ := detect sub
  by_contra neither
  obtain ⟨y,ay,hy,left⟩ := vary lk sub dim ax nx (not_or.mp neither).1
  obtain ⟨z,az,hz,right⟩ := vary lk sub dim ax nx (not_or.mp neither).2
  let p := X.indicator (y-x)
  let q := Xᶜ.indicator (z-x)
  have hp : p ∈ inactive K X :=
    ⟨hy.2,by simpa only [p,Set.indicator_indicator,Set.inter_self] using hy.2⟩
  have hq : q ∈ inactive K X := by
    have eq : q = (z-x) - X.indicator (z-x) := by
      ext i
      by_cases h : i ∈ X <;> simp [q,h]
    exact ⟨by rw [eq]; exact K.sub_mem hz.1 hz.2,by simp [q,Set.indicator_indicator]; exact K.zero_mem⟩
  have ny : y ∉ inactive K X := by
    intro h
    exact nx (by simpa using (inactive K X).sub_mem h hy)
  have ap : atom K (x+p) := by
    convert splice dim y x ay ax ny hy using 1
    ext i
    by_cases h : i ∈ X <;> simp [p,h]
  have aq : atom K (x+q) := by
    convert splice dim x z ax az nx (by simpa using (inactive K X).neg_mem hz) using 1
    ext i
    by_cases h : i ∈ X <;> simp [q,h]
  have apq : atom K (x+p+q) := by
    have yz : y - z ∈ inactive K X := by
      simpa using (inactive K X).sub_mem hy hz
    convert splice dim y z ay az ny yz using 1
    ext i
    by_cases h : i ∈ X <;> simp [p,q,h]
  obtain ⟨⟨i,hi,nzi⟩,⟨j,hj,nzj⟩⟩ := cross ax nx
  have ep := square tri le ax ap nx (by simpa using hp) nzj (by simp [p,hj])
  have eq := square tri le ax aq nx (by simpa using hq) nzi (by simp [q,hi])
  have np : x+p ∉ inactive K X := by
    intro h
    exact nx (by simpa using (inactive K X).sub_mem h hp)
  obtain ⟨a,ha,nza⟩ := (cross ap np).1
  have epq := square tri le ap apq np (by simpa using hq) nza (by simp [q,ha])
  exact (rigid le sub.le gap x p q hp hq ep eq (epq.trans ep)).elim left right

theorem stablePair :
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
      linked K → triangle K f g → silent K f g ≤ inactive K X →
      inactive K X = K ∨ ∀ z ∈ silent K f g, X.indicator z ∈ silent K f g := stableOf oneShore

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Reconciling two choices of signs and passing to perpendiculars -/

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Binary
open scoped Classical

variable {ι : Type} {K R : Submodule ℚ (ι → ℚ)} {X : Set ι}

private theorem twice (X : Set ι) (x : ι → ℚ) :
    PortSign.flip X (PortSign.flip X x) = x := by
  funext i
  by_cases hi : i ∈ X <;> simp [PortSign.flip,hi]

private theorem preserves (h : ∀ x ∈ K, X.indicator x ∈ K) : Matches X K K := by
  have into (x) (hx : x ∈ K) : PortSign.flip X x ∈ K := by
    have eq : PortSign.flip X x = x - (2 : ℚ) • X.indicator x := by
      funext i
      by_cases hi : i ∈ X <;> simp [PortSign.flip,hi]
      ring
    rw [eq]
    exact K.sub_mem hx (K.smul_mem _ (h x hx))
  intro x
  refine ⟨into x,fun hx ↦ ?_⟩
  simpa only [twice] using into _ hx

theorem combineOf (s : (
    open Finset Matrix Module Function in
    ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι} {f g : Form ι},
      linked K → triangle K f g → silent K f g ≤ inactive K X →
      inactive K X = K ∨ ∀ z ∈ silent K f g, X.indicator z ∈ silent K f g)) :
    open Finset Matrix Module Function in
    ∀ {ι : Type} [Fintype ι] {K R U V : Submodule ℚ (ι → ℚ)}
      {f g : Form ι} {X Y : Set ι},
      linked K → triangle K f g → R = silent K f g → V ≤ U →
      Matches X K U → Matches Y R V →
      ∃ Z, Matches Z K U ∧ Matches Z R V := by
  intro ι _ K R U V f g X Y linkedK tri eq sub left right
  subst R
  let Z := (X \ Y) ∪ (Y \ X)
  have changeX (x : ι → ℚ) : PortSign.flip X (PortSign.flip Z x) = PortSign.flip Y x := by
    funext i
    by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;> simp [PortSign.flip,Z,a,b]
  have changeY (x : ι → ℚ) : PortSign.flip Y (PortSign.flip Z x) = PortSign.flip X x := by
    rw [← changeX,twice]
  have inc : silent K f g ≤ inactive K Z := by
    intro x hx
    have mem : PortSign.flip Z x ∈ K := by
      rw [left,changeX]
      exact sub ((right x).mp hx)
    refine ⟨hx.1,?_⟩
    have eq : Z.indicator x = (1/2 : ℚ) • (x - PortSign.flip Z x) := by
      funext i
      by_cases hi : i ∈ Z <;> simp [PortSign.flip,hi]
      ring
    rw [eq]
    exact K.smul_mem _ (K.sub_mem hx.1 mem)
  rcases s linkedK tri inc with all|stable
  · have keep : Matches Z K K := preserves fun x hx ↦
      (show x ∈ inactive K Z by rwa [all]).2
    refine ⟨Y,fun x ↦ ?_,right⟩
    exact (keep x).trans (by rw [left,changeX])
  refine ⟨X,left,fun x ↦ ?_⟩
  exact (preserves stable x).trans (by rw [right,changeY])

theorem dualMatch [Fintype ι] (h : Matches X K R) : Matches X (dual K) (dual R) := by
  have adj (x y : ι → ℚ) : x ⬝ᵥ PortSign.flip X y = PortSign.flip X x ⬝ᵥ y := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ X <;> simp [PortSign.flip,hi]
  intro y
  rw [mem_dual,mem_dual]
  constructor
  · intro hy x hx
    rw [adj]
    exact hy _ ((h _).mpr (by rwa [twice]))
  intro hy x hx
  simpa only [adj,twice] using hy _ ((h x).mp hx)

end GroupOptimization.DeltaModularIP.Shared.PortSign
