import GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport

/-! # Integral readers for the two coefficient rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

variable {L : Type} [Fintype L] {r t : ℕ}

structure Board (L : Type) (r : ℕ) where
  T : Matrix (Fin r) L ℤ
  a : L → ℤ
  b : L → ℤ
  x : L → ℤ
  y : L → ℤ

/-- Active channels can be read independently by integral kernel vectors.
An inactive channel has both row and reader zero. -/
structure Board.Valid (B : Board L r) : Prop where
  linked : linked (dual (Cap.rowSpace B.T))
  model : ∀ {t : ℕ} (u v : Fin t → ℚ), (B.a = 0 → u = 0) → (B.b = 0 → v = 0) →
    Given B.T B.a B.b u v
  kerX : B.T *ᵥ B.x = 0
  kerY : B.T *ᵥ B.y = 0
  apart : B.b ⬝ᵥ B.x = 0 ∧ B.a ⬝ᵥ B.y = 0
  left : (B.a = 0 ∧ B.x = 0) ∨ B.a ⬝ᵥ B.x = 1
  right : (B.b = 0 ∧ B.y = 0) ∨ B.b ⬝ᵥ B.y = 1

def express (K : Type) [CommRing K] (B : Board L r) (w : L → K) : L → K :=
  let s := w ⬝ᵥ (fun j ↦ (B.x j : K))
  let t := w ⬝ᵥ (fun j ↦ (B.y j : K))
  fun j ↦ s * (B.a j : K) + t * (B.b j : K)

def spanRows (K : Type) [CommRing K] (T : Matrix (Fin r) L ℤ) :=
  Submodule.span K (Set.range (T.map (Int.castRingHom K)).row)

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # Integral readers by a unimodular column basis -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortMinor PortSign GroupConstrainedIP.MinorBounds

theorem tuRightInverse {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]
    {T : Matrix R L ℤ} (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (T.map (Int.castRingHom ℚ)).row) :
    ∃ U : Matrix L R ℤ, T * U = 1 := by
  classical
  obtain ⟨I,hi⟩ := (independent_iff_square (T.map (Int.castRingHom ℚ))ᵀ).mp full
  rw [← transpose_submatrix,det_transpose] at hi
  change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0 at hi
  rw [← Int.cast_det,Int.cast_ne_zero] at hi
  have unit : IsUnit (T.submatrix id I).det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Int.natAbs_pos.mpr hi)
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu R id I
    rw [← hs]
    cases s <;> decide
  let N : Matrix L R ℤ := Matrix.of fun i j ↦ if i = I j then 1 else 0
  have eq : T * N = T.submatrix id I := by
    ext i j
    simp [N,Matrix.mul_apply]
  exact ⟨N * (T.submatrix id I)⁻¹,by rw [← Matrix.mul_assoc,eq,mul_nonsing_inv _ unit]⟩

theorem tuSurjective {L R : Type} [Fintype L] [Fintype R]
    {T : Matrix R L ℤ} (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (T.map (Int.castRingHom ℚ)).row) :
    Function.Surjective T.mulVec := by
  classical
  obtain ⟨U,eq⟩ := tuRightInverse tu full
  intro y
  exact ⟨U *ᵥ y,by rw [mulVec_mulVec,eq,one_mulVec]⟩

theorem reader :
    open Finset Module Function in
    open Binary Saturation in
    open scoped Classical in
    ∀ {L : Type} [Fintype L] {r t : ℕ} {T : Matrix (Fin r) L ℤ} {a b : L → ℤ} {u v : Fin t → ℚ},
      Given T a b u v → linked (dual (Cap.rowSpace T)) →
      ∃ x y, Board.Valid (⟨T,a,b,x,y⟩ : Board L r) := by
  intro L _ r t T a b u v h lk
  cases h with
  | none tu full =>
    refine ⟨0,0,lk,?_,mulVec_zero _,mulVec_zero _,⟨zero_dotProduct _,zero_dotProduct _⟩,
      .inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    intro t s w hs hw
    rw [hs rfl,hw rfl]
    exact .none tu full
  | edge a u tu full =>
    obtain ⟨x,hx⟩ := tuSurjective tu full (Fin.cons 1 (0 : Fin r → ℤ))
    refine ⟨x,0,lk,?_,funext fun i ↦ congrFun hx i.succ,mulVec_zero _,
      ⟨zero_dotProduct _,dotProduct_zero _⟩,.inr (congrFun hx 0),.inl ⟨rfl,rfl⟩⟩
    intro t s w _ hw
    rw [hw rfl]
    exact .edge a s tu full
  | pair a b u v tu full =>
    have twins : (twin T a b).IsTotallyUnimodular := tu.submatrix id Sum.inl
    obtain ⟨x,hx⟩ := tuSurjective twins full (Fin.cons 1 (Fin.cons 0 (0 : Fin r → ℤ)))
    obtain ⟨y,hy⟩ := tuSurjective twins full (Fin.cons 0 (Fin.cons 1 (0 : Fin r → ℤ)))
    exact ⟨x,y,lk,fun s w _ _ ↦ .pair a b s w tu full,
      funext fun i ↦ congrFun hx i.succ.succ,funext fun i ↦ congrFun hy i.succ.succ,
      ⟨congrFun hx (Fin.succ 0),congrFun hy 0⟩,.inr (congrFun hx 0),.inr (congrFun hy (Fin.succ 0))⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # Passing to a space of coefficients on the ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

abbrev Boards (E : I → Type) (p : I → ℕ) := ∀ i, Board (E i) (p i)
abbrev Ports (I Y : Type) := (I × Fin 3) ⊕ Y

variable (K : Type) [CommRing K] (D : Boards E p)

/-- The physical block must read only the first two coordinates. -/
def install : (Ports I Y → K) →ₗ[K] (Labels E Y → K) where
  toFun w := Sum.elim (fun j ↦
    w (.inl (j.1,0)) * ((D j.1).a j.2 : K) + w (.inl (j.1,1)) * ((D j.1).b j.2 : K))
    (w ∘ Sum.inr)
  map_add' x y := by ext (j|j) <;> simp ; ring
  map_smul' c x := by ext (j|j) <;> simp ; ring

def admissible (w : Ports I Y → K) : Prop :=
  ∀ i, (w (.inl (i,2)) = w (.inl (i,0)) + w (.inl (i,1))) ∧
    ((D i).a = 0 → w (.inl (i,0)) = 0) ∧
    ((D i).b = 0 → w (.inl (i,1)) = 0)

def allowed (U : Submodule K (Ports I Y → K)) : Prop :=
  ∀ w ∈ U, admissible K D w

def blockWord (z : Labels E Y → K) (i : I) : E i → K := fun j ↦ z (.inl ⟨i,j⟩)

def core : Submodule K (Labels E Y → K) where
  carrier := {z | (∀ y, z (.inr y) = 0) ∧ ∀ i, blockWord K z i ∈ spanRows K (D i).T}
  zero_mem' := ⟨fun _ ↦ rfl,fun _ ↦ Submodule.zero_mem _⟩
  add_mem' := by
    rintro z w ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun y ↦ by simp [a,c],fun i ↦ Submodule.add_mem _ (b i) (d i)⟩
  smul_mem' := by
    rintro r z ⟨a,b⟩
    exact ⟨fun y ↦ by simp [a],fun i ↦ Submodule.smul_mem _ r (b i)⟩

def rebuild (U : Submodule K (Ports I Y → K)) :=
  core K D ⊔ U.map (install K D)

def fits (L : Submodule K (Labels E Y → K)) :=
  core K D ≤ L ∧
    ∀ z ∈ L, ∀ i, blockWord K z i ∈ spanRows K (twin (D i).T (D i).a (D i).b)

variable [∀ i, Fintype (E i)]

def pull : (Labels E Y → K) →ₗ[K] (Ports I Y → K) where
  toFun z := Sum.elim (fun j ↦
    let x := blockWord K z j.1 ⬝ᵥ (fun k ↦ ((D j.1).x k : K))
    let y := blockWord K z j.1 ⬝ᵥ (fun k ↦ ((D j.1).y k : K))
    ![x,y,x+y] j.2) (z ∘ Sum.inr)
  map_add' x y := by
    ext (⟨i,j⟩|i)
    · have e : blockWord K (x+y) i = blockWord K x i + blockWord K y i := rfl
      fin_cases j <;> simp [e,add_dotProduct] ; ring
    · rfl
  map_smul' c x := by
    ext (⟨i,j⟩|i)
    · have e : blockWord K (c • x) i = c • blockWord K x i := rfl
      fin_cases j <;> simp [e,smul_dotProduct,mul_add]
    · rfl

def coefficients (L : Submodule K (Labels E Y → K)) := L.map (pull K D)

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # Extracting the two public coefficients over any field -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortSign

variable {K : Type} [Field K] {L : Type} [Fintype L] {r : ℕ} {B : Board L r}

private theorem cast_dot (x y : L → ℤ) :
    (fun j ↦ (x j : K)) ⬝ᵥ (fun j ↦ (y j : K)) = ((x ⬝ᵥ y : ℤ) : K) := by
  simp [dotProduct]

private theorem vanish {T : Matrix (Fin r) L ℤ} {z : L → ℤ} (hz : T *ᵥ z = 0)
    {w} (hw : w ∈ spanRows K T) : w ⬝ᵥ (fun j ↦ (z j : K)) = 0 := by
  let f : (L → K) →ₗ[K] K :=
    { toFun := fun x ↦ x ⬝ᵥ (fun j ↦ (z j : K))
      map_add' := fun _ _ ↦ add_dotProduct _ _ _
      map_smul' := fun _ _ ↦ smul_dotProduct _ _ _ }
  have le : spanRows K T ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (fun j ↦ (T i j : K)) ⬝ᵥ (fun j ↦ (z j : K)) = 0
    rw [cast_dot,show T i ⬝ᵥ z = 0 from congrFun hz i,Int.cast_zero]
  exact le hw

theorem private_zero (h : B.Valid) {w} (hw : w ∈ spanRows K B.T) :
    w ⬝ᵥ (fun j ↦ (B.x j : K)) = 0 ∧ w ⬝ᵥ (fun j ↦ (B.y j : K)) = 0 :=
  ⟨vanish h.kerX hw,vanish h.kerY hw⟩

theorem readBlock :
    open Finset Module Function in
    open Binary PortMinor Saturation in
    open scoped Classical in
    ∀ {K : Type} [Field K] {L : Type} [Fintype L] {r : ℕ} {B : Board L r},
      B.Valid → ∀ w ∈ spanRows K (twin B.T B.a B.b),
      w - express K B w ∈ spanRows K B.T := by
  intro K _ L _ r B h
  let f : (L → K) →ₗ[K] (L → K) :=
    { toFun := fun w ↦ w - express K B w
      map_add' := by
        intro x y
        funext j
        simp only [Pi.sub_apply,Pi.add_apply,express,add_dotProduct]
        ring
      map_smul' := by
        intro c x
        funext j
        simp only [Pi.sub_apply,Pi.smul_apply,express,smul_dotProduct,smul_eq_mul,
          RingHom.id_apply]
        ring }
  suffices spanRows K (twin B.T B.a B.b) ≤ (spanRows K B.T).comap f from
    fun _ hw ↦ this hw
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero =>
    let u := fun j ↦ (B.a j : K)
    change u - express K B u ∈ spanRows K B.T
    have eq : express K B u = u := by
      funext j
      rcases h.left with ⟨zero,_⟩ | one
      · simp [express,u,zero]
      simp [express,u,cast_dot,one,h.apart.2]
    rw [eq,sub_self]
    exact Submodule.zero_mem _
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      let v := fun j ↦ (B.b j : K)
      change v - express K B v ∈ spanRows K B.T
      have eq : express K B v = v := by
        funext j
        rcases h.right with ⟨zero,_⟩ | one
        · simp [express,v,zero]
        simp [express,v,cast_dot,one,h.apart.1]
      rw [eq,sub_self]
      exact Submodule.zero_mem _
    | succ i =>
      let w := (B.T.map (Int.castRingHom K)).row i
      have hw : w ∈ spanRows K B.T := Submodule.subset_span ⟨i,rfl⟩
      obtain ⟨x,y⟩ := private_zero h hw
      change w - express K B w ∈ spanRows K B.T
      have eq : express K B w = 0 := by funext j; simp [express,x,y]
      rwa [eq,sub_zero]

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # Integral lifts of port coefficients and reduction modulo two -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Matrix PortMinor Saturation

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {D : Boards E p}
    {K : Type} [CommRing K]

theorem installCast (K : Type) [CommRing K] (D : Boards E p) (w : Ports I Y → ℤ) :
    (fun j ↦ (install ℤ D w j : K)) = install K D (fun i ↦ (w i : K)) := by
  ext (j|j) <;> simp [install]

variable [∀ i, Fintype (E i)]

theorem pullCast (K : Type) [CommRing K] (D : Boards E p) (z : Labels E Y → ℤ) :
    (fun i ↦ (pull ℤ D z i : K)) = pull K D (fun j ↦ (z j : K)) := by
  ext (⟨i,j⟩|y)
  · fin_cases j <;> simp [pull,blockWord,dotProduct]
  rfl

private theorem readDot (D : Boards E p) (w : Ports I Y → K) (i : I) (x : E i → ℤ) :
    blockWord K (install K D w) i ⬝ᵥ (fun j ↦ (x j : K)) =
      w (.inl (i,0)) * (((D i).a ⬝ᵥ x : ℤ) : K) +
      w (.inl (i,1)) * (((D i).b ⬝ᵥ x : ℤ) : K) := by
  simp [blockWord,install,dotProduct,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- Reading an installed admissible word restores both independent
coefficients and the prescribed sum at the third port. -/
theorem restore (valid : ∀ i, (D i).Valid) {w : Ports I Y → K} (hw : admissible K D w) :
    pull K D (install K D w) = w := by
  funext j
  rcases j with ⟨i,j⟩ | y
  · have left : blockWord K (install K D w) i ⬝ᵥ (fun k ↦ ((D i).x k : K)) =
        w (.inl (i,0)) := by
      rw [readDot,(valid i).apart.1]
      rcases (valid i).left with ⟨zero,_⟩ | one
      · simp [(hw i).2.1 zero]
      simp [one]
    have right : blockWord K (install K D w) i ⬝ᵥ (fun k ↦ ((D i).y k : K)) =
        w (.inl (i,1)) := by
      rw [readDot,(valid i).apart.2]
      rcases (valid i).right with ⟨zero,_⟩ | one
      · simp [(hw i).2.2 zero]
      simp [one]
    fin_cases j <;> simp [pull,left,right,(hw i).1]
  rfl

theorem saturatedOf (rt : (
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {K : Type} [Field K] {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule K (Labels E Y → K), fits K D L →
        allowed K D (coefficients K D L) ∧ rebuild K D (coefficients K D L) = L)) :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule ℚ (Labels E Y → ℚ), fits ℚ D L →
      modTwo (coefficients ℚ D L) = coefficients (ZMod 2) D (modTwo L) := by
  intro I Y _ _ E _ p D valid L fit
  obtain ⟨ok,rebuild_eq⟩ := rt valid L fit
  apply le_antisymm
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_modTwo.mp hv
    have installed : (fun j ↦ (install ℤ D w j : ℚ)) ∈ L := by
      rw [installCast,← rebuild_eq]
      exact Submodule.mem_sup_right ⟨_,hw,rfl⟩
    have read : pull ℤ D (install ℤ D w) = w := by
      have eq := restore valid (ok _ hw)
      rw [← installCast,← pullCast] at eq
      exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun eq i)
    refine ⟨_,mem_modTwo.mpr ⟨install ℤ D w,installed,rfl⟩,?_⟩
    rw [← pullCast,read]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hz
  exact mem_modTwo.mpr ⟨pull ℤ D x,⟨_,hx,(pullCast ℚ D x).symm⟩,pullCast (ZMod 2) D x⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap

/-! # Reconstructing a fitted space from its port coefficients -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open PortMinor

variable {K : Type} [Field K] {I Y : Type} {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p}

theorem residual (valid : ∀ i, (D i).Valid) {L : Submodule K (Labels E Y → K)}
    (fit : fits K D L) {z} (hz : z ∈ L) :
    z - install K D (pull K D z) ∈ core K D := by
  refine ⟨fun y ↦ sub_self (z (.inr y)),fun i ↦ ?_⟩
  exact readBlock (valid i) _ (fit.2 z hz i)

private theorem pull_admissible (valid : ∀ i, (D i).Valid) (z : Labels E Y → K) :
    admissible K D (pull K D z) := by
  intro i
  refine ⟨rfl,?_,?_⟩
  · intro ha
    have hx : (D i).x = 0 := ((valid i).left.resolve_right (by simp [ha])).2
    simp [pull,hx]
  intro hb
  have hy : (D i).y = 0 := ((valid i).right.resolve_right (by simp [hb])).2
  simp [pull,hy]

theorem roundTrip :
    open Finset Matrix Module Function in
    open Binary PortSign Saturation in
    open scoped Classical in
    ∀ {K : Type} [Field K] {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
      ∀ L : Submodule K (Labels E Y → K), fits K D L →
        allowed K D (coefficients K D L) ∧ rebuild K D (coefficients K D L) = L := by
  intro K _ I Y _ _ E _ p D valid L fit
  constructor
  · rintro _ ⟨z,_,rfl⟩
    exact pull_admissible valid z
  apply le_antisymm
  · refine sup_le fit.1 ?_
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    simpa only [sub_sub_cancel] using L.sub_mem hz (fit.1 (residual valid fit hz))
  intro z hz
  exact Submodule.mem_sup.mpr ⟨_,residual valid fit hz,_,⟨_,⟨z,hz,rfl⟩,rfl⟩,sub_add_cancel _ _⟩

end GroupOptimization.DeltaModularIP.Shared.PortMap
