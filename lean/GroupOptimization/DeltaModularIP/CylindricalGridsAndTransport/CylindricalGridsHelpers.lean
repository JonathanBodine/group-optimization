import GroupOptimization.DeltaModularIP.BinaryChartsAndBoundaryTests
import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.BoundaryTests
import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.DualGridHelpers
import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.UniformAlternativeOverBasesHelpers
import GroupOptimization.DeltaModularIP.Shared.Laminar.Converse

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

open private longVectors_aux_limit from GroupOptimization.DeltaModularIP.GraphicReadouts

section

open Shared Matrix

def transportOfTests_aux_rep (Q : System F n) (T : BinarySpace (F ⊕ Fin (n+1))) :=
  ∀ w a, Sum.elim w a ∈ T ↔ (w,a) ∈ Q

theorem transportOfTests_aux_solutions [Fintype F] (R : Matrix I F (ZMod 2))
    (H : Matrix I (Fin (n+1)) (ZMod 2)) :
    transportOfTests_aux_rep (equations R H) (BinaryCharts.solutions R H) := by
  intro w a
  change _ ↔ R *ᵥ w = H *ᵥ gaps n a
  rw [BinaryCharts.solutions,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.fromCols_mulVec_sumElim,← Matrix.mulVec_mulVec,BinaryCharts.gapIncidence,
    LinearMap.toMatrix'_mulVec,add_eq_zero_iff_eq_neg]
  rw [show -(H *ᵥ BinaryCharts.gapDifferences n a) = H *ᵥ BinaryCharts.gapDifferences n a
    from funext fun i ↦ CharTwo.neg_eq _]

private theorem transportOfTests_aux_expand (x : Bits (F ⊕ O)) :
    Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl

theorem transportOfTests_aux_vertex [Fintype F] {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) : Boundary.relation .vertex Q (dual T) := by
  intro x
  change (∀ z ∈ T, z ⬝ᵥ x = 0) ↔ ∀ z ∈ Q, (x ∘ Sum.inl) ⬝ᵥ z.1 = (x ∘ Sum.inr) ⬝ᵥ z.2
  have test (y a) : Sum.elim y a ⬝ᵥ x = 0 ↔
      (x ∘ Sum.inl) ⬝ᵥ y = (x ∘ Sum.inr) ⬝ᵥ a := by
    rw [dotProduct_comm]
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Function.comp_apply,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  constructor
  · rintro h ⟨y,a⟩ hz
    exact (test _ _).mp (h _ ((rep y a).mpr hz))
  intro h z hz
  rw [← transportOfTests_aux_expand z] at hz ⊢
  exact (test _ _).mpr (h _ ((rep _ _).mp hz))

theorem transportOfTests_aux_gap [Fintype F] {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) : Boundary.relation .gap Q (PairRepair.gaps T (gaps n)) := by
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y ∘ Sum.inr,(rep (y ∘ Sum.inl) _).mp ((transportOfTests_aux_expand y).symm ▸ hy),rfl⟩
  rintro ⟨a,ha,eq⟩
  refine ⟨_,(rep _ a).mpr ha,?_⟩
  funext i
  cases i with
  | inl j => rfl
  | inr j => exact congrFun eq.symm j

theorem transportOfTests_aux_error [Fintype F] {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    {kind : Boundary} (rel : kind.relation Q T) (b : ℕ) :
    error kind Q b ↔ Shared.PairRepair.repair T b := by
  constructor
  · rintro ⟨S,h,e⟩
    have : S = T := by ext x; exact (h x).trans (rel x).symm
    subst S
    exact e
  exact fun h ↦ ⟨_,rel,h⟩

end

section

open Shared

-- A physical minor first contracts the pinned coordinates and then
-- retains the surviving coordinates, leaving the output side intact.
private theorem transportOfTests_aux_retain {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) (Y X : Set F) (hd : Disjoint Y X) :
    let p := (Subtype.val : ↥(Yᶜ) → F)
    let q := fun i : X ↦ (⟨i.val,Set.disjoint_right.mp hd i.2⟩ : ↥(Yᶜ))
    transportOfTests_aux_rep (physicalMinor Q Y X) (Transport.retain q (Transport.contract p T)) := by
  intro p q w a
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,eq⟩
    obtain ⟨mem,zero⟩ := PairRepair.mem_cut.mp hz
    have out : z ∘ Sum.inr = a := funext fun j ↦ congrFun eq (.inr j)
    refine ⟨z ∘ Sum.inl,(rep _ _).mp ?_,?_,funext fun i ↦ (congrFun eq (.inl i)).symm⟩
    · rw [← out,transportOfTests_aux_expand]
      exact mem
    intro i hi
    exact zero _ ⟨i,fun ⟨k,e⟩ ↦ k.2 ((show i = k.val from e.symm) ▸ hi),rfl⟩
  rintro ⟨z,hz,zero,rfl⟩
  have cut : PairRepair.zeroOn (Sum.inl '' (Set.range p)ᶜ) (Sum.elim z a) := by
    rintro _ ⟨i,hi,rfl⟩
    exact zero i (by_contra fun hn ↦ hi ⟨⟨i,hn⟩,rfl⟩)
  refine ⟨_,⟨_,PairRepair.mem_cut.mpr ⟨(rep _ _).mpr hz,cut⟩,rfl⟩,?_⟩
  funext i
  cases i <;> rfl

theorem transportOfTests_aux_pins [Fintype F] {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) (kind : Boundary) (b : ℕ) : preservesPins kind Q b := by
  intro err Y X disj
  let p := (Subtype.val : ↥(Yᶜ) → F)
  let q := fun i : X ↦ (⟨i.val,Set.disjoint_right.mp disj i.2⟩ : ↥(Yᶜ))
  have inj : Injective q := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : ↥(Yᶜ) → F) h)
  have first := Transport.minorBounds p T (gaps n) b Subtype.val_injective
  have second := Transport.minorBounds q (Transport.contract p T) (gaps n) b inj
  have r := transportOfTests_aux_retain rep Y X disj
  cases kind with
  | vertex =>
    exact (transportOfTests_aux_error (transportOfTests_aux_vertex r) b).mpr
      (second.1 (first.1 ((transportOfTests_aux_error (transportOfTests_aux_vertex rep) b).mp err)).2).1
  | gap =>
    exact (transportOfTests_aux_error (transportOfTests_aux_gap r) b).mpr
      (second.2 (first.2 ((transportOfTests_aux_error (transportOfTests_aux_gap rep) b).mp err)).2).1

theorem transportOfTests_aux_series {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) {m : ℕ} (G : Graph U E)
    (o : Fin (n+1) → U) (i : Fin (m+1) → U) :
    transportOfTests_aux_rep (transport Q G o i)
      (Transport.series T (PairRepair.edgeSide G.head G.tail (Sum.elim o i) Set.univ)) := by
  intro w z
  rw [← transportOfTests_aux_expand w,Transport.seriesSpec]
  have entry (a : Bits U) (e : E) :
      PairRepair.edgeRead G.head G.tail (Sum.elim o i) Set.univ a (.inl e) =
        G.gradient (ZMod 2) a e := by
    simp [PairRepair.edgeRead,Graph.gradient,read,sub_eq_add_neg,CharTwo.neg_eq]
  constructor
  · rintro ⟨y,hy,a,eq⟩
    have same : a ∘ o = y := funext fun j ↦ congrFun eq (.inr (.inl j))
    refine ⟨a,?_,funext fun e ↦ ?_,funext fun j ↦ (congrFun eq (.inr (.inr j))).symm⟩
    · rw [same]
      exact (rep _ _).mp hy
    exact (congrFun eq (.inl e)).symm.trans (entry a e)
  rintro ⟨a,ha,g,rfl⟩
  refine ⟨a ∘ o,(rep _ _).mpr ha,a,?_⟩
  funext e
  rcases e with e|j|j
  · exact (entry a e).trans (congrFun g e).symm
  · rfl
  · rfl

end

section

open Shared Matrix

private theorem transportOfTests_aux_coords [Fintype I] [Fintype F]
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2))
    (Y : Bits F →ₗ[ZMod 2] Bits (Fin (n+1)))
    (fit : ∀ z, Y (z ᵥ* R) = z ᵥ* H) :
    Interpolation.Coordinates (BinaryCharts.solutions R H) (LinearMap.range R.vecMulLinear)
      Y (gaps n) (cyclicDiff n) := by
  refine ⟨(Interpolation.cyclicTranspose n).1,(CyclicTest.cyclicReading n).2.1,?_⟩
  ext x
  rw [(PairRepair.displaySpec _ _).2.2.2]
  have eq := Set.ext_iff.mp (gapAndVertexRelations R H).2 x
  change x ∈ dual (BinaryCharts.solutions R H) ↔ _
  rw [show x ∈ dual (BinaryCharts.solutions R H) ↔ _ from eq]
  simp only [Set.mem_range,mulVec_transpose,← vecMul_vecMul]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨z,rfl⟩,?_⟩
    change (z ᵥ* H) ᵥ* BinaryCharts.gapIncidence n = cyclicDiff n (Y (z ᵥ* R))
    rw [fit]
    rfl
  rintro ⟨⟨z,hz⟩,he⟩
  change z ᵥ* R = x ∘ Sum.inl at hz
  change x ∘ Sum.inr = cyclicDiff n (Y (x ∘ Sum.inl)) at he
  rw [← hz,fit] at he
  refine ⟨z,?_⟩
  funext i
  cases i with
  | inl i => exact congrFun hz i
  | inr j => exact congrFun he.symm j

theorem transportOfTests_aux_converse (b : ℕ) :
    ∃ c : ℕ, ∀ {F : Type} [Fintype F] {n : ℕ}
      (P : Matrix F (Fin (n+1)) (ZMod 2)),
      (error .vertex (equations (1 : Matrix F F (ZMod 2)) P) b → sparseDiff P.row c) ∧
      (error .gap (equations (1 : Matrix F F (ZMod 2)) P) b → lmdLE P.row Set.univ c) := by
  obtain ⟨c,h⟩ := Laminar.converse b
  refine ⟨c,?_⟩
  intro F _ n P
  let R := (1 : Matrix F F (ZMod 2))
  let W := LinearMap.range R.vecMulLinear
  let v : F → Bits F := fun i ↦ Pi.single i 1
  have all (x : Bits F) : x ∈ W := ⟨x,by simp [R]⟩
  have base : IsCoordinateBasis.Pointwise W Set.univ ∧
      ∀ i ∈ (Set.univ : Set F), unitAt W Set.univ i (v i) := by
    refine ⟨⟨fun x _ z ↦ funext fun i ↦ z i trivial,
      fun y ↦ ⟨y,all y,fun _ _ ↦ rfl⟩⟩,fun i _ ↦ ⟨all _,fun j _ ↦ ?_⟩⟩
    simp [v,Pi.single_apply]
  have coord := transportOfTests_aux_coords R P P.vecMulLinear (by intro z; simp [R])
  obtain ⟨vertex,gap⟩ := h _ _ _ _ _ coord
  have rep := transportOfTests_aux_solutions R P
  have eq : P.vecMulLinear ∘ v = P.row := by
    funext i
    simp [v,Matrix.row]
  constructor
  · intro err
    have cost : spdLE (cyclicDiff n ∘ (P.vecMulLinear ∘ v)) Set.univ c :=
      vertex ((transportOfTests_aux_error (transportOfTests_aux_vertex rep) b).mp err) _ base.1 v base
    rwa [eq] at cost
  intro err
  have cost : lmdLE (P.vecMulLinear ∘ v) Set.univ c :=
    gap ((transportOfTests_aux_error (transportOfTests_aux_gap rep) b).mp err) _ base.1 v base
  rwa [eq] at cost

end

section

open Shared Matrix

-- A coordinate basis of the row space gives an invertible column
-- submatrix, and its unit preimages are the normalized rows.
private theorem transportOfTests_aux_columns [Fintype I] [Fintype F]
    (R : Matrix I F (ZMod 2)) (ind : LinearIndependent (ZMod 2) R.row)
    (D : Set F) (chart : basis (LinearMap.range R.vecMulLinear) D) :
    ∃ b : I ↪ F, Set.range b = D ∧ IsUnit (R.submatrix id b).det := by
  have chart := (IsCoordinateBasis.pointwise_iff _ _).mpr chart
  let B := (read (ZMod 2) (Subtype.val : D → F)).comp R.vecMulLinear
  have inj : Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    have same := chart.1 _ (LinearMap.mem_range_self R.vecMulLinear z)
      (fun i hi ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩)
    exact (show Injective R.vecMulLinear from vecMul_injective_iff.mpr ind)
      (same.trans (map_zero _).symm)
  have onto : Surjective B := by
    intro y
    obtain ⟨_,⟨z,rfl⟩,eq⟩ := chart.2 (extend (Subtype.val : D → F) y 0)
    exact ⟨z,funext fun i ↦ (eq _ i.2).trans (Subtype.val_injective.extend_apply _ _ i)⟩
  have h := (LinearEquiv.ofBijective B ⟨inj,onto⟩).finrank_eq
  rw [finrank_pi,finrank_pi] at h
  let e : I ≃ D := Fintype.equivOfCardEq h
  let b : I ↪ F := ⟨fun i ↦ (e i).val,Subtype.val_injective.comp e.injective⟩
  refine ⟨b,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).2
    intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y same
  apply inj
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun same j

private theorem transportOfTests_aux_normal [Fintype I] [Fintype F] (R : Matrix I F (ZMod 2))
    (H : Matrix I (Fin (n+1)) (ZMod 2)) (Y : Bits F →ₗ[ZMod 2] Bits (Fin (n+1)))
    (fit : ∀ z, Y (z ᵥ* R) = z ᵥ* H)
    (b : I ↪ F) (inv : IsUnit (R.submatrix id b).det) (v : F → Bits F)
    (hv : units (LinearMap.range R.vecMulLinear) (Set.range b) v) (i : I) :
    Y (v (b i)) = ((R.submatrix id b)⁻¹ * H).row i := by
  let B := R.submatrix id b
  obtain ⟨⟨z,hz⟩,one⟩ := hv.2 (b i) (Set.mem_range_self i)
  have unit : z ᵥ* B = Pi.single i 1 := by
    funext j
    change (R.vecMulLinear z) (b j) = _
    rw [hz,one _ (Set.mem_range_self j),Pi.single_apply,b.injective.eq_iff]
  have eq : z = Pi.single i 1 ᵥ* B⁻¹ := by
    rw [← unit,vecMul_vecMul,Matrix.mul_nonsing_inv _ inv,vecMul_one]
  rw [← hz,Matrix.vecMulLinear_apply,fit,eq,vecMul_vecMul,single_one_vecMul]

private theorem transportOfTests_aux_alternative [Fintype I] [Fintype F] (R : Matrix I F (ZMod 2))
    (H : Matrix I (Fin (n+1)) (ZMod 2)) (Y : Bits F →ₗ[ZMod 2] Bits (Fin (n+1)))
    (fit : ∀ z, Y (z ᵥ* R) = z ᵥ* H) (ind : LinearIndependent (ZMod 2) R.row)
    (c : ℕ) (tests : testsAtBases R H c) :
    let W := LinearMap.range R.vecMulLinear
    ∀ D, basis W D → sparseOnUnits W ((cyclicDiff n).comp Y) D c ∨ laminarOnUnits W Y D c := by
  intro W D hd
  obtain ⟨b,rfl,inv⟩ := transportOfTests_aux_columns R ind D hd
  rcases tests b inv with sparse | forest
  · left
    intro v hv
    obtain ⟨V,rk,all⟩ := sparse
    refine ⟨V,rk,?_⟩
    rintro _ ⟨i,rfl⟩
    change ∃ z ∈ V, (support (cyclicDiff n (Y (v (b i))) - z)).ncard ≤ 2
    rw [transportOfTests_aux_normal R H Y fit b inv v hv]
    exact all i trivial
  right
  intro v hv
  obtain ⟨M,lam,small⟩ := forest
  let N := extend b M 0
  have get (i) : N (b i) = M i := b.injective.extend_apply M 0 i
  refine ⟨N,?_,(Submodule.finrank_mono ?_).trans small⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [get,get]
    exact lam i trivial j trivial
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  rw [Pi.sub_apply,Function.comp_apply,get,transportOfTests_aux_normal R H Y fit b inv v hv]
  exact Submodule.subset_span ⟨i,trivial,rfl⟩

end

section

open Shared Matrix

theorem transportOfTests_aux_translation [Fintype F] (R : Matrix I F (ZMod 2))
    (H : Matrix I (Fin (n+1)) (ZMod 2)) : PairRepair.translation (BinaryCharts.solutions R H) := by
  apply (transportOfTests_aux_solutions R H _ _).mpr
  change R *ᵥ 0 = H *ᵥ gaps n 1
  have eq : gaps n 1 = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
  rw [eq,mulVec_zero,mulVec_zero]

theorem transportOfTests_aux_forward :
    ∀ c : ℕ, ∃ b₂ : ℕ, ∀ {I F : Type} [Fintype I] [Fintype F] {n : ℕ}
       (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row → testsAtBases R H c →
       error .vertex (equations R H) b₂ ∨ error .gap (equations R H) b₂ := by
  intro c
  obtain ⟨φ,_,unif⟩ := uniformAlternativeOverBases_aux_all c
  obtain ⟨b₀,_,tests⟩ := boundaryTests.1
  let r := c+φ+1
  refine ⟨b₀ (3*r),?_⟩
  intro I F _ _ n R H ind alt
  obtain ⟨L,inv⟩ := R.vecMulLinear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Injective R.vecMulLinear from vecMul_injective_iff.mpr ind))
  let Y := H.vecMulLinear.comp L
  have fit (z) : Y (z ᵥ* R) = z ᵥ* H := by
    change H.vecMulLinear ((L.comp R.vecMulLinear) z) = _
    rw [inv]
    rfl
  have rows (i) : Y (R i) = H i := by
    simpa only [single_one_vecMul,Matrix.row] using fit (Pi.single i 1)
  have coord := transportOfTests_aux_coords R H Y fit
  have rep := transportOfTests_aux_solutions R H
  let T := BinaryCharts.solutions R H
  let W := LinearMap.range R.vecMulLinear
  let M := (cyclicDiff n).comp Y
  have uniform' : uniform W Y c φ := by
    unfold W
    rw [range_vecMulLinear]
    exact unif R H Y ind rows
  rcases uniform' (transportOfTests_aux_alternative R H Y fit ind c alt) with sparse|forest
  · left
    refine ⟨dual T,transportOfTests_aux_vertex rep,?_⟩
    have even : evenOutputs (dual T) := by
      intro x hx
      have h := Shared.Binary.mem_dual.mp hx _ (transportOfTests_aux_translation R H)
      simpa [dotProduct,Fintype.sum_sum_type] using h
    apply tests.2 _ _ even
    have eq : dual T = display W M := coord.2.2
    rw [eq] at even ⊢
    simp only [sparseOnUnits, units, basis, GraphicReadouts.CoordinateBasis,
      ← IsCoordinateBasis.pointwise_iff] at sparse
    have table := (boundaryTests_aux_tableCost (display W M) c).mpr
      ((Interpolation.chartTable W M c).mpr sparse)
    have bound := (tests.1 W M even).1 c table
    exact bound.trans (Nat.mul_le_mul_left 3 (by unfold r; omega))
  right
  refine ⟨PairRepair.gaps T (gaps n),transportOfTests_aux_gap rep,?_⟩
  have even : evenOutputs (PairRepair.gaps T (gaps n)) := by
    rintro _ ⟨x,_,rfl⟩
    exact (PairRepair.cycleLaws n).2.1 (x ∘ Sum.inr)
  apply tests.2 _ _ even
  apply (longVectors_aux_limit _ _).mpr
  apply PairRepair.boundPinned _ r
  intro S
  rw [Interpolation.gapPins _ _ _ _ _ coord S]
  simp only [laminarOnUnits, units, basis, GraphicReadouts.CoordinateBasis,
    ← IsCoordinateBasis.pointwise_iff] at forest
  exact Interpolation.forestPins W Y r forest Sᶜ

end

section

open Shared
open Shared.Relations (phys marks attainable)
open Shared.PairRepair (repair coeff)

-- Put both relations on the same physical ground set before matching.
private def transportOfTests_aux_pad (E : Type) : Bits (F ⊕ O) →ₗ[ZMod 2] Bits ((F ⊕ E) ⊕ O) :=
  LinearMap.pi (Sum.elim (Sum.elim (fun i ↦ LinearMap.proj (.inl i)) (fun _ ↦ 0))
    (fun j ↦ LinearMap.proj (.inr j)))

private theorem transportOfTests_aux_support (E : Type) (T : BinarySpace (F ⊕ O)) :
    Pair.Supported (PairRepair.domain (T.map (transportOfTests_aux_pad E)))
      (Set.range (Sum.inl : F → F ⊕ E)) := by
  rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩ (i|e) nz
  · exact ⟨i,rfl⟩
  · exact (nz rfl).elim

private theorem transportOfTests_aux_repair [Fintype F] [Fintype O]
    (E : Type) [Fintype E] (T : BinarySpace (F ⊕ O)) (b : ℕ) (err : repair T b) :
    repair (T.map (transportOfTests_aux_pad E)) b := by
  obtain ⟨R,even,gen,cost⟩ := err
  refine ⟨R.map (transportOfTests_aux_pad E),?_,?_,(Binary.distance_map_le _ _ _).trans cost⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact even _ hz
  intro D
  have eq : attainable (R.map (transportOfTests_aux_pad E)) D = attainable R (Sum.inl ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨_,hz,rfl⟩
      obtain ⟨⟨z,mem,rfl⟩,pin⟩ := PairRepair.mem_cut.mp hz
      refine ⟨z,PairRepair.mem_cut.mpr ⟨mem,?_⟩,rfl⟩
      rintro _ ⟨i,hi,rfl⟩
      exact pin _ ⟨.inl i,hi,rfl⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hz,pin⟩ := PairRepair.mem_cut.mp hz
    refine ⟨_,PairRepair.mem_cut.mpr ⟨⟨z,hz,rfl⟩,?_⟩,rfl⟩
    rintro _ ⟨i|e,hi,rfl⟩
    · exact pin _ ⟨i,hi,rfl⟩
    rfl
  rw [eq]
  exact gen _

private theorem transportOfTests_aux_coeff [Fintype F] [Fintype O] (E : Type) [Fintype E]
    (T : BinarySpace (F ⊕ O)) :
    coeff (T.map (transportOfTests_aux_pad E)) (Set.range Sum.inl) = (dual T).map (transportOfTests_aux_pad E) := by
  have dot (x y : Bits (F ⊕ O)) :
      transportOfTests_aux_pad E x ⬝ᵥ transportOfTests_aux_pad E y = x ⬝ᵥ y := by
    simp [transportOfTests_aux_pad,dotProduct,Fintype.sum_sum_type]
  ext z
  rw [PairRepair.coeff,PairRepair.mem_cut]
  constructor
  · rintro ⟨hz,pin⟩
    let w := z ∘ Sum.map (Sum.inl : F → F ⊕ E) (id : O → O)
    have eq : transportOfTests_aux_pad E w = z := by
      funext i
      rcases i with (i|e)|j
      · rfl
      · exact (pin _ ⟨.inr e,by simp,rfl⟩).symm
      · rfl
    refine ⟨w,?_,eq⟩
    intro y hy
    rw [← eq] at hz
    exact (dot y w).symm.trans (hz _ ⟨_,hy,rfl⟩)
  rintro ⟨w,hw,rfl⟩
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    exact (dot y w).trans (hw _ hy)
  rintro _ ⟨i|e,h,rfl⟩
  · exact (h ⟨i,rfl⟩).elim
  · rfl

private theorem transportOfTests_aux_gap_pad (E : Type) (T : BinarySpace (F ⊕ Fin (n+1))) :
    PairRepair.gaps (T.map (transportOfTests_aux_pad E)) (gaps n) =
      (PairRepair.gaps T (gaps n)).map (transportOfTests_aux_pad E) := by
  unfold PairRepair.gaps
  rw [← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x i
  rcases i with (i|e)|j <;> rfl

private theorem transportOfTests_aux_swap [Fintype F] [Fintype E] {V : BinarySpace (F ⊕ E)} {b : ℕ}
    (h : ∃ W, Pair.Join W (Set.range Sum.inl)ᶜ ∧ Binary.distance V W ≤ b) :
    nearAmalgam V (Set.range Sum.inl) b := by
  obtain ⟨W,⟨Θ,fin,A,B,f,g,left,right,pair,other,eq⟩,cost⟩ := h
  rw [compl_compl] at right
  refine ⟨W,⟨Θ,fin,B,A,g,f,right,left,other,pair,?_⟩,cost⟩
  intro z
  rw [eq]
  constructor
  · rintro ⟨x,hx,y,hy,rfl,e⟩
    exact ⟨y,hy,x,hx,add_comm _ _,e.symm⟩
  rintro ⟨y,hy,x,hx,rfl,e⟩
  exact ⟨x,hx,y,hy,add_comm _ _,e.symm⟩

end

section

open Shared
open Shared.Relations (phys marks)

private theorem transportOfTests_aux_match {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) (G : Graph U E) (v : Fin (n+1) → U)
    (V : BinarySpace (F ⊕ E)) (fill : fillDisk Q G v V) :
    let a := Sum.elim (fun _ : F ↦ v 0) G.head
    let b := Sum.elim (fun _ : F ↦ v 0) G.tail
    V = PairRepair.matching (PairRepair.edgeSide a b v (Set.range Sum.inl)ᶜ)
      (T.map (transportOfTests_aux_pad E)) := by
  intro a b
  let S : Set (F ⊕ E) := (Set.range Sum.inl)ᶜ
  let edge := PairRepair.edgeRead a b v S
  have left (x : Bits U) (i : F) : edge x (.inl (.inl i)) = 0 := by
    simp [edge,PairRepair.edgeRead,S]
  have right (x : Bits U) (i : E) :
      edge x (.inl (.inr i)) = G.gradient (ZMod 2) x i := by
    simp [edge,PairRepair.edgeRead,S,a,b,Graph.gradient,read,sub_eq_add_neg,CharTwo.neg_eq]
  ext z
  rw [fill,PairRepair.matchSpec]
  constructor
  · rintro ⟨x,hx,g⟩
    refine ⟨_,⟨x,rfl⟩,_,⟨_,(rep _ _).mpr hx,rfl⟩,rfl,?_⟩
    funext i
    cases i with
    | inl i =>
      change z (.inl i) = edge x (.inl (.inl i)) + z (.inl i)
      rw [left,zero_add]
    | inr i =>
      change z (.inr i) = edge x (.inl (.inr i)) + 0
      rw [right,add_zero]
      exact congrFun g i
  rintro ⟨_,⟨x,rfl⟩,_,⟨y,hy,rfl⟩,out,rfl⟩
  refine ⟨x,(rep _ _).mp ?_,?_⟩
  · apply (show ∀ w : Bits (F ⊕ Fin (n+1)), w = y → w ∈ T from fun _ h ↦ h.symm ▸ hy)
    funext i
    cases i with
    | inl i =>
      change edge x (.inl (.inl i)) + y (.inl i) = y (.inl i)
      rw [left,zero_add]
    | inr i => exact congrFun out i
  funext i
  change edge x (.inl (.inr i)) + 0 = _
  rw [right,add_zero]

theorem transportOfTests_aux_fill [Fintype F] [Fintype E] [Fintype U]
    {Q : System F n} {T : BinarySpace (F ⊕ Fin (n+1))}
    (rep : transportOfTests_aux_rep Q T) (G : Graph U E) (v : Fin (n+1) → U)
    (V : BinarySpace (F ⊕ E)) (fill : fillDisk Q G v V) (k : ℕ) :
    let a := Sum.elim (fun _ : F ↦ v 0) G.head
    let b := Sum.elim (fun _ : F ↦ v 0) G.tail
    (PairRepair.DiskOrder a b (Set.range Sum.inl)ᶜ v →
      error .gap Q k → nearAmalgam V (Set.range Sum.inl) k) ∧
    (error .vertex Q k → nearAmalgam (dual V) (Set.range Sum.inl) k) := by
  intro a b
  let S : Set (F ⊕ E) := (Set.range Sum.inl)ᶜ
  let R := T.map (transportOfTests_aux_pad E)
  have supp : Pair.Supported (PairRepair.domain R) Sᶜ := by
    rw [show Sᶜ = Set.range Sum.inl from compl_compl _]
    exact transportOfTests_aux_support E T
  rw [transportOfTests_aux_match rep G v V fill]
  constructor
  · intro order err
    apply transportOfTests_aux_swap
    apply PairRepair.diskJoin a b S n v R k order supp
    change PairRepair.repair (PairRepair.gaps (T.map (transportOfTests_aux_pad E)) (gaps n)) k
    rw [transportOfTests_aux_gap_pad]
    exact transportOfTests_aux_repair E _ _ ((transportOfTests_aux_error (transportOfTests_aux_gap rep) k).mp err)
  intro err
  apply transportOfTests_aux_swap
  apply PairRepair.vertexJoin a b v S R k supp
  rw [show Sᶜ = Set.range Sum.inl from compl_compl _,transportOfTests_aux_coeff]
  exact transportOfTests_aux_repair E _ _ ((transportOfTests_aux_error (transportOfTests_aux_vertex rep) k).mp err)

end

section

theorem DrawingFacts.edge (L : Drawing G) {e : E} {x y : U}
    (h : G.joins e x y) (ne : x ≠ y) :
    Arc (L.edge e) (L.atV x) (L.atV y) := by
  have he := L.shape e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [ne] using he
  simp [ne.symm] at he
  exact DrawingFacts.reverse he

theorem DrawingFacts.vertexOnEdge (L : Drawing G) {e : E} {x y : U} (h : G.joins e x y)
    (u : U) (hu : L.atV u ∈ L.edge e) : u = x ∨ u = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact L.vertices e u hu
  exact (L.vertices e u hu).symm

theorem transportOfTests_aux_chain (L : Drawing G) (p : ℕ → U) (e : ℕ → E) (a b : ℕ) (lt : a < b)
    (inj : Set.InjOn p (Set.Icc a b))
    (step : ∀ i ∈ Set.Ico a b, G.joins (e i) (p i) (p (i+1))) :
    let A := ⋃ i ∈ Set.Ico a b, L.edge (e i)
    Arc A (L.atV (p a)) (L.atV (p b)) ∧
    ∀ u, L.atV u ∈ A ↔ ∃ i ∈ Set.Icc a b, p i = u := by
  intro A
  have edge (i) (hi : i ∈ Set.Ico a b) :
      Arc (L.edge (e i)) (L.atV (p i)) (L.atV (p (i+1))) :=
    DrawingFacts.edge L (step i hi) (fun eq ↦
      Nat.ne_of_lt (Nat.lt_succ_self i) (inj ⟨hi.1,hi.2.le⟩ ⟨by have := hi.1; omega,hi.2⟩ eq))
  have atEnds (i) (hi : i ∈ Set.Ico a b) :
      L.atV (p i) ∈ L.edge (e i) ∧ L.atV (p (i+1)) ∈ L.edge (e i) := by
    obtain ⟨f,h,k⟩ := edge i hi
    exact ⟨h ▸ (f 0).property,k ▸ (f 1).property⟩
  constructor
  · unfold A
    clear A
    induction b,lt using Nat.le_induction with
    | base =>
      rw [show Set.Ico a (a+1) = {a} by ext; simp; omega, Set.biUnion_singleton]
      exact edge a ⟨le_rfl,Nat.lt_succ_self a⟩
    | succ b h ih =>
      have sub : Set.Ico a b ⊆ Set.Ico a (b+1) := Set.Ico_subset_Ico_right (Nat.le_succ _)
      have front := ih (inj.mono (Set.Icc_subset_Icc_right (Nat.le_succ _)))
        (fun i hi ↦ step i (sub hi)) (fun i hi ↦ edge i (sub hi)) (fun i hi ↦ atEnds i (sub hi))
      have hb : b ∈ Set.Ico a (b+1) := ⟨by omega,by omega⟩
      rw [show Set.Ico a (b+1) = Set.Ico a b ∪ {b} by ext; simp; omega,Set.biUnion_union,
        Set.biUnion_singleton]
      refine transportOfTests_aux_concat front (edge b hb) ?_
      rintro w ⟨hw,hb'⟩
      obtain ⟨i,hi,hw⟩ := Set.mem_iUnion₂.mp hw
      have ne : e i ≠ e b := by
        intro eq
        have mem := (atEnds i (sub hi)).1
        rw [eq] at mem
        have := hi.2
        rcases DrawingFacts.vertexOnEdge L (step b hb) _ mem with h'|h' <;>
          have := inj ⟨hi.1,by omega⟩ (by constructor <;> omega) h' <;> omega
      obtain ⟨u,rfl⟩ := L.intersections _ _ ne ⟨hw,hb'⟩
      rcases DrawingFacts.vertexOnEdge L (step b hb) _ hb' with rfl | rfl
      · rfl
      have := hi.1
      have := hi.2
      rcases DrawingFacts.vertexOnEdge L (step i (sub hi)) _ hw with eq|eq <;>
        have := inj ⟨by omega,le_rfl⟩ (by constructor <;> omega) eq <;> omega
  intro u
  constructor
  · intro hu
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hu
    rcases DrawingFacts.vertexOnEdge L (step i hi) u h with rfl|rfl
    · exact ⟨i,⟨hi.1,hi.2.le⟩,rfl⟩
    exact ⟨i+1,⟨by have := hi.1; omega,hi.2⟩,rfl⟩
  rintro ⟨i,⟨l,h⟩,rfl⟩
  rcases h.eq_or_lt with rfl|h
  · have h' : i-1 ∈ Set.Ico a i := ⟨by omega,by omega⟩
    have f := (atEnds _ h').2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at f
    exact Set.mem_iUnion₂.mpr ⟨_,h',f⟩
  exact Set.mem_iUnion₂.mpr ⟨_,⟨l,h⟩,(atEnds i ⟨l,h⟩).1⟩

end

section

open Shared.WallGraph

theorem transportOfTests_aux_travel [Nonempty E] {A : Set U}
    (tied : Tied G.tail G.head Set.univ A) {x y : U} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ (m : ℕ) (p : ℕ → U) (e : ℕ → E), p 0 = x ∧ p m = y ∧
      Set.InjOn p (Set.Icc 0 m) ∧ (∀ i ≤ m, p i ∈ A) ∧
      ∀ i < m, G.joins (e i) (p i) (p (i+1)) := by
  obtain ⟨m,w,⟨inj,step⟩,start,stop,sub⟩ := travel _ _ _ _ tied x hx y hy
  let idx (i : ℕ) : Fin (m+1) := ⟨min i m,by omega⟩
  have get (i : ℕ) (hi : i ≤ m) : (idx i).val = i := min_eq_left hi
  let p := w ∘ idx
  have edge (i : ℕ) : ∃ e, i < m → G.joins e (p i) (p (i+1)) := by
    by_cases h : i < m
    · obtain ⟨e,_,he⟩ := step ⟨i,h⟩
      refine ⟨e,fun _ ↦ ?_⟩
      unfold p Function.comp
      rw [show idx i = (⟨i,h⟩ : Fin m).castSucc from Fin.ext (get i h.le),
          show idx (i+1) = (⟨i,h⟩ : Fin m).succ from Fin.ext (get _ h)]
      exact he
    exact ⟨Classical.arbitrary E,fun l ↦ (h l).elim⟩
  choose e he using edge
  refine ⟨m,p,e,?_,?_,?_,fun i _ ↦ sub ⟨_,rfl⟩,he⟩
  · change w (idx 0) = x
    rwa [show idx 0 = 0 from Fin.ext (get _ (Nat.zero_le _))]
  · change w (idx m) = y
    rwa [show idx m = Fin.last m from Fin.ext (get _ le_rfl)]
  intro i hi j hj eq
  exact (get i hi.2).symm.trans ((congrArg Fin.val (inj eq)).trans (get j hj.2))

private theorem transportOfTests_aux_interval (v : Fin (n+1) → U) (iv : Injective v)
    {i j k l : Fin (n+1)} (ij : i < j) (jk : j < k) (kl : k < l)
    (p : ℕ → U) {m : ℕ} (start : p 0 = v k) (stop : p m = v i)
    (missj : ∀ t ≤ m, p t ≠ v j) (missl : ∀ t ≤ m, p t ≠ v l) :
    ∃ a b s t, s < t ∧ t ≤ m ∧ p s = v a ∧ p t = v b ∧ j < a ∧ a < l ∧
      (b < j ∨ l < b) ∧ ∀ u, s < u → u < t → p u ∉ Set.range v := by
  let endPt (t : ℕ) := ∃ b, p t = v b ∧ (b < j ∨ l < b)
  have ex : ∃ t, endPt t := ⟨m,i,stop,Or.inl ij⟩
  let t := Nat.find ex
  have tm : t ≤ m := Nat.find_min' ex ⟨i,stop,Or.inl ij⟩
  obtain ⟨b,pb,hb⟩ := Nat.find_spec ex
  have pos : 0 < t := by
    by_contra! h
    have eq : t = 0 := by omega
    have := iv (start.symm.trans ((congrArg p eq).symm.trans pb))
    omega
  let s := Nat.findGreatest (fun u ↦ p u ∈ Set.range v) (t-1)
  have st : s < t := by
    have : s ≤ t-1 := Nat.findGreatest_le _
    omega
  have hs : p s ∈ Set.range v := by
    by_cases h : s = 0
    · rw [h]
      exact ⟨_,start.symm⟩
    exact Nat.findGreatest_of_ne_zero rfl h
  obtain ⟨a,pa⟩ := hs
  have hj : a ≠ j := fun e ↦ missj s (by omega) (pa.symm.trans (congrArg v e))
  have hl : a ≠ l := fun e ↦ missl s (by omega) (pa.symm.trans (congrArg v e))
  have middle : ¬(a < j ∨ l < a) := fun h ↦ Nat.find_min ex st ⟨_,pa.symm,h⟩
  exact ⟨a,b,s,t,st,tm,pa.symm,pb,by omega,by omega,hb,
    fun _ su ut ↦ Nat.findGreatest_is_greatest su (by omega)⟩

end

theorem DrawingFacts.nextValue (i : Fin (n+1)) :
    (next n i).val = i.val+1 ∨ (i.val = n ∧ (next n i).val = 0) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · right
    simp [next]
  left
  simp [next]

private def transportOfTests_aux_turn (n t : ℕ) : Fin (n+1) := ⟨t % (n+1), Nat.mod_lt _ (by omega)⟩

private theorem transportOfTests_aux_turn_val {i : ℕ} (h : i < n+1+(n+1)) :
    (transportOfTests_aux_turn n i).val = i ∨ (transportOfTests_aux_turn n i).val + (n+1) = i := by
  change i % (n+1) = _ ∨ i % (n+1) + (n+1) = _
  by_cases hi : i < n+1
  · exact .inl (Nat.mod_eq_of_lt hi)
  right
  rw [Nat.mod_eq_sub_mod (by omega : n+1 ≤ i),Nat.mod_eq_of_lt (by omega : i-(n+1) < n+1)]
  omega

private theorem transportOfTests_aux_rim (L : Drawing G) (v : Fin (n+1) → U) (iv : Injective v)
    (e : Fin (n+1) ↪ E) (edges : ∀ i, G.joins (e i) (v i) (v (next n i)))
    {a b j l : Fin (n+1)} (ja : j < a) (al : a < l) (out : b < j ∨ l < b) :
    ∃ C C', Arc C (L.atV (v a)) (L.atV (v b)) ∧ Arc C' (L.atV (v a)) (L.atV (v b)) ∧
      C ∪ C' = ⋃ i, L.edge (e i) ∧ C ∩ C' = {L.atV (v a), L.atV (v b)} ∧
      L.atV (v l) ∈ C ∧ L.atV (v j) ∈ C' := by
  let s := a.val
  let t := if a < b then b.val else b.val + (n+1)
  let u := a.val + (n+1)
  have order : s < l.val ∧ l.val < t ∧ t < j.val+(n+1) ∧ j.val+(n+1) < u := by
    unfold s t u
    split <;> omega
  have um : u < n+1+(n+1) := by unfold u; omega
  have len : u = s+(n+1) := rfl
  let p := v ∘ transportOfTests_aux_turn n
  let f := e ∘ transportOfTests_aux_turn n
  have wrap {i k : ℕ} (hi : i ≤ u) (hk : k ≤ u) (eq : transportOfTests_aux_turn n i = transportOfTests_aux_turn n k) :
      i = k ∨ i = k + (n+1) ∨ k = i + (n+1) := by
    have := transportOfTests_aux_turn_val (n := n) (i := i) (by omega)
    have := transportOfTests_aux_turn_val (n := n) (i := k) (by omega)
    have := congrArg Fin.val eq
    omega
  have inj {x y : ℕ} (h : y ≤ u) (short : y < x+(n+1)) :
      Set.InjOn p (Set.Icc x y) := by
    rintro i ⟨hi,hi'⟩ k ⟨hk,hk'⟩ eq
    have := wrap (hi'.trans h) (hk'.trans h) (iv eq)
    omega
  have step {x y : ℕ} (h : y ≤ u) (i) (hi : i ∈ Set.Ico x y) :
      G.joins (f i) (p i) (p (i+1)) := by
    have hi' := hi.2
    have eq : transportOfTests_aux_turn n (i+1) = next n (transportOfTests_aux_turn n i) := by
      apply Fin.ext
      have := DrawingFacts.nextValue (transportOfTests_aux_turn n i)
      have := transportOfTests_aux_turn_val (n := n) (i := i) (by omega)
      have := transportOfTests_aux_turn_val (n := n) (i := i+1) (by omega)
      omega
    unfold p f Function.comp
    rw [eq]
    exact edges _
  let C := ⋃ i ∈ Set.Ico s t, L.edge (f i)
  let C' := ⋃ i ∈ Set.Ico t u, L.edge (f i)
  have h₁ := transportOfTests_aux_chain L p f s t (by omega) (inj (by omega) (by omega)) (step (by omega))
  have h₂ := transportOfTests_aux_chain L p f t u (by omega) (inj le_rfl (by omega)) (step le_rfl)
  have plain (i : Fin (n+1)) : transportOfTests_aux_turn n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have plus (i : Fin (n+1)) : transportOfTests_aux_turn n (i.val+(n+1)) = i := by
    apply Fin.ext
    change (i.val+(n+1)) % (n+1) = _
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  have ps : p s = v a := congrArg v (plain a)
  have pt : p t = v b := by
    unfold p t Function.comp
    split
    · rw [plain]
    rw [plus]
  have pu : p u = v a := congrArg v (plus a)
  refine ⟨C,C',ps ▸ pt ▸ h₁.1, DrawingFacts.reverse (pt ▸ pu ▸ h₂.1),?_,?_,
    (h₁.2 _).mpr ⟨l.val,⟨by omega,by omega⟩,congrArg v (plain l)⟩,
    (h₂.2 _).mpr ⟨j.val+(n+1),⟨by omega,by omega⟩,congrArg v (plus j)⟩⟩
  · unfold C C'
    rw [← Set.biUnion_union,show Set.Ico s t ∪ Set.Ico t u = Set.Ico s u by ext; simp; omega]
    ext w
    constructor
    · intro hw
      obtain ⟨i,_,h⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_iUnion.mpr ⟨_,h⟩
    intro hw
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hw
    by_cases he : s ≤ i.val
    · exact Set.mem_iUnion₂.mpr ⟨i.val,⟨he,by omega⟩,by simpa only [f,comp_apply,plain]⟩
    exact Set.mem_iUnion₂.mpr ⟨i.val+(n+1),⟨by omega,by omega⟩,by simpa only [f,comp_apply,plus]⟩
  apply Set.Subset.antisymm
  · rintro w ⟨h,h'⟩
    obtain ⟨i,⟨il,ir⟩,hi⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨k,⟨kl,kr⟩,hk⟩ := Set.mem_iUnion₂.mp h'
    have ne : f i ≠ f k := by
      intro eq
      have := wrap (i := i) (k := k) (by omega) (by omega) (e.injective eq)
      omega
    obtain ⟨x,rfl⟩ := L.intersections _ _ ne ⟨hi,hk⟩
    obtain ⟨r,⟨rl,rr⟩,rfl⟩ := (h₁.2 _).mp h
    obtain ⟨q,⟨ql,qr⟩,eq⟩ := (h₂.2 _).mp h'
    have := wrap (i := q) (k := r) qr (by omega) (iv eq)
    rcases show r = s ∨ r = t by omega with rfl|rfl
    · exact .inl (congrArg L.atV ps)
    exact .inr (congrArg L.atV pt)
  rintro _ (rfl|h)
  · exact ⟨(h₁.2 _).mpr ⟨s,⟨le_rfl,by omega⟩,ps⟩,(h₂.2 _).mpr ⟨u,⟨by omega,le_rfl⟩,pu⟩⟩
  rw [Set.mem_singleton_iff] at h
  subst h
  exact ⟨(h₁.2 _).mpr ⟨t,⟨by omega,le_rfl⟩,pt⟩,(h₂.2 _).mpr ⟨t,⟨le_rfl,by omega⟩,pt⟩⟩

private theorem transportOfTests_aux_polygon (L : Drawing G) (poly : L.polygonal) (f : ℕ → E) (s t : ℕ) :
    Polygonal (⋃ i ∈ Set.Ico s t, L.edge (f i)) := by
  choose d hd using poly.2
  refine ⟨(Finset.Ico s t).biUnion (fun i ↦ d (f i)),?_⟩
  ext w
  simp only [hd,Set.mem_iUnion,Finset.mem_biUnion,Finset.mem_Ico,Set.mem_Ico]
  constructor
  · rintro ⟨i,hi,p,hp,h⟩
    exact ⟨p,⟨i,hi,hp⟩,h⟩
  rintro ⟨p,⟨i,hi,hp⟩,h⟩
  exact ⟨i,hi,p,hp,h⟩

private theorem transportOfTests_aux_disjoint (L : Drawing G) (p : ℕ → U) (f : ℕ → E) {s t : ℕ}
    (step : ∀ i ∈ Set.Ico s t, G.joins (f i) (p i) (p (i+1)))
    {x y : U} {d : E} (adj : G.joins d x y) (ne : x ≠ y)
    (off : ∀ i ∈ Set.Icc s t, p i ≠ x ∧ p i ≠ y) :
    Disjoint (L.edge d) (⋃ i ∈ Set.Ico s t, L.edge (f i)) := by
  apply Set.disjoint_left.mpr
  intro w hw h
  obtain ⟨i,hi,wi⟩ := Set.mem_iUnion₂.mp h
  have h₁ := off i ⟨hi.1,hi.2.le⟩
  have h₂ := off (i+1) ⟨by have := hi.1; omega,hi.2⟩
  have diff : d ≠ f i := by
    intro eq
    have he := (DrawingFacts.arc (DrawingFacts.edge L adj ne)).1
    rw [eq] at he
    exact (DrawingFacts.vertexOnEdge L (step i hi) _ he).elim (Ne.symm h₁.1) (Ne.symm h₂.1)
  obtain ⟨u,rfl⟩ := L.intersections _ _ diff ⟨hw,wi⟩
  rcases DrawingFacts.vertexOnEdge L adj _ hw with rfl|rfl <;>
    rcases DrawingFacts.vertexOnEdge L (step i hi) _ wi with rfl|rfl <;> tauto

private theorem transportOfTests_aux_chord (L : Drawing G) (v : Fin (n+1) → U) (iv : Injective v)
    (e : Fin (n+1) ↪ E) (edges : ∀ i, G.joins (e i) (v i) (v (next n i)))
    {a b j l : Fin (n+1)} (ja : j < a) (al : a < l) (out : b < j ∨ l < b)
    (D : Set Sphere) (sub : ∀ d, L.edge d ⊆ D) (fr : (⋃ i, L.edge (e i)) = frontier D)
    (p : ℕ → U) (f : ℕ → E) {s t : ℕ} (st : s < t)
    (step : ∀ i ∈ Set.Ico s t, G.joins (f i) (p i) (p (i+1)))
    (first : p s = v a) (last : p t = v b)
    (away : ∀ u, s < u → u < t → p u ∉ Set.range v) :
    (⋃ i ∈ Set.Ico s t, L.edge (f i)) \ {L.atV (v a), L.atV (v b)} ⊆ interior D := by
  rintro w ⟨h,miss⟩
  obtain ⟨i,hi,hw⟩ := Set.mem_iUnion₂.mp h
  have il := hi.1
  have ir := hi.2
  have here : w ∈ D := sub _ hw
  by_contra outD
  have bd : w ∈ frontier D := ⟨subset_closure here,outD⟩
  rw [← fr] at bd
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp bd
  have diff : f i ≠ e r := by
    intro eq
    have pair := step i hi
    rw [eq] at pair
    have ends : (p i = v r ∧ p (i+1) = v (next n r)) ∨
        (p i = v (next n r) ∧ p (i+1) = v r) := by
      rcases pair with ⟨h,k⟩|⟨h,k⟩ <;> rcases edges r with ⟨l,m⟩|⟨l,m⟩ <;>
        first | exact .inl ⟨h.symm.trans l,k.symm.trans m⟩
              | exact .inr ⟨h.symm.trans l,k.symm.trans m⟩
              | exact .inl ⟨k.symm.trans m,h.symm.trans l⟩
              | exact .inr ⟨k.symm.trans m,h.symm.trans l⟩
    have start : s = i := by
      by_contra ne
      apply away i (by omega) ir
      rcases ends with ⟨e,_⟩|⟨e,_⟩ <;> exact ⟨_,e.symm⟩
    have stop : t = i+1 := by
      by_contra ne
      apply away (i+1) (by omega) (by omega)
      rcases ends with ⟨_,e⟩|⟨_,e⟩ <;> exact ⟨_,e.symm⟩
    have one : p i = v a := start ▸ first
    have two : p (i+1) = v b := stop ▸ last
    rw [one,two] at ends
    have := DrawingFacts.nextValue r
    rcases ends with ⟨x,y⟩|⟨x,y⟩ <;> have := iv x <;> have := iv y <;> omega
  obtain ⟨z,rfl⟩ := L.intersections _ _ diff ⟨hw,hr⟩
  have onRim : z ∈ Set.range v := by
    rcases DrawingFacts.vertexOnEdge L (edges r) _ hr with e|e <;> exact ⟨_,e.symm⟩
  have off (u : ℕ) (hu : s ≤ u) (hu' : u ≤ t) (hz : z = p u) : False := by
    rcases hu.eq_or_lt with rfl|less
    · exact miss (.inl (congrArg L.atV (hz.trans first)))
    rcases hu'.eq_or_lt with rfl|less'
    · exact miss (.inr (congrArg L.atV (hz.trans last)))
    exact away _ less less' (hz ▸ onRim)
  exact (DrawingFacts.vertexOnEdge L (step i hi) _ hw).elim (off i il ir.le) (off _ (by omega) ir)

section

open Shared.WallGraph

theorem DrawingFacts.avoid (L : Drawing G) (v : Fin (n+1) → U)
    (iv : Injective v) (poly : L.polygonal) (D : Set Sphere) (e : Fin (n+1) ↪ E)
    (closed : ClosedDisk D) (sub : ∀ d, L.edge d ⊆ D)
    (edges : ∀ i, G.joins (e i) (v i) (v (next n i))) (fr : (⋃ i, L.edge (e i)) = frontier D)
    (A B : Set U) (ta : Tied G.tail G.head Set.univ A) (tb : Tied G.tail G.head Set.univ B)
    (disj : Disjoint A B) (i j k l : Fin (n+1)) (ij : i < j) (jk : j < k) (kl : k < l)
    (hi : v i ∈ A) (hj : v j ∈ B) (hk : v k ∈ A) (hl : v l ∈ B) : False := by
  let _ : Nonempty E := ⟨e 0⟩
  obtain ⟨m,p,f,start,stop,inj,inA,step⟩ := transportOfTests_aux_travel ta hk hi
  have off (u : ℕ) (hu : u ≤ m) (x : U) (hx : x ∈ B) : p u ≠ x :=
    fun eq ↦ Set.disjoint_left.mp disj (inA u hu) (eq.symm ▸ hx)
  obtain ⟨a,b,s,t,st,tm,first,last,ja,al,out,away⟩ :=
    transportOfTests_aux_interval v iv ij jk kl p start stop (fun u h ↦ off u h _ hj) (fun u h ↦ off u h _ hl)
  let chord := ⋃ i ∈ Set.Ico s t, L.edge (f i)
  have steps (u) (hu : u ∈ Set.Ico s t) := step u (hu.2.trans_le tm)
  have arc : Arc chord (L.atV (v a)) (L.atV (v b)) := by
    rw [← first,← last]
    have short : Set.InjOn p (Set.Icc s t) :=
      inj.mono (Set.Icc_subset_Icc (Nat.zero_le _) tm)
    exact (transportOfTests_aux_chain L p f s t st short steps).1
  have inside := transportOfTests_aux_chord L v iv e edges ja al out D sub fr p f st steps first last away
  obtain ⟨C,C',c,c',union,inter,cl,cj⟩ := transportOfTests_aux_rim L v iv e edges ja al out
  rw [fr] at union
  have ne : L.atV (v a) ≠ L.atV (v b) := fun eq ↦ by
    have := iv (L.atV.injective eq)
    omega
  have top : C ⊆ frontier D := union ▸ Set.subset_union_left
  obtain ⟨R,S,_,_,_,_,_,_,fR,fS,cover,meet⟩ :=
    jordanCurvesAndCrosscuts.2 D chord C C' _ _ closed ne (top (DrawingFacts.arc c).1)
      (top (DrawingFacts.arc c).2.1) arc (transportOfTests_aux_polygon L poly f s t) inside c c' union inter
  have inR : L.atV (v l) ∈ closure R :=
    frontier_subset_iff_isClosed.mpr isClosed_closure (fR.symm ▸ Set.mem_union_right _ cl)
  have inS : L.atV (v j) ∈ closure S :=
    frontier_subset_iff_isClosed.mpr isClosed_closure (fS.symm ▸ Set.mem_union_right _ cj)
  have outR : L.atV (v j) ∉ closure R := by
    intro h
    have mem : L.atV (v j) ∈ chord := meet ▸ Set.mem_inter h inS
    obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp mem
    rcases DrawingFacts.vertexOnEdge L (steps u hu) _ h with eq|eq
    · exact off _ (hu.2.le.trans tm) _ hj eq.symm
    exact off _ (hu.2.trans_le tm) _ hj eq.symm
  let w : U → ZMod 2 := fun x ↦ if L.atV x ∈ closure R then 1 else 0
  have equal (x) (hx : x ∈ B) (y) (hy : y ∈ B) (adj : Adj G.tail G.head Set.univ x y) :
      w x = w y := by
    by_cases h : x = y
    · rw [h]
    obtain ⟨d,_,hd⟩ := adj
    have hd' : G.joins d x y := hd
    have sep := transportOfTests_aux_disjoint L p f steps hd' h fun u hu ↦
      ⟨off u (hu.2.trans tm) _ hx,off u (hu.2.trans tm) _ hy⟩
    obtain ⟨left,right,conn⟩ := DrawingFacts.arc (DrawingFacts.edge L hd' h)
    have contain : L.edge d ⊆ closure R ∪ closure S := by
      rw [cover]
      exact sub d
    have apart (z) (hz : z ∈ L.edge d) (z') (hz' : z' ∈ L.edge d)
        (yes : z ∈ closure R) (no : z' ∉ closure R) : False := by
      obtain ⟨u,hu,h⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_closure isClosed_closure
        contain ⟨z,hz,yes⟩ ⟨z',hz',(contain hz').resolve_left no⟩
      rw [meet] at h
      exact Set.disjoint_left.mp sep hu h
    unfold w
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (apart _ left _ right h₁ h₂).elim
    · exact (apart _ right _ left h₂ h₁).elim
    · rfl
  have eq := tb w equal _ hj _ hl
  simp [w,inR,outR] at eq

theorem transportOfTests_aux_order (F : Type) (L : Drawing G) (v : Fin (n+1) → U) (disk : diskDrawing L v) :
    Shared.PairRepair.DiskOrder (Sum.elim (fun _ : F ↦ v 0) G.head)
      (Sum.elim (fun _ : F ↦ v 0) G.tail) (Set.range Sum.inl)ᶜ v := by
  let c := Sum.elim (fun _ : F ↦ v 0) G.head
  let d := Sum.elim (fun _ : F ↦ v 0) G.tail
  let W : Set (F ⊕ E) := (Set.range Sum.inl)ᶜ
  have reduce (A : Set U) (h : Tied c d W A) : Tied G.tail G.head Set.univ A := by
    intro w hw
    apply h
    intro x hx y hy adj
    apply hw _ hx _ hy
    obtain ⟨e,mem,he⟩ := adj
    cases e with
    | inl i => exact (mem ⟨i,rfl⟩).elim
    | inr e =>
      refine ⟨e,trivial,?_⟩
      rcases he with ⟨u,v⟩|⟨u,v⟩
      · exact .inr ⟨v,u⟩
      exact .inl ⟨v,u⟩
  constructor
  · obtain ⟨_,_,D,e,_,_,edge,_⟩ := disk
    intro i
    refine ⟨.inr (e i),by simp,?_⟩
    rcases edge i with ⟨x,y⟩|⟨x,y⟩
    · exact .inr ⟨y,x⟩
    exact .inl ⟨y,x⟩
  obtain ⟨iv,poly,D,e,closed,sub,edges,fr⟩ := disk
  exact fun A B hA hB disj ↦ DrawingFacts.avoid L v iv poly D e closed
    (fun d _ h ↦ sub (.inr (Set.mem_iUnion.mpr ⟨d,h⟩))) edges fr A B
    (reduce A hA) (reduce B hB) disj

end

section

open PlaneWall Shared.WallGraph
open BinaryCharts (SideOnFace)

theorem DrawingFacts.cert [Fintype U] [Fintype J] [Fintype E] (a b : E → U)
    (c d : E → J) (v : U → ℂ) (P : E → PolygonalPath)
    (draw : PlaneWall.Drawing (fun e t ↦ if t then b e else a e) v P)
    (g : J → Set Sphere) (inj : Injective g) (face : ∀ j, Face v P (g j))
    (H : E → Bool → Set Sphere) (side : ∀ e t, Face v P (H e t) ∧ SideOnFace (P e) t (H e t))
    (matchUp : ∀ e, (H e true = g (c e) ∧ H e false = g (d e)) ∨
      (H e true = g (d e) ∧ H e false = g (c e))) :
    Shared.Transport.Sphere a b c d := by
  apply (Shared.Transport.sphereDual ..).mpr
  ext x
  have primal : x ∈ graph a b ↔ ∀ f, Face v P f →
      (∑ e, ∑ t : Bool, if SideOnFace (P e) t f then x e else 0) = 0 := by
    rw [← planarGradients _ _ _ draw x]
    exact ⟨by rintro ⟨w,rfl⟩; exact ⟨w,fun _ ↦ rfl⟩,by
      rintro ⟨w,hw⟩; exact ⟨w,(funext hw).symm⟩⟩
  have calcStar (f) (hf : Face v P f) (e) :
      (∑ t : Bool, if SideOnFace (P e) t f then x e else 0) =
        (if g (c e) = f then x e else 0) + (if g (d e) = f then x e else 0) := by
    have test (t) : SideOnFace (P e) t f ↔ H e t = f :=
      ⟨DrawingFacts.sideUnique (side e t).1 hf (side e t).2,fun he ↦ he ▸ (side e t).2⟩
    simp only [Fintype.sum_bool,test]
    rcases matchUp e with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    exact add_comm _ _
  have star (j : J) :
      (∑ e, ∑ t : Bool, if SideOnFace (P e) t (g j) then x e else 0) =
      Shared.Clique.cuts c d (Pi.single j 1) ⬝ᵥ x := by
    apply Finset.sum_congr rfl
    intro e _
    rw [calcStar _ (face j)]
    change _ = ((Pi.single j (1 : ZMod 2) : Bits J) (c e) + (Pi.single j 1 : Bits J) (d e)) * x e
    simp only [inj.eq_iff, Pi.single_apply,add_mul,ite_mul,zero_mul,one_mul]
  rw [primal,Shared.Binary.mem_dual]
  constructor
  · rintro even _ ⟨w,rfl⟩
    rw [dualGrid_aux_expand w,map_sum,sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul,smul_dotProduct,← star,even _ (face i),smul_zero]
  intro ann f hf
  by_cases mem : f ∈ Set.range g
  · obtain ⟨j,rfl⟩ := mem
    rw [star]
    exact ann _ ⟨_,rfl⟩
  apply Finset.sum_eq_zero
  intro e _
  rw [calcStar f hf]
  simp [show ∀ i, g i ≠ f from fun i h ↦ mem ⟨i,h⟩]

-- Restricted to one rim, the two normals of a gap belong to different faces.
-- Otherwise its singleton vector would be a gradient of a cyclic list.
private theorem transportOfTests_aux_rimSides [Fintype U] (v : U → ℂ) (o : Fin (n+1) → U)
    (P : Fin (n+1) → PolygonalPath)
    (draw : PlaneWall.Drawing (fun i b ↦ if b then o (next n i) else o i) v P)
    (i : Fin (n+1)) (R : Set Sphere) (hr : Face v P R)
    (right : SideOnFace (P i) true R) (left : SideOnFace (P i) false R) : False := by
  let x : Bits (Fin (n+1)) := Pi.single i 1
  have even (f) (hf : Face v P f) :
      (∑ e, ∑ t : Bool, if SideOnFace (P e) t f then x e else 0) = 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases eq : R = f
      · subst f
        rw [Fintype.sum_bool,ite_eq_left right,ite_eq_left left]
        exact (by decide : ∀ z : ZMod 2, z + z = 0) _
      have no (t) : ¬SideOnFace (P i) t f := fun h ↦ eq
        (DrawingFacts.sideUnique hr hf (by cases t; exact left; exact right) h)
      simp [no]
    · intro j _ ne
      simp [x,ne]
    simp
  obtain ⟨w,hw⟩ := (planarGradients _ _ _ draw x).mpr even
  have eq : x = Shared.PairRepair.cyclic n (w ∘ o) := funext hw
  have zero := (Shared.PairRepair.cycleLaws n).2.1 (w ∘ o)
  rw [← eq] at zero
  simp [x,Pi.single_apply] at zero

end

section

open PlaneWall
open BinaryCharts (SideOnFace)
open scoped Topology

theorem DrawingFacts.capSide {D : Set Sphere} {X : Set ℂ} (disk : ClosedDisk D)
    (bd : frontier D ⊆ liftPlane X) (free : Disjoint (interior D) (liftPlane X)) :
    Side X (interior D) := by
  obtain ⟨z,hz,eq⟩ := (DrawingFacts.cap disk).2.2.2
  have sub := Set.disjoint_left.mp free
  have mem : z ∈ interior D := eq.symm ▸ mem_connectedComponentIn hz
  refine ⟨z,sub mem,Set.Subset.antisymm ?_ ?_⟩
  · exact (DrawingFacts.component (DrawingFacts.cap disk).2.2.2).2.isPreconnected.subset_connectedComponentIn mem
      (Set.disjoint_left.mp free)
  rw [eq]
  exact connectedComponentIn_mono z (Set.compl_subset_compl.mpr bd)

theorem DrawingFacts.capUnique {D : Set Sphere} {X : Set ℂ} (disk : ClosedDisk D)
    (bd : frontier D ⊆ liftPlane X) (free : Disjoint (interior D) (liftPlane X))
    (v : Fin (n+1) → ℂ) (P : Fin (n+1) → PolygonalPath)
    (draw : PlaneWall.Drawing (fun i b ↦ if b then next n i else i) v P)
    (image : liftPlane (locus (drawingParts P) ∪ Set.range v) = frontier D)
    (i) (H : Bool → Set Sphere) (side : ∀ b, Side X (H b) ∧ SideOnFace (P i) b (H b)) :
    ∃ b, H b = interior D ∧ H (!b) ≠ interior D := by
  have restrict (b) : ∃ R ∈ components (frontier D)ᶜ, H b ⊆ R := by
    obtain ⟨x,hx,eq⟩ := (side b).1
    have sub := Set.compl_subset_compl.mpr bd
    exact ⟨_,⟨x,sub hx,rfl⟩,eq.symm ▸ connectedComponentIn_mono x sub⟩
  choose R hR sub using restrict
  have s (b) : SideOnFace (P i) b (R b) := by
    obtain ⟨r,hr,h⟩ := (side b).2
    exact ⟨r,hr,fun t ht ↦ sub b (h t ht)⟩
  have ne : R true ≠ R false := by
    intro eq
    have h : Face v P (R true) := by
      unfold Face Side
      rw [image]
      exact hR true
    exact transportOfTests_aux_rimSides v id P draw i _ h (s true) (eq.symm ▸ s false)
  have same (b) : H b = interior D ↔ R b = interior D := by
    obtain ⟨x,hx,h⟩ := (side b).1
    have mem : x ∈ H b := h.symm ▸ mem_connectedComponentIn hx
    constructor
    · intro eq
      obtain ⟨z,_,ez⟩ := hR b
      obtain ⟨y,_,ey⟩ := (DrawingFacts.cap disk).2.2.2
      have mx : x ∈ interior D := eq ▸ mem
      exact ez.trans ((connectedComponentIn_eq (ez ▸ sub b mem)).trans
        ((connectedComponentIn_eq (ey ▸ mx)).symm.trans ey.symm))
    intro eq
    exact DrawingFacts.unique (side b).1 (DrawingFacts.capSide disk bd free) mem (eq ▸ sub b mem)
  obtain ⟨T,ht,diff,pair⟩ := DrawingFacts.other (DrawingFacts.cap disk).2.1 (DrawingFacts.cap disk).2.2.2
  have cases' (b) : R b = interior D ∨ R b = T := by
    have h := hR b
    rw [pair] at h
    exact h
  rcases cases' true with eq|eq
  · exact ⟨true,(same _).mpr eq,fun h ↦ ne (eq.trans ((same false).mp h).symm)⟩
  exact ⟨false,(same _).mpr ((cases' false).resolve_right (fun h ↦ ne (eq.trans h.symm))),
    fun h ↦ diff (eq.symm.trans ((same true).mp h))⟩

theorem DrawingFacts.capOff {D : Set Sphere} (disk : ClosedDisk D)
    {P : PolygonalPath} {b : Bool} {R : Set Sphere} (hr : SideOnFace P b R)
    (miss : (DrawingFacts.mid P : Sphere) ∉ D) : R ≠ interior D := by
  intro eq
  subst R
  obtain ⟨r,hr,inD⟩ := hr
  let f (t : ℝ) : Sphere := ↑(DrawingFacts.mid P + t •
    (if b then Complex.I * (P.w 1 - P.w 0) else -(Complex.I * (P.w 1 - P.w 0))))
  have cont : Continuous f := OnePoint.continuous_coe.comp (by fun_prop :
    Continuous fun t : ℝ ↦ DrawingFacts.mid P + t •
      (if b then Complex.I * (P.w 1 - P.w 0) else -(Complex.I * (P.w 1 - P.w 0))))
  have mem : f 0 ∈ D := by
    apply (DrawingFacts.cap disk).1.mem_of_tendsto
      (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact interior_subset (inD t ht)
  exact miss (by simpa [f] using mem)

end

section

open PlaneWall
open Shared.Transport (Annulus starts ends faces caps)
open Shared.PairRepair (after)
open BinaryCharts (SideOnFace)

private theorem transportOfTests_aux_label [Fintype U] [Fintype E] {m : ℕ} (a b : E → U)
    (p : Fin (n+1) ⊕ Fin (m+1) → U)
    (v : U → ℂ) (P : E ⊕ Fin (n+1) ⊕ Fin (m+1) → PolygonalPath)
    (draw : PlaneWall.Drawing (fun e t ↦
      if t then ends b p (after n) (after m) e else starts a p e) v P)
    (H : E ⊕ Fin (n+1) ⊕ Fin (m+1) → Bool → Set Sphere)
    (sides : ∀ e t, Face v P (H e t) ∧ SideOnFace (P e) t (H e t))
    (R S : Set Sphere) (hr : Face v P R) (hs : Face v P S) (ne : R ≠ S)
    (free : ∀ e t, H (.inl e) t ≠ R ∧ H (.inl e) t ≠ S)
    (one : ∀ i, ∃ t, H (.inr i) t = Sum.elim (fun _ ↦ R) (fun _ ↦ S) i ∧
      H (.inr i) (!t) ≠ R ∧ H (.inr i) (!t) ≠ S) : Annulus a b p := by
  let J := {f : Set Sphere // f ∈ Set.range (uncurry H) ∧ f ≠ R ∧ f ≠ S}
  have fin : {f : Set Sphere | f ∈ Set.range (uncurry H) ∧ f ≠ R ∧ f ≠ S}.Finite :=
    (Set.finite_range _).subset (fun _ h ↦ h.1)
  let _ : Fintype J := fin.fintype
  let g := Sum.elim (Subtype.val : J → Set Sphere) (fun t : Bool ↦ if t then S else R)
  have inj : Injective g := by
    rintro (x|(_|_)) (y|(_|_)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (x.2.2.1 h).elim
    · exact (x.2.2.2 h).elim
    · exact (y.2.2.1 h.symm).elim
    · rfl
    · exact (ne h).elim
    · exact (y.2.2.2 h.symm).elim
    · exact (ne h.symm).elim
    · rfl
  have hf : ∀ j, Face v P (g j) := by
    rintro (⟨_,⟨⟨e,t⟩,rfl⟩,_⟩|(_|_))
    · exact (sides e t).1
    · exact hr
    exact hs
  let c (e : E) (t : Bool) : J := ⟨H (.inl e) t,⟨(.inl e,t),rfl⟩,free e t⟩
  choose r hit miss using one
  let q (i) : J := ⟨H (.inr i) (!(r i)),⟨(.inr i,!(r i)),rfl⟩,miss i⟩
  refine ⟨J,_,fun e ↦ c e true,fun e ↦ c e false,q,
    DrawingFacts.cert _ _ _ _ v P draw g inj hf H sides ?_⟩
  rintro (e|i)
  · exact .inl ⟨rfl,rfl⟩
  have side : H (.inr i) (r i) = g (caps (Fin (n+1)) (Fin (m+1))
      (fun e ↦ c e false) (.inr i)) := by
    rw [hit]
    cases i <;> rfl
  have other : H (.inr i) (!(r i)) = g (faces (fun e ↦ c e true) q (.inr i)) := rfl
  cases h : r i <;> rw [h] at side other
  · exact .inl ⟨other,side⟩
  exact .inr ⟨side,other⟩

end

section

open PlaneWall
open Shared.Transport (Annulus starts ends)
open Shared.PairRepair (after)

theorem DrawingFacts.memLocus [Fintype E] (P : E → PolygonalPath) {z : ℂ} :
    z ∈ locus (drawingParts P) ↔ ∃ e, z ∈ locus (P e).parts := by
  simp only [locus,drawingParts,Set.mem_iUnion,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,⟨e,h⟩,hz⟩
    exact ⟨e,s,h,hz⟩
  rintro ⟨e,s,h,hz⟩
  exact ⟨s,⟨e,h⟩,hz⟩

theorem DrawingFacts.union {A : PlaneWall.Graph U E} {B : PlaneWall.Graph U F}
    {v : U → ℂ} {P : E → PolygonalPath} {Q : F → PolygonalPath}
    (l : PlaneWall.Drawing A v P) (r : PlaneWall.Drawing B v Q)
    (meet : ∀ e f, locus (P e).parts ∩ locus (Q f).parts ⊆ Set.range v) :
    PlaneWall.Drawing (Sum.elim A B) v (Sum.elim P Q) := by
  refine ⟨⟨l.1.1,?_,?_⟩,?_⟩
  · rintro (e|e)
    · exact l.1.2.1 e
    exact r.1.2.1 e
  · rintro (e|e) (f|f) ne z ⟨he,hf⟩
    · exact l.1.2.2 e f (fun eq ↦ ne (congrArg Sum.inl eq)) ⟨he,hf⟩
    · obtain ⟨u,rfl⟩ := meet e f ⟨he,hf⟩
      exact ⟨u,⟨(l.1.2.1 e u).mp he,(r.1.2.1 f u).mp hf⟩,rfl⟩
    · obtain ⟨u,rfl⟩ := meet f e ⟨hf,he⟩
      exact ⟨u,⟨(r.1.2.1 e u).mp he,(l.1.2.1 f u).mp hf⟩,rfl⟩
    exact r.1.2.2 e f (fun eq ↦ ne (congrArg Sum.inr eq)) ⟨he,hf⟩
  rintro (e|e)
  · exact l.2 e
  exact r.2 e

def DrawingFacts.cycle (n : ℕ) : PlaneWall.Graph (Fin (n+1)) (Fin (n+1)) :=
  fun i b ↦ if b then next n i else i

theorem DrawingFacts.more {v : U → ℂ} (iv : Injective v) (o : Fin (n+1) → U)
    {P : Fin (n+1) → PolygonalPath}
    (draw : PlaneWall.Drawing (DrawingFacts.cycle n) (v ∘ o) P)
    (miss : ∀ i u, v u ∈ locus (P i).parts → u ∈ Set.range o) :
    PlaneWall.Drawing (fun i ↦ o ∘ DrawingFacts.cycle n i) v P := by
  have io : Injective o := fun _ _ eq ↦ draw.1.1 (congrArg v eq)
  refine ⟨⟨iv,?_,?_⟩,?_⟩
  · intro i u
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := miss i u h
      obtain ⟨t,eq⟩ := (draw.1.2.1 i j).mp h
      exact ⟨t,congrArg o eq⟩
    rintro ⟨t,rfl⟩
    exact (draw.1.2.1 _ _).mpr ⟨t,rfl⟩
  · intro i j ne z hz
    obtain ⟨q,⟨⟨r,hr⟩,⟨s,hs⟩⟩,eq⟩ := draw.1.2.2 _ _ ne hz
    exact ⟨o q,⟨⟨_,congrArg o hr⟩,⟨_,congrArg o hs⟩⟩,eq⟩
  intro i
  simpa only [comp_apply,io.eq_iff] using draw.2 i

private theorem transportOfTests_aux_augmented [Fintype E] [Fintype U] {m : ℕ}
    {v : U → ℂ} (a b : E → U) (o : Fin (n+1) → U) (i : Fin (m+1) → U)
    {P : E → PolygonalPath} {Q : Fin (n+1) → PolygonalPath} {R : Fin (m+1) → PolygonalPath}
    (base : PlaneWall.Drawing (fun e t ↦ if t then b e else a e) v P)
    (outer : PlaneWall.Drawing (DrawingFacts.cycle n) (v ∘ o) Q)
    (inner : PlaneWall.Drawing (DrawingFacts.cycle m) (v ∘ i) R)
    (D D' : Set Sphere) (hd : ClosedDisk D) (hd' : ClosedDisk D') (dis : Disjoint D D')
    (rim : liftPlane (locus (drawingParts Q) ∪ Set.range (v ∘ o)) = frontier D)
    (rim' : liftPlane (locus (drawingParts R) ∪ Set.range (v ∘ i)) = frontier D')
    (sub : liftPlane (locus (drawingParts P) ∪ Set.range v) ⊆ annulus D D')
    (meet : liftPlane (locus (drawingParts P) ∪ Set.range v) ∩ frontier D ⊆
      Set.range (fun j ↦ (v (o j) : Sphere)))
    (meet' : liftPlane (locus (drawingParts P) ∪ Set.range v) ∩ frontier D' ⊆
      Set.range (fun j ↦ (v (i j) : Sphere))) :
    Annulus a b (Sum.elim o i) := by
  have left (z) (j) (h : z ∈ locus (Q j).parts) : (z : Sphere) ∈ frontier D := by
    rw [← rim]
    exact ⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨j,h⟩),rfl⟩
  have right (z) (j) (h : z ∈ locus (R j).parts) : (z : Sphere) ∈ frontier D' := by
    rw [← rim']
    exact ⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨j,h⟩),rfl⟩
  have dl := DrawingFacts.more base.1.1 o outer fun j u h ↦ by
    obtain ⟨k,hk⟩ := meet ⟨⟨_,.inr ⟨u,rfl⟩,rfl⟩,left _ j h⟩
    exact ⟨k,base.1.1 (OnePoint.coe_injective hk)⟩
  have dr := DrawingFacts.more base.1.1 i inner fun j u h ↦ by
    obtain ⟨k,hk⟩ := meet' ⟨⟨_,.inr ⟨u,rfl⟩,rfl⟩,right _ j h⟩
    exact ⟨k,base.1.1 (OnePoint.coe_injective hk)⟩
  have dlr := DrawingFacts.union dl dr fun j k z h ↦ False.elim
    (Set.disjoint_left.mp dis ((DrawingFacts.cap hd).1.frontier_subset (left z j h.1))
      ((DrawingFacts.cap hd').1.frontier_subset (right z k h.2)))
  let A := Sum.elim P (Sum.elim Q R)
  let p := Sum.elim o i
  have drawn := DrawingFacts.union base dlr (by
    rintro e (j|j) z ⟨he,hj⟩
    · obtain ⟨k,hk⟩ := meet ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,he⟩),rfl⟩,left z j hj⟩
      exact ⟨o k,OnePoint.coe_injective hk⟩
    obtain ⟨k,hk⟩ := meet' ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,he⟩),rfl⟩,right z j hj⟩
    exact ⟨i k,OnePoint.coe_injective hk⟩)
  have draw : PlaneWall.Drawing (fun e t ↦
      if t then ends b p (after n) (after m) e else starts a p e) v A := by
    convert drawn using 1
    funext e t
    rcases e with e|j|j <;> cases t <;> rfl
  let X := locus (drawingParts A) ∪ Set.range v
  have enlarge : frontier D ⊆ liftPlane X := by
    rw [← rim]
    apply Set.image_mono
    rintro z (h|⟨j,rfl⟩)
    · obtain ⟨k,hk⟩ := (DrawingFacts.memLocus _).mp h
      exact .inl ((DrawingFacts.memLocus _).mpr ⟨.inr (.inl k),hk⟩)
    exact .inr ⟨o j,rfl⟩
  have enlarge' : frontier D' ⊆ liftPlane X := by
    rw [← rim']
    apply Set.image_mono
    rintro z (h|⟨j,rfl⟩)
    · obtain ⟨k,hk⟩ := (DrawingFacts.memLocus _).mp h
      exact .inl ((DrawingFacts.memLocus _).mpr ⟨.inr (.inr k),hk⟩)
    exact .inr ⟨i j,rfl⟩
  have ub : liftPlane X ⊆ annulus D D' := by
    rintro _ ⟨z,h,rfl⟩
    rcases h with h|h
    · obtain ⟨e,he⟩ := (DrawingFacts.memLocus _).mp h
      rcases e with e|j|j
      · exact sub ⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,he⟩),rfl⟩
      · have l := left _ j he
        exact fun hz ↦ hz.elim l.2 (fun x ↦ Set.disjoint_left.mp dis
          ((DrawingFacts.cap hd).1.frontier_subset l) (interior_subset x))
      have r := right _ j he
      exact fun hz ↦ hz.elim (fun x ↦ Set.disjoint_left.mp dis (interior_subset x)
        ((DrawingFacts.cap hd').1.frontier_subset r)) r.2
    exact sub ⟨z,.inr h,rfl⟩
  have free : Disjoint (interior D) (liftPlane X) :=
    Set.disjoint_left.mpr fun _ h k ↦ ub k (.inl h)
  have free' : Disjoint (interior D') (liftPlane X) :=
    Set.disjoint_left.mpr fun _ h k ↦ ub k (.inr h)
  obtain ⟨faces,hf,_⟩ := planeLocalStructure.2 _ _ _ draw
  obtain ⟨H,side⟩ := DrawingFacts.faces draw hf
  have away (e t) (d) (disk : ClosedDisk d) (no : Disjoint (interior d) (liftPlane X))
      (avoid : ∀ z ∈ locus (A e).parts, (z : Sphere) ∈ frontier d → z ∈ Set.range v) :
      H e t ≠ interior d := by
    apply DrawingFacts.capOff disk ((side e).2 t).2
    intro hx
    have hy : (DrawingFacts.mid (A e) : Sphere) ∈ liftPlane X :=
      ⟨_,.inl ((DrawingFacts.memLocus _).mpr ⟨e,(DrawingFacts.edgeMidpoint draw e).1⟩),rfl⟩
    have hh : (DrawingFacts.mid (A e) : Sphere) ∉ interior d := fun h ↦ Set.disjoint_left.mp no h hy
    obtain ⟨q,hq⟩ := avoid _ (DrawingFacts.edgeMidpoint draw e).1 ((mem_frontier_iff_notMem_interior hx).mpr hh)
    exact (DrawingFacts.off draw e).1 _ hq.symm
  refine transportOfTests_aux_label a b p v A draw H (fun e ↦ (side e).2) _ _
    (DrawingFacts.capSide hd enlarge free) (DrawingFacts.capSide hd' enlarge' free') ?_ ?_ ?_
  · obtain ⟨z,hz⟩ := (DrawingFacts.component (DrawingFacts.cap hd).2.2.2).2.nonempty
    exact fun eq ↦ Set.disjoint_left.mp dis (interior_subset hz) (interior_subset (eq ▸ hz))
  · intro e t
    constructor
    · apply away _ _ D hd free
      intro z hz h
      obtain ⟨k,hk⟩ := meet ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,hz⟩),rfl⟩,h⟩
      exact ⟨o k,OnePoint.coe_injective hk⟩
    apply away _ _ D' hd' free'
    intro z hz h
    obtain ⟨k,hk⟩ := meet' ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,hz⟩),rfl⟩,h⟩
    exact ⟨i k,OnePoint.coe_injective hk⟩
  rintro (j|j)
  · obtain ⟨t,h,k⟩ := DrawingFacts.capUnique hd enlarge free _ Q outer rim j _
      ((side (.inr (.inl j))).2)
    refine ⟨_,h,k,away _ _ _ hd' free' ?_⟩
    exact fun z hz h ↦ False.elim (Set.disjoint_left.mp dis
      ((DrawingFacts.cap hd).1.frontier_subset (left z j hz)) ((DrawingFacts.cap hd').1.frontier_subset h))
  obtain ⟨t,h,k⟩ := DrawingFacts.capUnique hd' enlarge' free' _ R inner rim' j _
    ((side (.inr (.inr j))).2)
  refine ⟨_,h,away _ _ _ hd free ?_,k⟩
  exact fun z hz h ↦ False.elim (Set.disjoint_left.mp dis
    ((DrawingFacts.cap hd).1.frontier_subset h) ((DrawingFacts.cap hd').1.frontier_subset (right z j hz)))

end

section

open PlaneWall

theorem DrawingFacts.draw [Fintype E] (a b : E → U) (v : U → ℂ) (iv : Injective v)
    (C : E → Set Sphere)
    (sh : ∀ e, if a e = b e then Curve (C e) ∧ (v (a e) : Sphere) ∈ C e
       else Arc (C e) (v (a e)) (v (b e)))
    (vertices : ∀ e u, (v u : Sphere) ∈ C e → u = a e ∨ u = b e)
    (meet : ∀ e f, e ≠ f → C e ∩ C f ⊆ Set.range (fun u ↦ (v u : Sphere)))
    (flat : ∀ e, ∃ D, Polygonal D ∧ C e ⊆ D) :
    ∃ P : E → PolygonalPath, PlaneWall.Drawing (fun e t ↦ if t then b e else a e) v P ∧
      (∀ e, liftPlane (locus (P e).parts) = C e) ∧
      liftPlane (locus (drawingParts P) ∪ Set.range v) =
        Set.range (fun u ↦ (v u : Sphere)) ∪ ⋃ e, C e := by
  have pl (e) : ∃ P : PolygonalPath, P.w 0 = v (a e) ∧ P.w P.n = v (b e) ∧
      (if a e = b e then P.Curve else P.Arc (v (a e)) (v (b e))) ∧
      liftPlane (locus P.parts) = C e := by
    obtain ⟨D,h,s⟩ := flat e
    simpa only [iv.eq_iff] using transportOfTests_aux_partition (A := C e) (x := v (a e)) (y := v (b e))
      (by simpa only [iv.eq_iff] using sh e) h s
  choose P hP using pl
  have mem (e) (z : ℂ) : (z : Sphere) ∈ C e ↔ z ∈ locus (P e).parts := by
    rw [← (hP e).2.2.2]
    exact OnePoint.coe_injective.mem_set_image
  have vs (e u) : v u ∈ locus (P e).parts ↔
      u ∈ Set.range (fun t : Bool ↦ if t then b e else a e) := by
    rw [← mem]
    constructor
    · intro h
      rcases vertices e u h with rfl|rfl
      · exact ⟨false,rfl⟩
      exact ⟨true,rfl⟩
    have h := sh e
    rintro ⟨(_|_),rfl⟩
    · change (v (a e) : Sphere) ∈ C e
      split at h
      · exact h.2
      exact (DrawingFacts.arc h).1
    change (v (b e) : Sphere) ∈ C e
    split at h
    · rename_i eq
      rw [← eq]
      exact h.2
    exact (DrawingFacts.arc h).2.1
  refine ⟨P,⟨⟨iv,vs,?_⟩,fun e ↦ ⟨(hP e).1,(hP e).2.1,(hP e).2.2.1⟩⟩,
    fun e ↦ (hP e).2.2.2,?_⟩
  · intro e f ne z hz
    obtain ⟨u,eq⟩ := meet _ _ ne ⟨(mem e z).mpr hz.1,(mem f z).mpr hz.2⟩
    have eq' := OnePoint.coe_injective eq
    exact ⟨u,⟨(vs e u).mp (eq'.symm ▸ hz.1),(vs f u).mp (eq'.symm ▸ hz.2)⟩,eq'⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨z,h|⟨u,rfl⟩,rfl⟩
    · obtain ⟨e,he⟩ := (DrawingFacts.memLocus _).mp h
      exact .inr (Set.mem_iUnion.mpr ⟨e,(mem _ _).mpr he⟩)
    exact .inl ⟨u,rfl⟩
  rintro z (⟨u,rfl⟩|h)
  · exact ⟨_,.inr ⟨u,rfl⟩,rfl⟩
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
  rw [← (hP e).2.2.2] at he
  obtain ⟨x,hx,rfl⟩ := he
  exact ⟨_,.inl ((DrawingFacts.memLocus _).mpr ⟨_,hx⟩),rfl⟩

end

section

open PlaneWall

private theorem transportOfTests_aux_gapDrawing {D : Set Sphere} (disk : ClosedDisk D)
    (v : Fin (n+1) → ℂ) (circ : Circular (frontier D) (fun i ↦ (v i : Sphere))) :
    ∃ Q : Fin (n+1) → PolygonalPath, PlaneWall.Drawing (DrawingFacts.cycle n) v Q ∧
      liftPlane (locus (drawingParts Q) ∪ Set.range v) = frontier D := by
  obtain ⟨_,curve,poly,_⟩ := DrawingFacts.cap disk
  obtain ⟨inj,sub,order⟩ := circ
  have iv : Injective v := fun _ _ h ↦ inj (congrArg (OnePoint.some : ℂ → Sphere) h)
  have mem (i) : (v i : Sphere) ∈ frontier D := sub ⟨i,rfl⟩
  by_cases zero : n = 0
  · subst n
    let _ : Subsingleton (Fin (0+1)) := ⟨fun x y ↦ by omega⟩
    obtain ⟨P,hp,_,e⟩ := DrawingFacts.draw id (next 0) v iv (fun _ ↦ frontier D)
      (fun j ↦ by rw [ite_eq_left (Subsingleton.elim _ _)]; exact ⟨curve,mem j⟩)
      (fun j u _ ↦ .inl (Subsingleton.elim _ _))
      (fun j k ne ↦ (ne (Subsingleton.elim _ _)).elim) (fun _ ↦ ⟨_,poly,Set.Subset.rfl⟩)
    simp only [Set.iUnion_const,Set.union_eq_self_of_subset_left sub] at e
    exact ⟨P,hp,e⟩
  have arcs : ∃ C : Fin (n+1) → Set Sphere,
      (∀ i, Arc (C i) (v i) (v (next n i))) ∧ (⋃ i, C i) = frontier D ∧
      ∀ i j, i ≠ j → C i ∩ C j ⊆ {(v i : Sphere),(v (next n i) : Sphere)} := by
    rcases order with small|⟨C,hc,eq,h⟩
    · have : n = 1 := by omega
      subst n
      obtain ⟨A,B,ha,hb,eq,meet⟩ := transportOfTests_aux_cutLoop curve (mem 0) (mem 1)
        (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (inj h))
      let C : Fin 2 → Set Sphere := fun i ↦ if i = 0 then A else B
      have f : next 1 0 = 1 := by decide
      have g : next 1 1 = 0 := by decide
      refine ⟨C,?_,?_,?_⟩
      · intro i
        fin_cases i
        · simpa [C,f] using ha
        simpa [C,g] using hb
      · ext z
        rw [← eq,Set.mem_iUnion,Fin.exists_fin_two]
        simp [C]
      intro i j ne
      fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
      · simpa [C,f] using meet
      simpa [C,g,Set.inter_comm,Set.pair_comm] using meet
    exact ⟨C,hc,eq,fun i j ne _ h' ↦ (h i j ne h').1⟩
  obtain ⟨C,hc,eq,h⟩ := arcs
  have ne (i) : id i ≠ next n i := fun he ↦ by
    change i = _ at he
    have := DrawingFacts.nextValue i
    omega
  have inc (i j) (hj : (v j : Sphere) ∈ C i) : j = id i ∨ j = next n i := by
    by_cases he : i = j
    · exact .inl he.symm
    have pair := h _ _ he ⟨hj,(DrawingFacts.arc (hc j)).1⟩
    exact pair.imp (fun e ↦ inj e) (fun e ↦ inj e)
  have inter (i j) (hne : i ≠ j) : C i ∩ C j ⊆ Set.range (fun t ↦ (v t : Sphere)) := by
    intro z hz
    rcases h i j hne hz with e|e
    · exact ⟨_,e.symm⟩
    exact ⟨_,(Set.mem_singleton_iff.mp e).symm⟩
  obtain ⟨Q,hq,_,image⟩ := DrawingFacts.draw id (next n) v iv C (fun j ↦ by rw [ite_eq_right (ne j)]; exact hc j)
    inc inter (fun i ↦ ⟨_,poly,eq ▸ Set.subset_iUnion C i⟩)
  rw [eq,Set.union_eq_self_of_subset_left sub] at image
  exact ⟨_,hq,image⟩

end

theorem transportOfTests_aux_annulus [Fintype U] [Fintype E] {m : ℕ}
    (L : Drawing G) (o : Fin (n+1) → U) (i : Fin (m+1) → U)
    (h : transportDrawing L o i) :
    Shared.Transport.Annulus G.head G.tail (Sum.elim o i) := by
  obtain ⟨D,D',⟨hd,hd',dis,poly,sub⟩,co,ci,meet,meet'⟩ := h
  choose v hv using poly.1
  have base : (fun u ↦ (v u : Sphere)) = L.atV := funext fun u ↦ (hv u).symm
  have iv : Injective v := by
    intro u w h
    exact L.atV.injective ((hv u).trans
      ((congrArg (OnePoint.some : ℂ → Sphere) h).trans (hv w).symm))
  have sh (e) : if G.head e = G.tail e then Curve (L.edge e) ∧ (v (G.head e) : Sphere) ∈ L.edge e
       else Arc (L.edge e) (v (G.head e)) (v (G.tail e)) := by
    rw [← hv,← hv]
    have he := L.shape e
    split at he
    · rename_i eq
      rw [ite_eq_left eq.symm]
      rwa [eq] at he
    rename_i ne
    rw [ite_eq_right (Ne.symm ne)]
    exact DrawingFacts.reverse he
  obtain ⟨P,draw,_,im⟩ := DrawingFacts.draw G.head G.tail v iv L.edge sh
    (fun e u hu ↦ (L.vertices e u ((hv u).symm ▸ hu)).symm)
    (by rw [base]; exact L.intersections)
    (fun e ↦ ⟨_,poly.2 e,Set.Subset.rfl⟩)
  rw [base] at im
  change _ = L.image at im
  have out : (fun j ↦ ((v ∘ o) j : Sphere)) = L.atV ∘ o := funext fun j ↦ (hv _).symm
  have inn : (fun j ↦ ((v ∘ i) j : Sphere)) = L.atV ∘ i := funext fun j ↦ (hv _).symm
  obtain ⟨Q,l,hq⟩ := transportOfTests_aux_gapDrawing hd (v ∘ o) (out.symm ▸ co)
  obtain ⟨R,r,hr⟩ := transportOfTests_aux_gapDrawing hd' (v ∘ i) (inn.symm ▸ ci)
  apply transportOfTests_aux_augmented G.head G.tail o i draw l r D D' hd hd' dis hq hr
  · rwa [im]
  · rw [im,meet]
    exact (congrArg Set.range out).symm.subset
  rw [im,meet']
  exact (congrArg Set.range inn).symm.subset

section

open Shared.WallGraph Shared.Traversal
open Shared
open Set

theorem cylindricalGrids_aux_circle {A B : Set Sphere} {x y : Sphere}
    (a : Arc A x y) (b : Arc B x y) (meet : A ∩ B ⊆ {x,y}) : Curve (A ∪ B) := by
  obtain ⟨ca,p,cp,bp,px,py⟩ := annuli_aux_interval a
  obtain ⟨cb,q,cq,bq,qx,qy⟩ := annuli_aux_interval b
  obtain ⟨f,g,cf,cg,fi,gi,z,o,union,inter⟩ := annuli_aux_halves
  have eq : EqOn (f ∘ p) (g ∘ q) (A ∩ B) := by
    intro t ht
    have m : t = x ∨ t = y := meet ht
    rcases m with rfl|rfl
    · rw [comp_apply,comp_apply,px,qx,z]
    rw [comp_apply,comp_apply,py,qy,o]
  have cover : f '' unitInterval ∩ g '' unitInterval ⊆ (f ∘ p) '' (A ∩ B) := by
    intro t ht
    have m : t = f 0 ∨ t = f 1 := inter ht
    rcases m with rfl|rfl
    · exact ⟨_,⟨(DrawingFacts.arc a).1,(DrawingFacts.arc b).1⟩,congrArg f px⟩
    exact ⟨_,⟨(DrawingFacts.arc a).2.1,(DrawingFacts.arc b).2.1⟩,congrArg f py⟩
  obtain ⟨h,c,bij,_⟩ := annuli_aux_glue ca cb (cf.comp_continuousOn cp) (cg.comp_continuousOn cq)
    (fi.bijOn_image.comp bp) (gi.bijOn_image.comp bq) eq cover
  rw [union] at bij
  obtain ⟨e,_⟩ := annuli_aux_homeo (ca.union cb).isCompact c bij
  exact ⟨e.trans (Homeomorph.Set.univ _)⟩

theorem DrawingFacts.ring_contains (L : Drawing G) (e : E) :
    L.atV (G.tail e) ∈ L.edge e ∧ L.atV (G.head e) ∈ L.edge e := by
  have he := L.shape e
  split at he
  · rename_i eq
    exact ⟨he.2,eq ▸ he.2⟩
  exact ⟨(DrawingFacts.arc he).1,(DrawingFacts.arc he).2.1⟩

theorem DrawingFacts.ring_trace (L : Drawing G) (C : Cycle G) (u : U) :
    L.atV u ∈ C.trace L ↔ u ∈ range C.v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rcases DrawingFacts.vertexOnEdge L (C.joins i) u hi with h|h <;> exact ⟨_,h.symm⟩
  rintro ⟨i,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  rcases C.joins i with ⟨e,_⟩|⟨_,e⟩
  · exact e ▸ (DrawingFacts.ring_contains L _).1
  exact e ▸ (DrawingFacts.ring_contains L _).2

theorem DrawingFacts.ring_curve (L : Drawing G) (C : Cycle G) : Curve (C.trace L) := by
  let k := C.last
  let idx (i : ℕ) : Fin (k+1) := ⟨min i k,by omega⟩
  have val (i) (h : i ≤ k) : (idx i).val = i := min_eq_left h
  have last : idx k = Fin.last k := Fin.ext (val _ le_rfl)
  have zero : idx 0 = 0 := Fin.ext (val _ (Nat.zero_le _))
  let p := C.v ∘ idx
  let f := C.e ∘ idx
  have step (i) (hi : i ∈ Ico 0 k) : G.joins (f i) (p i) (p (i+1)) := by
    have eq : next k (idx i) = idx (i+1) := by
      apply Fin.ext
      have := DrawingFacts.nextValue (idx i)
      have := val i hi.2.le
      have := val (i+1) hi.2
      have := hi.2
      omega
    unfold f p Function.comp
    rw [← eq]
    exact C.joins _
  have close : G.joins (f k) (p k) (p 0) := by
    have h := C.joins (idx k)
    have eq : next k (idx k) = idx 0 := by rw [zero,last];simp [next]
    change G.joins (f k) (p k) (C.v (idx 0))
    rw [← eq]
    exact h
  have inj : InjOn p (Icc 0 k) := by
    intro i hi j hj eq
    exact (val _ hi.2).symm.trans ((congrArg Fin.val (C.v.injective eq)).trans (val _ hj.2))
  let A := ⋃ i ∈ Ico 0 k, L.edge (f i)
  have eq : C.trace L = A ∪ L.edge (f k) := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,h⟩ := mem_iUnion.mp hw
      have e : idx i.val = i := Fin.ext (val _ (Nat.le_of_lt_succ i.isLt))
      rcases (show i.val ≤ k from Nat.le_of_lt_succ i.isLt).eq_or_lt with l|l
      · exact .inr (by change w ∈ L.edge (C.e (idx k)); rwa [← l,e])
      exact .inl (mem_iUnion₂.mpr ⟨i.val,⟨Nat.zero_le _,l⟩,by
        change w ∈ L.edge (C.e (idx _)); rwa [e]⟩)
    rintro (h|h)
    · obtain ⟨i,_,h⟩ := mem_iUnion₂.mp h
      exact mem_iUnion.mpr ⟨idx i,h⟩
    exact mem_iUnion.mpr ⟨idx k,h⟩
  rw [eq]
  by_cases small : k = 0
  · have loop : G.tail (f k) = G.head (f k) := by
      rw [small] at close ⊢
      rcases close with ⟨a,b⟩|⟨a,b⟩ <;> exact a.trans b.symm
    have he := L.shape (f k)
    rw [ite_eq_left loop] at he
    have empty : A = ∅ := by simp [A,small]
    rw [empty,empty_union]
    exact he.1
  have lt : 0 < k := Nat.pos_of_ne_zero small
  have ne : p k ≠ p 0 := fun he ↦ small (inj ⟨lt.le,le_rfl⟩ ⟨le_rfl,lt.le⟩ he)
  apply cylindricalGrids_aux_circle (transportOfTests_aux_chain L p f 0 k lt inj step).1 (DrawingFacts.reverse (DrawingFacts.edge L close ne))
  rintro w ⟨h,m⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
  have diff : f i ≠ f k := fun e ↦ hi.2.ne
    ((val _ hi.2.le).symm.trans ((congrArg Fin.val (C.e.injective e)).trans (val _ le_rfl)))
  obtain ⟨u,rfl⟩ := L.intersections _ _ diff ⟨h,m⟩
  rcases DrawingFacts.vertexOnEdge L close _ m with rfl|rfl
  · exact .inr rfl
  exact .inl rfl

end

section

open Shared Shared.WallGraph Shared.Traversal
open Set

theorem DrawingFacts.ring_same {K S T : Set Sphere} (hs : S ∈ components Kᶜ) (ht : T ∈ components Kᶜ)
    {x} (s : x ∈ S) (t : x ∈ T) : S = T := by
  obtain ⟨_,_,rfl⟩ := hs
  obtain ⟨_,_,rfl⟩ := ht
  exact (connectedComponentIn_eq s).trans (connectedComponentIn_eq t).symm

end

section

open Set

/-- A closed arc has distinct endpoints and a connected interior dense in that arc. -/
theorem DrawingFacts.arcFacts {A : Set Sphere} {x y : Sphere} (h : Disk.Arc A x y) :
    x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ IsClosed A ∧ IsPreconnected A ∧
    IsConnected (A \ {x,y}) ∧ closure (A \ {x,y}) = A := by
  obtain ⟨f, hc, hi, rfl, rfl, rfl⟩ := DrawingFacts.param h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by simp
  have closed := ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).image hc).isClosed
  have eq : f '' Set.Icc 0 1 \ {f 0, f 1} = f '' Set.Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, ne⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun he ↦ ne (.inl (congrArg f he.symm))),
        lt_of_le_of_ne ht.2 (fun he ↦ ne (.inr (congrArg f he)))⟩, rfl⟩
    rintro ⟨t, ht, rfl⟩
    have hmem := Set.Ioo_subset_Icc_self ht
    refine ⟨Set.mem_image_of_mem _ hmem, ?_⟩
    rintro (he | he)
    · exact ht.1.ne' (hi hmem h0 he)
    exact ht.2.ne (hi hmem h1 he)
  refine ⟨fun he ↦ zero_ne_one (hi h0 h1 he), Set.mem_image_of_mem _ h0,
    Set.mem_image_of_mem _ h1, closed, isPreconnected_Icc.image _ hc.continuousOn, ?_, ?_⟩
  · rw [eq]
    exact (isConnected_Ioo zero_lt_one).image f hc.continuousOn
  refine le_antisymm (closure_minimal Set.sdiff_subset closed) ?_
  rw [eq, ← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
  exact image_closure_subset_closure_image hc

end
end GroupOptimization.DeltaModularIP.Disk
end
