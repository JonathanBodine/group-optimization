import Challenges.DeltaModularIP.Shared.RegularPatches
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.SparseReadingsAtSeparatedVertices
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReduction
import GroupOptimization.DeltaModularIP.Shared.Detour.Values

/-!
# Regular patches and the regular square (Appendix D.3–D.5)

An oriented graph keeps its edge labels, including parallel edges. Connectivity always refers
to its underlying undirected graph. In a vector on a disjoint union the edge coordinates come
first and the readings second when representing a space with attached readings.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.RegularPatches

open Function Matrix
open scoped Classical

variable {U E F I 𝕜 : Type} [Field 𝕜] {n r ν : ℕ}

/-! ## Regular patches -/

private theorem contractionToGrid_aux_const {α : Sort*} {G : SimpleGraph U}
    (hG : G.Connected) (a : U → α) (step : ∀ u v, G.Adj u v → a u = a v) (u v : U) :
    a u = a v := by
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => rfl
  | cons h _ ih => exact (step _ _ h).trans ih

private theorem readingsUnderPins_aux_factor {V : Type} [AddCommGroup V] [Module 𝕜 V] [Fintype F]
    (f : V →ₗ[𝕜] (F → 𝕜)) (l : V →ₗ[𝕜] 𝕜) (h : ∀ x, f x = 0 → l x = 0) :
    ∃ w : F → 𝕜, ∀ x, w ⬝ᵥ f x = l x := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b,hb⟩ := (l.comp g).exists_extend
  refine ⟨fun i ↦ b (Pi.single i 1),fun x ↦ ?_⟩
  have e : f (g (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))
  have rep : ∑ i, f x i • (Pi.single i 1 : F → 𝕜) = f x := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = b (f x) := by
      conv => rhs; rw [← rep,map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,mul_comm]
    _ = l (g (f.rangeRestrict x)) := LinearMap.congr_fun hb (f.rangeRestrict x)
    _ = l x := sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by rw [map_sub,e,sub_self]))

private theorem readingsUnderPins_aux_sol [Fintype U] [Fintype F]
    {T : Submodule 𝕜 (F → 𝕜)} (P : T →ₗ[𝕜] (U → 𝕜)) (a : U → 𝕜) :
    ∃ w : F → 𝕜, ∀ z : T, w ⬝ᵥ z.val = a ⬝ᵥ P z := by
  apply readingsUnderPins_aux_factor T.subtype ((dotProductBilin 𝕜 𝕜 a).comp P)
  intro z hz
  rw [show z = 0 from Subtype.ext hz,map_zero]

private theorem readingsUnderPins_aux_flat [Fintype U] (H : OrientedGraph U E)
    (hH : H.graph.Connected) (a y : U → 𝕜) (ha : gradient 𝕜 H a = 0)
    (hy : ∑ u, y u = 0) : a ⬝ᵥ y = 0 := by
  obtain ⟨u⟩ := hH.nonempty
  have step (e) : a (H.head e) = a (H.tail e) :=
    sub_eq_zero.mp (congrFun ha e)
  have k (v) : a v = a u := by
    refine contractionToGrid_aux_const hH a ?_ v u
    rintro x z ⟨_,⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩⟩
    · exact (step e).symm
    exact step e
  exact (Finset.sum_congr rfl (fun i _ ↦ congrArg (· * y i) (k i))).trans
    (by rw [← Finset.mul_sum,hy,mul_zero])

omit [Field 𝕜] in
private theorem readingsUnderPins_aux_elim (x : E ⊕ F → 𝕜) :
    Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext i; cases i <;> rfl

private theorem readingsUnderPins_aux_pin [Fintype U] [Fintype F]
    (H : OrientedGraph U E) (T : Submodule 𝕜 (F → 𝕜)) (P : T →ₗ[𝕜] (U → 𝕜))
    (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (hV : Attached H T P V)
    (B : Set F) (hb : CoordinateBasis T B) (z : B → T) (hz : UnitPreimages z) :
    pinOutside V B = X H (Matrix.of fun i ↦ P (z i)) := by
  unfold UnitPreimages at hz
  let N : Matrix B U 𝕜 := Matrix.of fun i ↦ P (z i)
  have value (a : U → 𝕜) (i : B) : (N *ᵥ a) i = a ⬝ᵥ P (z i) := dotProduct_comm _ _
  have test (w : F → 𝕜) (hw : Shared.Binary.restrictCoords 𝕜 Bᶜ w = 0)
      (i : B) : w ⬝ᵥ (z i).val = w i := by
    rw [dotProduct_comm,Shared.Binary.dotProduct_restrictCoords B _ _ hw]
    simp [dotProduct,hz]
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,pin⟩,rfl⟩
    obtain ⟨a,ha,h⟩ := (hV.2.2 (x ∘ Sum.inl) (x ∘ Sum.inr)).mp
      (by rw [readingsUnderPins_aux_elim]; exact hx)
    refine ⟨a,funext ?_⟩
    rintro (e|i)
    · exact congrFun ha.symm e
    exact (value a i).trans ((h (z i)).symm.trans
      (test (x ∘ Sum.inr) (LinearMap.mem_ker.mp pin) i))
  rintro _ ⟨a,rfl⟩
  obtain ⟨w,pin,hw⟩ := Shared.Binary.exists_zero_extension B (N *ᵥ a)
  refine ⟨Sum.elim (gradient 𝕜 H a) w,⟨(hV.2.2 _ _).mpr ⟨a,rfl,?_⟩,LinearMap.mem_ker.mpr pin⟩,?_⟩
  · intro t
    have decomp : (∑ i : B, t.val i • z i) = t := by
      apply hb.1
      funext j
      change (∑ i : B, t.val i • z i : T).val j = t.val j
      simp [Finset.sum_apply,hz]
    have single (i) : w ⬝ᵥ (z i).val = a ⬝ᵥ P (z i) :=
      (test w pin i).trans ((congrFun hw i).trans (value a i))
    rw [← decomp,Submodule.coe_sum,map_sum,dotProduct_sum,dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct_smul,single]
  funext i
  rcases i with e|j
  · rfl
  exact congrFun hw j

open Shared.Binary in
private theorem readingsUnderPins_aux_del [Fintype U] [Fintype F]
    (H : OrientedGraph U E) (T : Submodule 𝕜 (F → 𝕜)) (P : T →ₗ[𝕜] (U → 𝕜))
    (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (hV : Attached H T P V) (Y : Set F) :
    let T_Y := {z : T | ∀ i ∈ Y, z.val i = 0}
    let restrict := fun (z : T) (i : ↥(Yᶜ)) ↦ z.val i
    Set.InjOn restrict T_Y ∧
      ∃ P' : (sect T Yᶜ) →ₗ[𝕜] (U → 𝕜),
        (∀ z ∈ T_Y, ∃ z' : sect T Yᶜ, z'.val = restrict z ∧ P' z' = P z) ∧
        Attached H (sect T Yᶜ) P' (onPositions V Yᶜ) := by
  let S := T ⊓ LinearMap.ker (restrictCoords 𝕜 (Yᶜ)ᶜ)
  let R := restrictCoords 𝕜 Yᶜ
  let f : S →ₗ[𝕜] sect T Yᶜ :=
    (R.comp S.subtype).codRestrict _ (fun x ↦ ⟨x.val,x.property,rfl⟩)
  have inj (x y : T) (hx : ∀ i ∈ Y, x.val i = 0) (hy : ∀ i ∈ Y, y.val i = 0)
      (h : R x = R y) : x = y := by
    ext i
    by_cases hi : i ∈ Y
    · rw [hx i hi,hy i hi]
    exact congrFun h ⟨i,hi⟩
  have pin (x : S) (i) (hi : i ∈ Y) : x.val i = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property.2) ⟨i,by simpa⟩
  have bij : Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun t : T ↦ t.val) (inj ⟨_,x.property.1⟩ ⟨_,y.property.1⟩
        (pin x) (pin y) (congrArg Subtype.val h)))
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := LinearEquiv.ofBijective f bij
  let j : S →ₗ[𝕜] T := Submodule.inclusion inf_le_left
  let P' := (P.comp j).comp e.symm.toLinearMap
  have eval (x) : P' (e x) = P (j x) := by simp [P']
  have test (w : F → 𝕜) (x : S) : w ⬝ᵥ x.val = R w ⬝ᵥ (e x).val :=
    dotProduct_restrictCoords Yᶜ _ _ (LinearMap.mem_ker.mp x.property.2)
  refine ⟨fun x hx y hy h ↦ inj x y hx hy h,P',?_,hV.1,fun z ↦ hV.2.1 (j (e.symm z)),?_⟩
  · intro z hz
    have h : z.val ∈ S := ⟨z.property, LinearMap.mem_ker.mpr
      (funext fun i ↦ hz i (by simpa using i.property))⟩
    exact ⟨e ⟨_,h⟩,rfl,eval _⟩
  intro x w
  constructor
  · rintro ⟨u,hu,eq⟩
    obtain ⟨a,ha,h⟩ := (hV.2.2 (u ∘ Sum.inl) (u ∘ Sum.inr)).mp
      (by rw [readingsUnderPins_aux_elim]; exact hu)
    have hw : R (u ∘ Sum.inr) = w := funext fun i ↦ congrFun eq (.inr i)
    refine ⟨a,(show x = u ∘ Sum.inl from funext fun i ↦ (congrFun eq (.inl i)).symm).trans ha,?_⟩
    intro t
    obtain ⟨z,rfl⟩ := e.surjective t
    rw [← hw,← test,eval]
    exact h (j z)
  rintro ⟨a,rfl,h⟩
  obtain ⟨w₀,hw⟩ := readingsUnderPins_aux_sol P a
  have mem : w - R w₀ ∈ project (Shared.Binary.dual T) Yᶜ := by
    rw [← dual_sectionSpace,mem_dual]
    intro t ht
    obtain ⟨z,hz⟩ := e.surjective ⟨t,ht⟩
    rw [← show (e z).val = t from congrArg Subtype.val hz,dotProduct_comm,sub_dotProduct,h,eval,← test]
    exact sub_eq_zero.mpr (hw (j z)).symm
  obtain ⟨b,hb,he⟩ := mem_project.mp mem
  have ew : R (b + w₀) = w := by rw [map_add,show R b = _ from he,sub_add_cancel]
  refine ⟨Sum.elim (gradient 𝕜 H a) (b + w₀),(hV.2.2 _ _).mpr ⟨a,rfl,?_⟩,?_⟩
  · intro t
    rw [add_dotProduct,hw,dotProduct_comm b,mem_dual.mp hb _ t.property,zero_add]
  funext i
  cases i with
  | inl => rfl
  | inr i => exact congrFun ew i

private theorem readingsUnderPins_aux_dual [Fintype U] [Fintype F] [Fintype E]
    (H : OrientedGraph U E) (T : Submodule 𝕜 (F → 𝕜))
    (P : T →ₗ[𝕜] (U → 𝕜)) (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (hV : Attached H T P V) :
    (∀ x z, Sum.elim x z ∈ dual V ↔
      ∃ hz : z ∈ T, (LinearMap.toMatrix' (gradient 𝕜 H)).transpose *ᵥ x = -P ⟨z, hz⟩) ∧
    ψ H '' (dual V : Set (E ⊕ F → 𝕜)) = Set.range (fun z : T ↦ Sum.elim z.val (P z)) := by
  let D := LinearMap.toMatrix' (gradient 𝕜 H)
  have adj (a : U → 𝕜) (x : E → 𝕜) : gradient 𝕜 H a ⬝ᵥ x = a ⬝ᵥ Dᵀ *ᵥ x := by
    unfold D
    rw [dotProduct_transpose_mulVec,LinearMap.toMatrix'_mulVec,dotProduct_comm]
  have rule (x z) : Sum.elim x z ∈ dual V ↔ ∃ hz : z ∈ T, Dᵀ *ᵥ x = -P ⟨z,hz⟩ := by
    rw [dual_eq,Shared.Binary.mem_dual]
    constructor
    · intro h
      have hz : z ∈ T := by
        rw [← Shared.Binary.dual_dual T,Shared.Binary.mem_dual]
        intro w hw
        have mem : Sum.elim (0 : E → 𝕜) w ∈ V := by
          refine (hV.2.2 _ _).mpr ⟨0,(map_zero _).symm,fun t ↦ ?_⟩
          rw [zero_dotProduct,dotProduct_comm]
          exact Shared.Binary.mem_dual.mp hw _ t.property
        simpa only [sumElim_dotProduct_sumElim,zero_dotProduct,zero_add] using h _ mem
      refine ⟨hz,dotProduct_eq _ _ (fun a ↦ ?_)⟩
      obtain ⟨w,hw⟩ := readingsUnderPins_aux_sol P a
      have he := h _ ((hV.2.2 (gradient 𝕜 H a) w).mpr ⟨a,rfl,hw⟩)
      rw [sumElim_dotProduct_sumElim,adj,show w ⬝ᵥ z = _ from hw ⟨z,hz⟩] at he
      rw [dotProduct_comm _ a,dotProduct_comm _ a,dotProduct_neg]
      exact eq_neg_of_add_eq_zero_left he
    rintro ⟨hz,hz'⟩ y hy
    obtain ⟨a,ha,hw⟩ := (hV.2.2 (y ∘ Sum.inl) (y ∘ Sum.inr)).mp
      (by rw [readingsUnderPins_aux_elim]; exact hy)
    change y ∘ Sum.inl = gradient 𝕜 H a at ha
    rw [← readingsUnderPins_aux_elim y,ha,sumElim_dotProduct_sumElim,adj,hz',
      dotProduct_neg,show _ ⬝ᵥ z = _ from hw ⟨z,hz⟩,neg_add_cancel]
  refine ⟨rule,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨hz,eq⟩ := (rule (y ∘ Sum.inl) (y ∘ Sum.inr)).mp
      (by rw [readingsUnderPins_aux_elim]; exact hy)
    refine ⟨⟨_,hz⟩,?_⟩
    change Sum.elim _ _ = Sum.elim _ (-(Dᵀ *ᵥ _))
    rw [eq,neg_neg]
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,hx⟩ := readingsUnderPins_aux_factor (gradient 𝕜 H)
    (dotProductBilin 𝕜 𝕜 (-P z)) (fun a ha ↦ by
      change -P z ⬝ᵥ a = 0
      rw [neg_dotProduct,dotProduct_comm,readingsUnderPins_aux_flat H hV.1 a _ ha (hV.2.1 z),neg_zero])
  have eq : Dᵀ *ᵥ x = -P z := by
    apply dotProduct_eq
    intro a
    rw [dotProduct_comm,← adj,dotProduct_comm]
    exact hx a
  refine ⟨Sum.elim x z.val,(rule _ _).mpr ⟨z.property,eq⟩,?_⟩
  change Sum.elim z.val (-(Dᵀ *ᵥ x)) = _
  rw [eq,neg_neg]

/-- Lemma D.3 (Readings under pins). Pinning to a basis gives unit preimage readings. Deleting Y
gives P′(z|Yᶜ) = Pz for z ∈ T with z|Y = 0. ψ maps V⊥ = {(x,z) | z ∈ T, ∇ᵀx = −Pz} onto the chart's
row space. (∇a,w) ∈ V iff every part's equations hold. For each a, solve each part independently. -/
theorem readingsUnderPins {U E F 𝕜 : Type} [Field 𝕜] [Fintype U] [Fintype E] [Fintype F]
    (H : OrientedGraph U E) (T : Submodule 𝕜 (F → 𝕜))
    (P : T →ₗ[𝕜] (U → 𝕜)) (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (hV : Attached H T P V) :
    (∀ (B : Set F), CoordinateBasis T B → ∀ z : B → T, UnitPreimages z →
      pinOutside V B = X H (Matrix.of fun i ↦ P (z i))) ∧
    (∀ Y : Set F,
      let T_Y := {z : T | ∀ i ∈ Y, z.val i = 0}
      let restrict := fun (z : T) (i : ↥(Yᶜ)) ↦ z.val i
      Set.InjOn restrict T_Y ∧
      ∃ P' : (sect T Yᶜ) →ₗ[𝕜] (U → 𝕜),
        (∀ z ∈ T_Y, ∃ z' : sect T Yᶜ, z'.val = restrict z ∧ P' z' = P z) ∧
        Attached H (sect T Yᶜ) P' (onPositions V Yᶜ)) ∧
    ((∀ x z, Sum.elim x z ∈ dual V ↔
        ∃ hz : z ∈ T, (LinearMap.toMatrix' (gradient 𝕜 H)).transpose *ᵥ x = -P ⟨z, hz⟩) ∧
      ψ H '' (dual V : Set (E ⊕ F → 𝕜)) = Set.range (fun z : T ↦ Sum.elim z.val (P z))) ∧
    (∀ parts, PartDecomposition T parts →
      (∀ a w, Sum.elim (gradient 𝕜 H a) w ∈ V ↔
        ∀ Q ∈ parts, ∀ z : T, support z.val ⊆ Q →
          (fun i : Q ↦ w i) ⬝ᵥ (fun i ↦ z.val i) = a ⬝ᵥ P z) ∧
      ∀ a, ∀ Q ∈ parts, ∃ w : Q → 𝕜, ∀ z : T, support z.val ⊆ Q →
        w ⬝ᵥ (fun i ↦ z.val i) = a ⬝ᵥ P z) := by
  have hH := hV.1
  refine ⟨readingsUnderPins_aux_pin H T P V hV,readingsUnderPins_aux_del H T P V hV,
    readingsUnderPins_aux_dual H T P V hV,?_⟩
  intro parts hp
  have restrict (Q : Set F) (z : T) (hz : support z.val ⊆ Q) (w : F → 𝕜) :
      (fun i : Q ↦ w i) ⬝ᵥ (fun i ↦ z.val i) = w ⬝ᵥ z.val := by
    refine (Shared.Binary.dotProduct_restrictCoords Q w z.val ?_).symm
    exact funext fun i ↦ by_contra fun h ↦ i.property (hz (show i.val ∈ support z.val from h))
  constructor
  · intro a w
    rw [hV.2.2]
    constructor
    · rintro ⟨b,hb,h⟩ Q _ z hz
      change gradient 𝕜 H a = gradient 𝕜 H b at hb
      rw [restrict Q z hz,h]
      have zero := readingsUnderPins_aux_flat H hH (a-b) (P z) (by rw [map_sub,hb,sub_self]) (hV.2.1 z)
      rw [sub_dotProduct] at zero
      exact (sub_eq_zero.mp zero).symm
    intro h
    refine ⟨a,rfl,fun z ↦ ?_⟩
    let u := fun Q : ↥parts ↦ (⟨Q.val.indicator z.val,hp.2 _ Q.property _ z.property⟩ : T)
    have sum : ∑ Q, u Q = z := by
      ext i
      obtain ⟨Q,⟨hQ,hi⟩,uniq⟩ := hp.1.2 i
      rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_eq_single (⟨Q,hQ⟩ : ↥parts)]
      · exact Set.indicator_of_mem hi _
      · intro R _ ne
        exact Set.indicator_of_notMem (show i ∉ R.val from fun h ↦ ne
          (Subtype.ext (uniq _ ⟨R.property,h⟩))) _
      simp
    rw [← sum,Submodule.coe_sum,map_sum,dotProduct_sum,dotProduct_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have sub : support (u Q).val ⊆ Q.val := Set.support_indicator_subset ..
    exact (restrict _ _ sub _).symm.trans (h Q.val Q.property _ sub)
  intro a Q _
  obtain ⟨w,h⟩ := readingsUnderPins_aux_sol P a
  exact ⟨fun i ↦ w i,fun z hz ↦ (restrict _ _ hz _).trans (h z)⟩

section
open Shared Shared.Wall Shared.Tracks Shared.Detour
open Shared.Relations

variable {r : ℕ} {l : Link r} {w : Bits (Site r)}

/-- Parity ensures that neither omitted corner lies on a vertical link. -/
private theorem connectivityOfWalls_aux_verticalAt {x y : ℕ} (left : 1 ≤ x) (right : x ≤ 2*r)
    (low : 1 ≤ y) (high : y < r) (odd : (x+y)%2 = 1) :
    ∃ e : Link r, col (lo r e) = x ∧ col (hi r e) = x ∧
      Tracks.row (lo r e) = y ∧ Tracks.row (hi r e) = y+1 := by
  have a : Shared.Tracks.Point r x y := by unfold Shared.Tracks.Point; omega
  have b : Shared.Tracks.Point r x (y+1) := by
    unfold Shared.Tracks.Point
    split_ifs <;> omega
  obtain ⟨P,px,py⟩ := (Shared.Tracks.wallPoints r).2.1 _ _ a
  obtain ⟨Q,qx,qy⟩ := (Shared.Tracks.wallPoints r).2.1 _ _ b
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r P Q).mpr (.inr ⟨px.trans qx.symm,by omega,by omega⟩)
  exact ⟨e,px,qx,py,qy⟩

/-- A horizontal segment works if the missing link does not lie on it. -/
private theorem connectivityOfWalls_aux_segment (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (P Q : Site r) (level : Tracks.row P = Tracks.row Q)
    (avoid : Tracks.row (lo r l) ≠ Tracks.row P ∨ Tracks.row (hi r l) ≠ Tracks.row P ∨
      col (lo r l) < min (col P) (col Q) ∨ max (col P) (col Q) < col (hi r l)) :
    w P = w Q := by
  let S := {T : Site r | Tracks.row T = Tracks.row P ∧ min (col P) (col Q) ≤ col T ∧
    col T ≤ max (col P) (col Q)}
  refine wallLine r P Q S w level (fun _ h a b ↦ ⟨h,a,b⟩) ?_
  intro e he he'
  apply flat
  rintro rfl
  simp only [S,Set.mem_ofPred_eq] at he he'
  omega

private theorem connectivityOfWalls_aux_bypassVertical (size : 2 ≤ r)
    (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (level : Tracks.row (lo r l)+1 = Tracks.row (hi r l)) : w (lo r l) = w (hi r l) := by
  have low := ((Shared.Tracks.wallPoints r).1 (lo r l)).2.2.1
  have high := ((Shared.Tracks.wallPoints r).1 (hi r l)).2.2.2.1
  obtain ⟨x,hx,ux,odd,ne⟩ : ∃ x, 1 ≤ x ∧ x ≤ 2*r ∧ (x+Tracks.row (lo r l))%2 = 1 ∧
      x ≠ col (lo r l) := by
    by_cases h : Tracks.row (lo r l)%2 = 0
    · by_cases c : col (lo r l) = 1
      · exact ⟨3,by omega,by omega,by omega,by omega⟩
      exact ⟨1,by omega,by omega,by omega,by omega⟩
    by_cases c : col (lo r l) = 2
    · exact ⟨4,by omega,by omega,by omega,by omega⟩
    exact ⟨2,by omega,by omega,by omega,by omega⟩
  obtain ⟨e,ex,_,ey,ey'⟩ := connectivityOfWalls_aux_verticalAt (r := r) hx ux low (by omega) odd
  have other : e ≠ l := by rintro rfl; omega
  exact (connectivityOfWalls_aux_segment flat _ _ ey.symm (by omega)).trans
    ((flat e other).trans (connectivityOfWalls_aux_segment flat _ _ (ey'.trans level) (by omega)))

/-- The extreme vertical links between consecutive rows cover all columns
except the first or the last. At a boundary row this is the omitted corner. -/
private theorem connectivityOfWalls_aux_chooseRows {x y : ℕ} (size : 2 ≤ r) (p : Shared.Tracks.Point r x y)
    (q : Shared.Tracks.Point r (x+1) y) :
    ∃ t, 1 ≤ t ∧ t < r ∧ (y = t ∨ y = t+1) ∧
      1+t%2 ≤ x ∧ x+1 ≤ 2*r-1+t%2 := by
  unfold Shared.Tracks.Point at p q
  by_cases up : y < r ∧ 1+y%2 ≤ x ∧ x+1 ≤ 2*r-1+y%2
  · exact ⟨y,p.2.2.1,up.1,.inl rfl,up.2⟩
  refine ⟨y-1,?_⟩
  split_ifs at p q <;> omega

private theorem connectivityOfWalls_aux_bypassHorizontal (size : 2 ≤ r)
    (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (next : col (lo r l)+1 = col (hi r l)) (level : Tracks.row (lo r l) = Tracks.row (hi r l)) :
    w (lo r l) = w (hi r l) := by
  have right := (Shared.Tracks.wallPoints r).1 (hi r l)
  rw [← next,← level] at right
  obtain ⟨t,ht,ut,rows,leftCol,rightCol⟩ :=
    connectivityOfWalls_aux_chooseRows size ((Shared.Tracks.wallPoints r).1 (lo r l)) right
  obtain ⟨a,ax,ax',ay,ay'⟩ := connectivityOfWalls_aux_verticalAt (r := r) (x := 1+t%2) (by omega) (by omega)
    ht ut (by omega)
  obtain ⟨b,bx,bx',by₁,by₂⟩ := connectivityOfWalls_aux_verticalAt (r := r) (x := 2*r-1+t%2) (by omega) (by omega)
    ht ut (by omega)
  have edgeA := flat a (by rintro rfl; omega)
  have edgeB := flat b (by rintro rfl; omega)
  rcases rows with up | down
  · calc
      w (lo r l) = w (lo r a) := connectivityOfWalls_aux_segment flat _ _ (by omega) (by omega)
      _ = w (hi r a) := edgeA
      _ = w (hi r b) := connectivityOfWalls_aux_segment flat _ _ (by omega) (by omega)
      _ = w (lo r b) := edgeB.symm
      _ = w (hi r l) := connectivityOfWalls_aux_segment flat _ _ (by omega) (by omega)
  calc
    w (lo r l) = w (hi r a) := connectivityOfWalls_aux_segment flat _ _ (by omega) (by omega)
    _ = w (lo r a) := edgeA.symm
    _ = w (lo r b) := connectivityOfWalls_aux_segment flat _ _ (by omega) (by omega)
    _ = w (hi r b) := edgeB
    _ = w (hi r l) := connectivityOfWalls_aux_segment flat _ _ (by omega) (by omega)

private theorem connectivityOfWalls_aux_bypass (r : ℕ) (l : Link r) (size : 2 ≤ r) :
    Bypass (lo r) (hi r) l := by
  by_cases tall : 10 ≤ r
  · exact wallBypass r l tall
  intro w step P _ Q _
  have flat (e : Link r) (ne : e ≠ l) : w (lo r e) = w (hi r e) :=
    step ⟨e,ne⟩ (Set.mem_univ _) (Set.mem_univ _)
  have all (e : Link r) : w (lo r e) = w (hi r e) := by
    by_cases eq : e = l
    · subst e
      rcases (wallSteps r (lo r l) (hi r l)).mp ⟨l,rfl,rfl⟩ with ⟨x,y⟩ | ⟨_,y,_⟩
      · exact connectivityOfWalls_aux_bypassHorizontal size flat x y
      exact connectivityOfWalls_aux_bypassVertical size flat y
    exact flat e eq
  obtain ⟨a,b,c,d,_⟩ := (Shared.Tracks.wallPoints r).1 P
  obtain ⟨a',b',c',d',_⟩ := (Shared.Tracks.wallPoints r).1 Q
  exact Perimeter.rectTied r 1 (2*r) 1 r le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl
    w (fun e _ _ ↦ all e) P ⟨a,b,c,d⟩ Q ⟨a',b',c',d'⟩

private theorem connectivityOfWalls_aux_locs (r : ℕ) :
    ∃ f : Site r ≃ WallVertex r,
      ∀ P, coords (f P).val = (col P,Tracks.row P) := by
  have mk (P : Site r) : ∃ v : WallVertex r, coords v.val = (col P,Tracks.row P) := by
    obtain ⟨a,b,c,d,e,h⟩ := (Shared.Tracks.wallPoints r).1 P
    let v : Point (2*r) r := (⟨col P - 1,by omega⟩,⟨Tracks.row P - 1,by omega⟩)
    have eq : coords v = (col P,Tracks.row P) := Prod.ext (Nat.sub_add_cancel a) (Nat.sub_add_cancel c)
    refine ⟨⟨v,?_⟩,eq⟩
    change coords v ≠ _ ∧ coords v ≠ _
    rw [eq]
    simp only [ne_eq,Prod.mk.injEq]
    exact ⟨e,fun ⟨hx,hy⟩ ↦ h ⟨hy,hx⟩⟩
  choose f hf using mk
  have inj : Injective f := by
    intro P Q h
    have eq := (hf P).symm.trans ((congrArg (fun v : WallVertex r ↦ coords v.val) h).trans (hf Q))
    exact (Shared.Tracks.wallPoints r).2.2 _ _ (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have surj : Surjective f := by
    intro v
    obtain ⟨e,h⟩ := v.property
    have p : Shared.Tracks.Point r (coords v.val).1 (coords v.val).2 := by
      unfold Shared.Tracks.Point
      simp only [coords,ne_eq,Prod.mk.injEq] at e h ⊢
      exact ⟨by omega,by omega,by omega,by omega,e,fun ⟨a,b⟩ ↦ h ⟨b,a⟩⟩
    obtain ⟨P,hx,hy⟩ := (Shared.Tracks.wallPoints r).2.1 _ _ p
    have eq := hf P
    rw [hx,hy,Prod.mk.eta] at eq
    refine ⟨P,Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
      simp only [coords,Prod.mk.injEq] at eq <;> omega
  exact ⟨Equiv.ofBijective _ ⟨inj,surj⟩,hf⟩

private theorem connectivityOfWalls_aux_adj (f : Site r ≃ WallVertex r)
    (hf : ∀ P, coords (f P).val = (col P,Tracks.row P)) (e : Link r) :
    (wall r).graph.Adj (f (lo r e)) (f (hi r e)) := by
  have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
  have edge : (f (lo r e),f (hi r e)) ∈ wallEdges r := by
    have h := hf (lo r e)
    have h' := hf (hi r e)
    simp only [coords,Prod.mk.injEq] at h h'
    simp only [wallEdges,gridSteps,Set.mem_ofPred_eq,Fin.ext_iff,coords,Nat.odd_iff]
    omega
  refine ⟨fun eq ↦ ?_,Or.inl ⟨⟨_,edge⟩,rfl,rfl⟩⟩
  rw [f.injective eq] at step
  omega

private theorem connectivityOfWalls_aux_inj (f : Site r ≃ WallVertex r) :
    Injective (fun e : Link r ↦ s(f (lo r e),f (hi r e))) := by
  intro e l eq
  simp only [Sym2.eq_iff,f.injective.eq_iff] at eq
  rcases e with ⟨⟨i,j⟩|⟨i,j⟩,he⟩ <;> rcases l with ⟨⟨k,t⟩|⟨k,t⟩,hl⟩ <;>
    simp [lo,hi,Shared.Interior.left,Shared.Interior.right,
      Subtype.ext_iff,Fin.ext_iff] at eq ⊢ <;> omega

private theorem connectivityOfWalls_aux_delete (hr : 2 ≤ r) (e : Sym2 (WallVertex r)) :
    ((wall r).graph.deleteEdges {e}).Connected := by
  obtain ⟨f,hf⟩ := connectivityOfWalls_aux_locs r
  obtain ⟨P,_,_⟩ := (Shared.Tracks.wallPoints r).2.1 2 1 (by
    unfold Shared.Tracks.Point; omega)
  let G := (wall r).graph.deleteEdges {e}
  let : Nonempty (WallVertex r) := ⟨f P⟩
  refine ⟨?_⟩
  intro u v
  let w := fun Q ↦ if G.Reachable u (f Q) then (1 : ZMod 2) else 0
  have step (l : Link r) (ne : s(f (lo r l),f (hi r l)) ≠ e) :
      w (lo r l) = w (hi r l) := by
    have h : G.Adj (f (lo r l)) (f (hi r l)) :=
      (SimpleGraph.deleteEdges_adj).mpr ⟨connectivityOfWalls_aux_adj f hf l,ne⟩
    have hiff : G.Reachable u (f (lo r l)) ↔ G.Reachable u (f (hi r l)) :=
      ⟨fun x ↦ x.trans h.reachable,fun x ↦ x.trans h.symm.reachable⟩
    simp only [w,hiff]
  have same (A B : Site r) : w A = w B := by
    by_cases hit : ∃ l : Link r, s(f (lo r l),f (hi r l)) = e
    · obtain ⟨l,rfl⟩ := hit
      exact connectivityOfWalls_aux_bypass r l hr w
        (fun t _ _ ↦ step t.val (fun eq ↦ t.property (connectivityOfWalls_aux_inj f eq)))
        A trivial B trivial
    obtain ⟨a,b,c,d,_⟩ := (Shared.Tracks.wallPoints r).1 A
    obtain ⟨a',b',c',d',_⟩ := (Shared.Tracks.wallPoints r).1 B
    exact Perimeter.rectTied r 1 (2*r) 1 r le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl
      w (fun t _ _ ↦ step t (fun eq ↦ hit ⟨t,eq⟩)) A ⟨a,b,c,d⟩ B ⟨a',b',c',d'⟩
  have eq := same (f.symm u) (f.symm v)
  simp only [w,Equiv.apply_symm_apply] at eq
  by_contra h
  have hn : ¬ G.Reachable u v := h
  rw [ite_eq_left (show G.Reachable u u from .rfl),ite_eq_right hn] at eq
  exact one_ne_zero eq

end

/-- Lemma D.4 (Connectivity of walls). The minimum degree of the elementary wall is
at least two and deleting any one edge leaves a connected graph. -/
theorem connectivityOfWalls (r : ℕ) (hr : 2 ≤ r) :
    (∀ u, 2 ≤ (wall r).graph.degree u) ∧
    ∀ e ∈ (wall r).graph.edgeSet, ((wall r).graph.deleteEdges {e}).Connected := by
  refine ⟨?_,fun e _ ↦ connectivityOfWalls_aux_delete hr e⟩
  obtain ⟨f,hf⟩ := connectivityOfWalls_aux_locs r
  obtain ⟨P,hp,_⟩ := (Shared.Tracks.wallPoints r).2.1 2 1 (by
    unfold Shared.Tracks.Point; omega)
  obtain ⟨Q,hq,_⟩ := (Shared.Tracks.wallPoints r).2.1 3 1 (by
    unfold Shared.Tracks.Point; omega)
  let : Nontrivial (WallVertex r) := ⟨f P,f Q,fun h ↦ by rw [f.injective h] at hp; omega⟩
  intro u
  obtain ⟨v,h⟩ := (connectivityOfWalls_aux_delete hr s(u,u)).preconnected.exists_adj_of_nontrivial u
  obtain ⟨w,h'⟩ := (connectivityOfWalls_aux_delete hr s(u,v)).preconnected.exists_adj_of_nontrivial u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.one_lt_card.mpr ⟨v,by simpa using (SimpleGraph.deleteEdges_adj.mp h).1,
    w,by simpa using (SimpleGraph.deleteEdges_adj.mp h').1,
    fun e ↦ (SimpleGraph.deleteEdges_adj.mp h').2 (by rw [e]; rfl)⟩

private theorem contractionToGrid_aux_step (e : GridEdge ν) :
    e.val.1 ≠ e.val.2 ∧ (e.val.2,e.val.1) ∉ gridSteps ν ν := by
  have len (x y : Grid ν) (p : (x,y) ∈ gridSteps ν ν) :
      x.1.val + x.2.val + 1 = y.1.val + y.2.val := by
    rcases p with ⟨h,h'⟩|⟨h,h'⟩ <;> dsimp at h h' <;> omega
  obtain ⟨⟨x,y⟩,he⟩ := e
  change x ≠ y ∧ (y,x) ∉ gridSteps ν ν
  have l := len x y he
  constructor
  · intro h; rw [h] at l; omega
  intro h
  have := len y x h
  omega

private theorem contractionToGrid_aux_label [Fintype U]
    (H : OrientedGraph U E) (B : Grid ν → Set U) (part : GridPartition H.graph B)
    (N : Matrix I U 𝕜) (a : U → 𝕜) (b : Grid ν → 𝕜)
    (eq : ∀ g, ∀ u ∈ B g, a u = b g) :
    N *ᵥ a = contracted N B *ᵥ b := by
  have bij : Bijective (fun p : Σ g, ↥(B g) ↦ p.2.val) := by
    constructor
    · rintro ⟨g,u,hu⟩ ⟨h,v,hv⟩ (rfl : u = v)
      obtain rfl : g = h := by_contra fun ne ↦ Set.disjoint_left.mp (part.1.1 ne) hu hv
      rfl
    intro u
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (show u ∈ ⋃ g, B g by rw [part.2]; trivial)
    exact ⟨⟨g,u,hg⟩,rfl⟩
  funext i
  change (∑ u, N i u * a u) = ∑ g, (∑ v : B g, N i v) * b g
  rw [← Equiv.sum_comp (Equiv.ofBijective _ bij) (fun u ↦ N i u * a u),Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ congrArg (N i u.val * ·) (eq g _ u.property)

/-- In the projection of D.5(1), the pinned set contains only internal edges.
The chosen crossing edges survive and each reading retains its original label. -/
private theorem contractionToGrid_aux_keep [Fintype U] (H : OrientedGraph U E)
    (N : Matrix I U 𝕜) (B : Grid ν → Set U) (part : GridPartition H.graph B)
    (rev : GridEdge ν → Bool) (contract : ContractToGrid H N B (orient (gridSteps ν ν) rev)) :
    ∃ (Y : Set (E ⊕ I)) (f : GridEdge ν ⊕ I ↪ ↥(Yᶜ)),
      (∀ i, (f (.inr i)).val = .inr i) ∧
      (sect (X H N) Yᶜ).map (read 𝕜 f) = X (orient (gridSteps ν ν) rev) (contracted N B) := by
  obtain ⟨f,ends,result⟩ := contract
  let G := orient (gridSteps ν ν) rev
  let S := {e | ∃ g, H.tail e ∈ B g ∧ H.head e ∈ B g}
  let F := Sum.map f (id : I → I)
  let Y : Set (E ⊕ I) := Sum.inl '' S
  have injF : Injective F := Sum.map_injective.mpr ⟨f.injective,injective_id⟩
  have off : ∀ i, F i ∈ Yᶜ := by
    intro i
    change F i ∉ Y
    revert i
    rintro (e|i) ⟨x,⟨g,ht,hh⟩,eq⟩
    · change Sum.inl x = (Sum.inl (f e) : E ⊕ I) at eq
      obtain rfl := Sum.inl.inj eq
      have ne := (contractionToGrid_aux_step e).1
      have eq₁ : G.tail e = g :=
        by_contra fun h ↦ Set.disjoint_left.mp (part.1.1 h) (ends e).1 ht
      have eq₂ : G.head e = g :=
        by_contra fun h ↦ Set.disjoint_left.mp (part.1.1 h) (ends e).2 hh
      have same := eq₁.trans eq₂.symm
      simp only [G,orient] at same
      split_ifs at same <;> exact ne (by first | exact same | exact same.symm)
    contradiction
  refine ⟨Y,⟨fun i ↦ ⟨F i, off i⟩,fun _ _ eq ↦ injF (congrArg Subtype.val eq)⟩,
    fun i ↦ rfl,?_⟩
  rw [sect,compl_compl,proj,← Submodule.map_comp]
  change (X H N ⊓ LinearMap.ker (Shared.Binary.restrictCoords 𝕜 Y)).map
    (read 𝕜 F) = X G (contracted N B)
  · have ker : LinearMap.ker (Shared.Binary.restrictCoords 𝕜 Y) =
        LinearMap.ker (read 𝕜 (fun e : S ↦ (Sum.inl e.val : E ⊕ I))) := by
      ext x
      rw [LinearMap.mem_ker,LinearMap.mem_ker]
      constructor
      · exact fun h ↦ funext fun e ↦ congrFun h ⟨_,e,e.property,rfl⟩
      intro h
      funext i
      obtain ⟨_,e,he,rfl⟩ := i
      exact congrFun h ⟨e,he⟩
    rw [ker]
    exact result

set_option maxHeartbeats 600000 in
private theorem contractionToGrid_aux_contract [Fintype U] (H : OrientedGraph U E)
    (N : Matrix I U 𝕜) (B : Grid ν → Set U) (part : GridPartition H.graph B) :
    ∃ rev : GridEdge ν → Bool,
      let G := orient (gridSteps ν ν) rev
      (∃ (Y : Set (E ⊕ I)) (f : GridEdge ν ⊕ I ↪ ↥(Yᶜ)),
        (∀ i, (f (.inr i)).val = .inr i) ∧
        (sect (X H N) Yᶜ).map (read 𝕜 f) = X G (contracted N B)) ∧
      ContractToGrid H N B G := by
  choose q hq using fun u : U ↦ Set.mem_iUnion.mp (show u ∈ ⋃ g, B g by rw [part.2]; trivial)
  have label (g u) (h : u ∈ B g) : q u = g :=
    by_contra fun ne ↦ Set.disjoint_left.mp (part.1.1 ne) (hq u) h
  have pick (e : GridEdge ν) : ∃ (b : Bool) (x : E),
      q (H.tail x) = (if b then e.val.2 else e.val.1) ∧
      q (H.head x) = (if b then e.val.1 else e.val.2) := by
    have adj : (grid ν).Adj e.val.1 e.val.2 :=
      ⟨(contractionToGrid_aux_step e).1,Or.inl ⟨e,rfl,rfl⟩⟩
    obtain ⟨u,hu,v,hv,_,h⟩ := part.1.2.2 _ _ adj
    rcases h with ⟨x,rfl,rfl⟩|⟨x,rfl,rfl⟩
    · exact ⟨false,x,label _ _ hu,label _ _ hv⟩
    exact ⟨true,x,label _ _ hv,label _ _ hu⟩
  choose rev f hf using pick
  let G := orient (gridSteps ν ν) rev
  have ends (e) : H.tail (f e) ∈ B (G.tail e) ∧ H.head (f e) ∈ B (G.head e) :=
    ⟨(show q _ = G.tail e from (hf e).1) ▸ hq _, (show q _ = G.head e from (hf e).2) ▸ hq _⟩
  have inj : Injective f := by
    intro e l he
    have h := hf e
    rw [he] at h
    have p := h.1.symm.trans (hf l).1
    have t := h.2.symm.trans (hf l).2
    have bad : e.val.1 = l.val.2 → e.val.2 = l.val.1 → False := by
      intro h1 h2
      apply (contractionToGrid_aux_step e).2
      rw [h1,h2]
      exact l.property
    split_ifs at p t <;> first | exact Subtype.ext (Prod.ext p t)
                                | exact Subtype.ext (Prod.ext t p)
                                | exact (bad p t).elim | exact (bad t p).elim
  let S := {e | ∃ g, H.tail e ∈ B g ∧ H.head e ∈ B g}
  let P := X H N ⊓ LinearMap.ker (read 𝕜 (fun e : S ↦ Sum.inl e.val))
  let F := Sum.map f (id : I → I)
  have result : P.map (read 𝕜 F) = X G (contracted N B) := by
    have calcEq (a : U → 𝕜) (b : Grid ν → 𝕜) (h : ∀ g, ∀ u ∈ B g, a u = b g) :
        read 𝕜 F (Sum.elim (gradient 𝕜 H a) (N *ᵥ a)) =
          Sum.elim (gradient 𝕜 G b) (contracted N B *ᵥ b) := by
      funext x
      cases x with
      | inl e =>
        change a (H.head (f e)) - a (H.tail (f e)) = b (G.head e) - b (G.tail e)
        rw [h _ _ (ends e).1,h _ _ (ends e).2]
      | inr i => exact congrFun (contractionToGrid_aux_label H B part N a b h) i
    apply le_antisymm
    · rintro _ ⟨_,⟨⟨a,rfl⟩,pin⟩,rfl⟩
      have step (g e) (ht : H.tail e ∈ B g) (hh : H.head e ∈ B g) :
          a (H.tail e) = a (H.head e) :=
        (sub_eq_zero.mp (show a (H.head e) - a (H.tail e) = 0 from
          congrFun (LinearMap.mem_ker.mp pin) ⟨e,g,ht,hh⟩)).symm
      let u := fun g ↦ Classical.choice (part.1.2.1 g).nonempty
      refine ⟨fun g ↦ a (u g), (calcEq a _ ?_).symm⟩
      intro g x hx
      apply contractionToGrid_aux_const (part.1.2.1 g) (fun y ↦ a y.val) _ ⟨x,hx⟩ (u g)
      rintro ⟨y,hy⟩ ⟨z,hz⟩ ⟨_,h⟩
      change (∃ e, H.tail e = y ∧ H.head e = z) ∨ (∃ e, H.tail e = z ∧ H.head e = y) at h
      rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
      · exact step g e hy hz
      exact (step g e hz hy).symm
    rintro _ ⟨b,rfl⟩
    refine ⟨_,⟨⟨b ∘ q,rfl⟩,LinearMap.mem_ker.mpr ?_⟩,
      calcEq _ b (fun g u h ↦ congrArg b (label g u h))⟩
    funext e
    obtain ⟨g,ht,hh⟩ := e.property
    change b (q (H.head e)) - b (q (H.tail e)) = 0
    rw [label _ _ ht,label _ _ hh,sub_self]
  have contract : ContractToGrid H N B G := ⟨⟨f,inj⟩,ends,result⟩
  exact ⟨rev,contractionToGrid_aux_keep H N B part rev contract,contract⟩

private theorem contractionToGrid_aux_disjoint (d : WallEdge r → ℕ)
    (R : Grid ν → Set (WallVertex r)) (hR : Admissible (wall r).graph R) (k : Kept d) :
    Pairwise (fun g h ↦ Disjoint (lifted R k g) (lifted R k h)) := by
  intro g h ne
  apply Set.disjoint_left.mpr
  rintro (u|⟨e,j⟩) hu hv
  · exact Set.disjoint_left.mp (hR.1 ne) hu hv
  exact Set.disjoint_left.mp (hR.1 ne) hu.2.2 hv.2.2

open Shared.BoxGrid Shared.Subdivision in
set_option maxHeartbeats 600000 in
private theorem contractionToGrid_aux_lift (d : WallEdge r → ℕ)
    (R : Grid ν → Set (WallVertex r)) (hR : Admissible (wall r).graph R) (k : Kept d) :
    Admissible (subdivision d).graph (lifted R k) := by
  let W := ⋃ g, R g
  let L := {e | (wall r).tail e ∈ W ∧ (wall r).head e ∈ W}
  let a := fun e : ↥L ↦ (wall r).tail e.val
  let z := fun e : ↥L ↦ (wall r).head e.val
  let D := fun e : ↥L ↦ d e.val
  let c := fun e : ↥L ↦ k e.val
  let p := Shared.Tracks.pull a z D c
  let f : Nodes (WallVertex r) D → Vertex d :=
    Sum.map id (fun t ↦ ⟨t.1.val,t.2⟩)
  have src (e : Steps D) : f (source a D e) = (subdivision d).tail ⟨e.1.val,e.2⟩ := by
    obtain ⟨e,i⟩ := e
    cases i using Fin.cases <;> simp [f,source,subdivision,a]
  have tgt (e : Steps D) : f (target z D e) = (subdivision d).head ⟨e.1.val,e.2⟩ := by
    obtain ⟨e,i⟩ := e
    cases i using Fin.lastCases <;> simp [f,target,subdivision,z,D]
  have inc (g x) (hx : p x ∈ R g) : f x ∈ lifted R k g := by
    rcases x with u|⟨e,i⟩
    · exact hx
    exact ⟨e.property.1,e.property.2,hx⟩
  have onto (g x) (hx : x ∈ lifted R k g) : ∃ u, p u ∈ R g ∧ f u = x := by
    rcases x with v|⟨e,i⟩
    · exact ⟨.inl v,hx,rfl⟩
    exact ⟨.inr ⟨⟨e,hx.1,hx.2.1⟩,i⟩,hx.2.2,rfl⟩
  have dis := contractionToGrid_aux_disjoint d R hR k
  have mem (g u) (h : u ∈ R g) : u ∈ W := Set.mem_iUnion.mpr ⟨g,h⟩
  obtain ⟨tie,bridge⟩ := Shared.Tracks.liftParts _ _ _ _ p
    (Shared.Tracks.pullCollapse a z D c)
  refine ⟨dis,?_,?_⟩
  · intro g
    obtain ⟨x,hx⟩ := (hR.2.1 g).nonempty.some
    apply contractionToGrid_aux_conn _ _ ⟨.inl x,hx⟩
    intro w hw u hu v hv
    obtain ⟨u',hu',rfl⟩ := onto _ _ hu
    obtain ⟨v',hv',rfl⟩ := onto _ _ hv
    have tied : Tied a z (R g) := by
      intro y hy b hb t ht
      refine contractionToGrid_aux_const (hR.2.1 g) (fun j ↦ y j.val) ?_ ⟨b,hb⟩ ⟨t,ht⟩
      rintro ⟨i,hi⟩ ⟨j,hj⟩ ⟨_,adj⟩
      change (∃ e, (wall r).tail e = i ∧ (wall r).head e = j) ∨
        (∃ e, (wall r).tail e = j ∧ (wall r).head e = i) at adj
      rcases adj with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
      · exact hy ⟨e,mem _ _ hi,mem _ _ hj⟩ hi hj
      exact (hy ⟨e,mem _ _ hj,mem _ _ hi⟩ hj hi).symm
    apply contractionToGrid_aux_bits
    refine tie _ tied (fun y ↦ if w (f y) then 1 else 0) ?_ _ hu' _ hv'
    intro e lx ly
    have mx := inc _ _ lx
    have my := inc _ _ ly
    by_cases eq : f (source a D e) = f (target z D e)
    · rw [eq]
    rw [hw _ mx _ my ⟨eq,Or.inl ⟨_,(src e).symm,(tgt e).symm⟩⟩]
  intro g h adj
  have br : Bridge a z (R g) (R h) := by
    obtain ⟨i,hi,j,hj,_,⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩⟩ := hR.2.2 g h adj
    · exact ⟨⟨e,mem _ _ hi,mem _ _ hj⟩,Or.inl ⟨hi,hj⟩⟩
    exact ⟨⟨e,mem _ _ hj,mem _ _ hi⟩,Or.inr ⟨hj,hi⟩⟩
  obtain ⟨e,⟨hi,hj⟩|⟨hi,hj⟩⟩ := bridge _ _ br
  · refine ⟨_,inc _ _ hi,_,inc _ _ hj,?_,Or.inl ⟨_,(src e).symm,(tgt e).symm⟩⟩
    exact fun eq ↦ Set.disjoint_left.mp (dis adj.ne) (inc g _ hi) (eq ▸ inc h _ hj)
  refine ⟨_,inc _ _ hj,_,inc _ _ hi,?_,Or.inr ⟨_,(src e).symm,(tgt e).symm⟩⟩
  exact fun eq ↦ Set.disjoint_left.mp (dis adj.ne) (inc g _ hj) (eq ▸ inc h _ hi)

/-- Lemma D.5 (Contraction to a grid). Pinning and projecting contract connected blocks.
Summing each block's reading columns preserves zero row sums. Even for ν = 1, kept steps lift
an admissible family to the subdivided wall and give a grid partition under full coverage. -/
theorem contractionToGrid :
    (∀ (𝕜 U E I : Type) [Field 𝕜] [Fintype U] [Fintype E] [Fintype I]
      (H : OrientedGraph U E), H.graph.Connected → ∀ N : Matrix I U 𝕜,
      (∀ i, ∑ u, N i u = 0) → ∀ ν : ℕ, 2 ≤ ν → ∀ B : Grid ν → Set U,
      GridPartition H.graph B → ∃ rev : GridEdge ν → Bool,
        let G := orient (gridSteps ν ν) rev
        CoordinateMinor (X H N) (X G (contracted N B)) ∧
        (∀ i, ∑ g, contracted N B i g = 0) ∧ ContractToGrid H N B G) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ (d : WallEdge r → ℕ) (ν : ℕ), 1 ≤ ν →
      ∀ R : Grid ν → Set (WallVertex r), Admissible (wall r).graph R → ∀ k : Kept d,
        let B := lifted R k
        (∀ g, ((subdivision d).graph.induce (B g)).Connected) ∧
        (∀ g h, (grid ν).Adj g h → Joined (subdivision d).graph (B g) (B h)) ∧
        ((⋃ g, R g) = Set.univ → GridPartition (subdivision d).graph B)) := by
  constructor
  · intro K U E I _ _ _ _ H _ N even ν _ B h
    obtain ⟨rev,⟨Y,f,_,eq⟩,contract⟩ := contractionToGrid_aux_contract H N B h
    refine ⟨rev,⟨Y,f,eq⟩,?_,contract⟩
    intro i
    have label := contractionToGrid_aux_label H B h N 1 1 (fun _ _ _ ↦ rfl)
    simpa only [mulVec, dotProduct_one, even i] using (congrFun label i).symm
  intro r _ d ν _ R hR k
  have adm := contractionToGrid_aux_lift d R hR k
  refine ⟨adm.2.1,adm.2.2,fun cov ↦ ⟨adm,Set.eq_univ_of_forall ?_⟩⟩
  have all (u : WallVertex r) : u ∈ ⋃ g, R g := by rw [cov]; trivial
  rintro (u|⟨e,j⟩)
  · obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (all u)
    exact Set.mem_iUnion.mpr ⟨g,hg⟩
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (all (if j.val < (k e).val then
    (wall r).tail e else (wall r).head e))
  exact Set.mem_iUnion.mpr ⟨g,all _,all _,hg⟩

private theorem switches_aux_dist (e : WallEdge r) :
    wallDist ((wall r).tail e) ((wall r).head e) = 1 := by
  change wallDist e.val.1 e.val.2 = 1
  unfold wallDist boxDist coords Nat.dist
  rcases e.property.1 with ⟨h,h'⟩|⟨h,h'⟩ <;> dsimp at h h' <;> omega

private theorem switches_aux_ne (e : WallEdge r) :
    (wall r).tail e ≠ (wall r).head e := by
  intro eq
  have h := switches_aux_dist e
  rw [eq] at h
  simp [wallDist,boxDist] at h

private theorem switches_aux_agree {σ : WallVertex r} (s : Switch ν σ)
    {u : WallVertex r} (hu : u ≠ σ) (g : Grid ν) :
    u ∈ s.family true g ↔ u ∈ s.family false g := by
  simpa [hu] using Set.ext_iff.mp (s.agree g) u

private theorem switches_aux_union {σ : WallVertex r} (s : Switch ν σ) :
    (⋃ g, s.family true g) = ⋃ g, s.family false g := by
  ext u
  by_cases hu : u = σ
  · subst u
    exact iff_of_true (Set.mem_iUnion.mpr ⟨_,s.atIndex true⟩) (Set.mem_iUnion.mpr ⟨_,s.atIndex false⟩)
  simp only [Set.mem_iUnion,switches_aux_agree s hu]

private theorem patchMove_aux_index {σ : WallVertex r} (s : Switch ν σ)
    (R : Grid ν → Set (WallVertex r)) (b : Bool) : s.index b ∈ s.support R := by
  by_contra nh
  have eq (a) : s.family a (s.index b) = R (s.index b) := by
    by_contra ne
    exact nh ⟨a,ne⟩
  have mem : σ ∈ s.family (!b) (s.index b) := by rw [eq,← eq b]; exact s.atIndex b
  have ne : s.index (!b) ≠ s.index b := by cases b; exact s.distinct; exact s.distinct.symm
  exact Set.disjoint_left.mp ((s.admissible (!b)).1 ne) (s.atIndex _) mem

private theorem patchMove_aux_unique {α β : Type} {R : α → Set β}
    (dis : Pairwise fun g h ↦ Disjoint (R g) (R h)) {g h u}
    (hu : u ∈ R g) (hv : u ∈ R h) : g = h :=
  by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) hu hv

private theorem patchMove_aux_merge {sites : Set (WallVertex r)}
    {R : Grid ν → Set (WallVertex r)} {s : ∀ σ : sites, Switch ν σ.val}
    (hR : Admissible (wall r).graph R) (hsep : SeparatedSwitches R sites s)
    (a : sites → Bool) (T : Grid ν → Set (WallVertex r))
    (onS : ∀ σ g, g ∈ (s σ).support R → T g = (s σ).family (a σ) g)
    (offS : ∀ g, (∀ σ, g ∉ (s σ).support R) → T g = R g) :
    Admissible (wall r).graph T ∧ (⋃ g, T g) = ⋃ g, R g := by
  let A := fun σ ↦ (s σ).family (a σ)
  have away (σ g) (h : g ∉ (s σ).support R) : A σ g = R g :=
    by_contra fun ne ↦ h ⟨_,ne⟩
  have inside (σ g) (hg : g ∈ (s σ).support R) (u) (hu : u ∈ T g) :
      ∃ j ∈ (s σ).support R, u ∈ R j := by
    rw [onS σ g hg] at hu
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ((hsep.1 σ (a σ)) ▸
      (Set.mem_iUnion.mpr ⟨g,hu⟩ : u ∈ ⋃ j, A σ j) : u ∈ ⋃ j, R j)
    refine ⟨j,?_,hj⟩
    by_contra h
    have hj' : u ∈ A σ j := by rwa [away σ j h]
    exact h (patchMove_aux_unique ((s σ).admissible (a σ)).1 hu hj' ▸ hg)
  have miss (σ g) (hg : g ∉ (s σ).support R) (u) (hu : u ∈ T g) :
      ∃ j ∉ (s σ).support R, u ∈ R j := by
    by_cases p : ∃ τ, g ∈ (s τ).support R
    · obtain ⟨τ,ht⟩ := p
      obtain ⟨j,hj,h⟩ := inside τ g ht u hu
      exact ⟨j,Set.disjoint_right.mp (hsep.2.1 σ τ (by rintro rfl; contradiction)).2.1 hj,h⟩
    rw [offS g (not_exists.mp p)] at hu
    exact ⟨g,hg,hu⟩
  have near (σ g h) (hg : g ∈ (s σ).support R) (adj : (grid ν).Adj g h) :
      T h = A σ h := by
    by_cases hh : h ∈ (s σ).support R
    · exact onS σ h hh
    rw [away σ h hh,offS]
    intro τ ht
    exact (hsep.2.1 σ τ (by rintro rfl; contradiction)).2.2 ⟨g,hg,h,ht,adj⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g h ne
    apply Set.disjoint_left.mpr
    intro u hu hv
    have localize (i j) (hi : u ∈ T i) (hj : u ∈ T j) (σ) (p : i ∈ (s σ).support R) : i = j := by
      by_cases q : j ∈ (s σ).support R
      · rw [onS σ _ p] at hi
        rw [onS σ _ q] at hj
        exact patchMove_aux_unique ((s σ).admissible _).1 hi hj
      obtain ⟨l,hl,hl'⟩ := inside σ i p u hi
      obtain ⟨m,hm,hm'⟩ := miss σ j q u hj
      exact (hm (patchMove_aux_unique hR.1 hl' hm' ▸ hl)).elim
    have eg := offS g (fun σ hg ↦ ne (localize g h hu hv σ hg))
    have eh := offS h (fun σ hh ↦ ne (localize h g hv hu σ hh).symm)
    rw [eg] at hu
    rw [eh] at hv
    exact ne (patchMove_aux_unique hR.1 hu hv)
  · intro g
    by_cases p : ∃ σ, g ∈ (s σ).support R
    · obtain ⟨σ,hg⟩ := p
      rw [onS σ g hg]
      exact ((s σ).admissible _).2.1 g
    rw [offS g (not_exists.mp p)]
    exact hR.2.1 g
  · intro g h adj
    by_cases p : ∃ σ, g ∈ (s σ).support R
    · obtain ⟨σ,hg⟩ := p
      rw [onS σ g hg,near σ g h hg adj]
      exact ((s σ).admissible _).2.2 g h adj
    by_cases q : ∃ σ, h ∈ (s σ).support R
    · obtain ⟨σ,hh⟩ := q
      rw [onS σ h hh,near σ h g hh adj.symm]
      exact ((s σ).admissible _).2.2 g h adj
    rw [offS g (not_exists.mp p),offS h (not_exists.mp q)]
    exact hR.2.2 g h adj
  · ext u
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨g,hg⟩
      by_cases p : ∃ σ, g ∈ (s σ).support R
      · obtain ⟨σ,h⟩ := p
        obtain ⟨j,_,hj⟩ := inside σ g h u hg
        exact ⟨j,hj⟩
      exact ⟨g,by rwa [← offS g (not_exists.mp p)]⟩
    rintro ⟨g,hg⟩
    by_cases p : ∃ σ, g ∈ (s σ).support R
    · obtain ⟨σ,h⟩ := p
      have hu : u ∈ ⋃ j, A σ j := by unfold A; rw [hsep.1]; exact Set.mem_iUnion.mpr ⟨g,hg⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
      have hj' : j ∈ (s σ).support R := by
        by_contra hn
        rw [away σ _ hn] at hj
        exact hn (patchMove_aux_unique hR.1 hg hj ▸ h)
      exact ⟨j,by rw [onS σ _ hj']; exact hj⟩
    exact ⟨g,by rwa [offS g (not_exists.mp p)]⟩

/-- Lemma D.6 (Switches). If both families cover every wall vertex at distance one from σ,
two choices of families and incident kept steps move just the chosen owned vertex v.
The measured index is one of the two indices of σ. -/
theorem switches {r ν : ℕ} (hr : 2 ≤ r) (hν : 1 ≤ ν) (d : WallEdge r → ℕ)
    (σ : WallVertex r) (s : Switch ν σ)
    (hcover : ∀ b u, wallDist u σ = 1 → u ∈ ⋃ g, s.family b g)
    (v : Vertex d) (hv : owner d v = σ) (fixed : Kept d) :
    ∃ C : Choices ν d, Moves s v fixed C := by
  cases v with
  | inl u =>
    change u = σ at hv
    subst u
    let k : Kept d := fun e ↦ if (wall r).tail e = σ then 0
      else if (wall r).head e = σ then Fin.last _ else fixed e
    refine ⟨⟨s.index true,id,fun _ ↦ k⟩,Or.inl rfl,?_,s.atIndex true,
      ⟨_,s.distinct.symm,s.atIndex false⟩,?_⟩
    · intro _ e he
      exact (ite_eq_right (fun h ↦ he (.inl h))).trans (ite_eq_right (fun h ↦ he (.inr h)))
    intro g
    ext w
    rcases w with x | ⟨e,j⟩
    · by_cases hx : x = σ
      · simp [hx]
      simpa [lifted,hx] using switches_aux_agree s hx g
    have ne : (if j.val < (k e).val then (wall r).tail e else (wall r).head e) ≠ σ := by
      have := switches_aux_ne e
      dsimp [k]
      split_ifs <;> simp_all only [Fin.val_zero,Fin.val_last,Nat.not_lt_zero,j.isLt] <;> grind
    simp only [Set.mem_sdiff,lifted,Set.mem_ofPred_eq,id_eq,switches_aux_union s,
      switches_aux_agree s ne]
  | inr p =>
    obtain ⟨e,j⟩ := p
    change (wall r).tail e = σ at hv
    subst σ
    have dist : wallDist ((wall r).head e) ((wall r).tail e) = 1 := by
      simpa only [wallDist,boxDist,Nat.dist_comm] using switches_aux_dist e
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hcover true _ dist)
    obtain ⟨b,hn,hb⟩ : ∃ b, g ≠ s.index b ∧ (wall r).head e ∈ s.family b g := by
      by_cases h : g = s.index true
      · exact ⟨false,h ▸ s.distinct,(switches_aux_agree s (switches_aux_ne e).symm g).mp hg⟩
      exact ⟨true,h,hg⟩
    let k (i : Bool) : Kept d := Function.update fixed e (if i then j.succ else j.castSucc)
    have ht := Set.mem_iUnion.mpr ⟨_,s.atIndex b⟩
    have hh' := Set.mem_iUnion.mpr ⟨g,hb⟩
    refine ⟨⟨s.index b,fun _ ↦ b,k⟩,?_,?_,?_,⟨g,hn,?_⟩,?_⟩
    · cases b <;> simp
    · intro i f hf
      exact Function.update_of_ne (show f ≠ e by rintro rfl; exact hf (.inl rfl)) _ _
    · exact ⟨ht,hh',by simp [k,s.atIndex]⟩
    · exact ⟨ht,hh',by simp [k,hb]⟩
    intro h
    ext w
    rcases w with x | ⟨f,l⟩
    · rfl
    by_cases he : f = e
    · subst f
      by_cases eq : l = j
      · simp [eq]
      have iff' : l.val < j.val + 1 ↔ l.val < j.val := by omega
      simp [lifted,k,iff']
    simp [lifted,k,Function.update_of_ne he]

private theorem patchMove_aux_liftUnion {d : WallEdge r → ℕ}
    {T R : Grid ν → Set (WallVertex r)} (k l : Kept d)
    (eq : (⋃ g, T g) = ⋃ g, R g) : (⋃ g, lifted T k g) = ⋃ g, lifted R l g := by
  ext u
  rcases u with u|⟨e,j⟩
  · simpa only [Set.mem_iUnion,lifted,Set.mem_ofPred_eq] using Set.ext_iff.mp eq u
  have test (A : Grid ν → Set (WallVertex r)) (m : Kept d) :
      Sum.inr ⟨e,j⟩ ∈ ⋃ g, lifted A m g ↔
      (wall r).tail e ∈ ⋃ g, A g ∧ (wall r).head e ∈ ⋃ g, A g := by
    constructor
    · intro h
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h
      exact ⟨hg.1,hg.2.1⟩
    rintro ⟨ht,hh⟩
    have : (if j.val < (m e).val then (wall r).tail e else (wall r).head e) ∈ ⋃ g, A g := by
      split <;> assumption
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp this
    exact Set.mem_iUnion.mpr ⟨g,ht,hh,hg⟩
  rw [test,test,eq]

private theorem patchMove_aux_local {d : WallEdge r → ℕ} {sites : Set (WallVertex r)}
    {R : Grid ν → Set (WallVertex r)} {s : ∀ σ : sites, Switch ν σ.val}
    (hR : Admissible (wall r).graph R) (hsep : SeparatedSwitches R sites s)
    {fixed : Kept d} {C : sites → Choices ν d} {ξ : sites → Bool}
    {B : Grid ν → Set (Vertex d)} (hB : Combined R s fixed C ξ B)
    (σ : sites) {g} (hg : g ∈ (s σ).support R)
    (hf : ∀ e, ¬ Incident σ.val e → (C σ).kept (ξ σ) e = fixed e) :
    B g = lifted ((s σ).family ((C σ).sign (ξ σ))) ((C σ).kept (ξ σ)) g := by
  obtain ⟨T,k,rfl,onS,offS,atS,out⟩ := hB
  let a := fun τ ↦ (C τ).sign (ξ τ)
  obtain ⟨hT,cov⟩ := patchMove_aux_merge hR hsep a T onS offS
  have far (τ : sites) (ne : σ ≠ τ) (u) (hu : u = τ.val ∨ wallDist u τ.val = 1) :
      u ∉ T g := by
    obtain ⟨_,dis,sep⟩ := hsep.2.1 σ τ ne
    have hn := Set.disjoint_left.mp dis hg
    obtain ⟨j,hj,hj'⟩ : ∃ j, u ∈ (s τ).family (a τ) j ∧
        (j ∈ (s τ).support R ∨ ∃ i ∈ (s τ).support R, (grid ν).Adj j i) := by
      rcases hu with rfl|h
      · exact ⟨_,(s τ).atIndex _,Or.inl (patchMove_aux_index _ _ _)⟩
      exact hsep.2.2 τ _ _ h
    intro hug
    rw [onS σ g hg] at hug
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (show u ∈ ⋃ i, R i by
      rw [← hsep.1 σ (a σ)]
      exact Set.mem_iUnion.mpr ⟨_,hug⟩)
    have hlS : l ∈ (s σ).support R := by
      by_contra h
      have eq : (s σ).family (a σ) l = R l := by_contra fun ne ↦ h ⟨_,ne⟩
      rw [← eq] at hl
      exact h (patchMove_aux_unique ((s σ).admissible _).1 hug hl ▸ hg)
    have hlt : l ∉ (s τ).support R := Set.disjoint_left.mp dis hlS
    have eq : (s τ).family (a τ) l = R l := by_contra fun ne ↦ hlt ⟨_,ne⟩
    rw [← eq] at hl
    have je := patchMove_aux_unique ((s τ).admissible _).1 hj hl
    subst j
    rcases hj' with h|⟨i,hi,e⟩
    · exact hlt h
    exact sep ⟨l,hlS,i,hi,e⟩
  ext w
  rcases w with u|⟨e,j⟩
  · exact Set.ext_iff.mp (onS σ g hg) u
  simp only [lifted, Set.mem_ofPred_eq, cov,hsep.1,← onS σ g hg]
  by_cases he : Incident σ.val e
  · rw [atS σ e he]
  by_cases h : ∃ τ : sites, Incident τ.val e
  · obtain ⟨τ,hτ⟩ := h
    have ne : σ ≠ τ := by rintro rfl; contradiction
    have h1 := switches_aux_dist e
    have h2 : wallDist ((wall r).head e) ((wall r).tail e) = 1 := by
      simpa only [wallDist,boxDist,Nat.dist_comm] using h1
    have ht := far τ ne ((wall r).tail e) (by rcases hτ with h|h; exact .inl h; exact .inr (by rw [← h]; exact h1))
    have hh := far τ ne ((wall r).head e) (by rcases hτ with h|h; exact .inr (by rw [← h]; exact h2); exact .inl h)
    split_ifs <;> simp [ht,hh]
  rw [out e (not_exists.mp h),hf e he]

private theorem patchMove_aux_sum [Fintype U] (x : U) (S T : Set U) (b : Bool)
    (f : U → 𝕜) (fresh : x ∉ S) (eq : T = if b then insert x S else S) :
    (∑ y : T, f y) = (∑ y : S, f y) + (if b then (1 : 𝕜) else 0) * f x := by
  rw [Finset.sum_set_coe (f := f),Finset.sum_set_coe (f := f)]
  cases b
  · simp at eq
    subst T
    simp
  · simp at eq
    subst T
    simp [Set.toFinset_insert, fresh, add_comm]

private theorem patchMove_aux_column [Fintype U] (N : Matrix I U 𝕜) (x : U)
    (B T : Grid ν → Set U) (g : Grid ν) (b : Bool)
    (fresh : x ∉ T g) (eq : B g = if b then insert x (T g) else T g) :
    (contracted N B).col g = (contracted N T).col g + (if b then (1 : 𝕜) else 0) • N.col x :=
  funext fun i ↦ patchMove_aux_sum x (T g) (B g) b (N i) fresh eq

set_option maxHeartbeats 600000 in
/-- Equation (D.1) (Contracted readings at measured blocks). Under the standing switch
assumptions after Lemma D.6, combine the choices and allow fixed extra vertices in each
block of Ĥ. Each measured column is constant apart from the selected vertex's column.
The map ι identifies the covered vertices of the wall with their copies in Ĥ. -/
private theorem patchMove_aux_columns {U E I 𝕜 : Type} [Field 𝕜] [Fintype U] [Fintype E] [Fintype I]
    {r ν : ℕ} (hr : 2 ≤ r) (hν : 2 ≤ ν)
    (d : WallEdge r → ℕ) (R : Grid ν → Set (WallVertex r)) (hR : Admissible (wall r).graph R)
    (sites : Set (WallVertex r)) (s : ∀ σ : sites, Switch ν σ.val)
    (hsep : SeparatedSwitches R sites s) (v : sites → Vertex d)
    (hv : ∀ σ, owner d (v σ) = σ.val) (fixed : Kept d) (C : sites → Choices ν d)
    (hC : ∀ σ, Moves (s σ) (v σ) fixed (C σ))
    (B : (sites → Bool) → Grid ν → Set (Vertex d))
    (hB : ∀ ξ, Combined R s fixed C ξ (B ξ))
    (H : OrientedGraph U E) (hH : H.graph.Connected)
    (ι : Vertex d → U) (hι : Set.InjOn ι (⋃ g, lifted R fixed g))
    (extra : Grid ν → Set U)
    (hpartition : ∀ ξ, GridPartition H.graph (fun g ↦ ι '' B ξ g ∪ extra g))
    (N : Matrix I U 𝕜) (hN : ∀ i, ∑ u, N i u = 0) :
    ∃ c : sites → I → 𝕜, ∀ (ξ : sites → Bool) (σ : sites),
      let A := contracted N (fun g ↦ ι '' B ξ g ∪ extra g)
      A.col (C σ).measured = c σ + (if ξ σ then (1 : 𝕜) else 0) • N.col (ι (v σ)) := by
  let A (σ : sites) (b : Bool) := lifted ((s σ).family ((C σ).sign b)) ((C σ).kept b)
  let m (σ : sites) := (C σ).measured
  let base (σ : sites) := ι '' A σ false (m σ) ∪ extra (m σ)
  refine ⟨fun σ ↦ (contracted N (fun g ↦ ι '' A σ false g ∪ extra g)).col (m σ), ?_⟩
  intro ξ σ
  obtain ⟨hm,hk,yes,⟨j,hj,no⟩,same⟩ := hC σ
  have hs : m σ ∈ (s σ).support R := by
    rcases hm with h|h
    · exact (show m σ = _ from h) ▸ patchMove_aux_index _ _ true
    exact (show m σ = _ from h) ▸ patchMove_aux_index _ _ false
  have loc (η : sites → Bool) : B η (m σ) = A σ (η σ) (m σ) :=
    patchMove_aux_local hR hsep (hB η) σ hs (hk _)
  have notMem : v σ ∉ A σ false (m σ) := by
    have dis := ((s σ).admissible ((C σ).sign false)).1 hj
    cases h : v σ with
    | inl u =>
      rw [h] at no
      exact Set.disjoint_left.mp dis no
    | inr p =>
      obtain ⟨e,l⟩ := p
      rw [h] at no
      exact fun hx ↦ Set.disjoint_left.mp dis no.2.2 hx.2.2
  have plus : A σ true (m σ) = insert (v σ) (A σ false (m σ)) := by
    ext x
    by_cases hx : x = v σ
    · exact iff_of_true (hx ▸ yes) (Or.inl hx)
    simpa [hx] using Set.ext_iff.mp (same (m σ)) x
  have cover (η : sites → Bool) : (⋃ g, B η g) = ⋃ g, lifted R fixed g := by
    obtain ⟨T,k,h,onS,offS,_⟩ := hB η
    rw [h]
    exact patchMove_aux_liftUnion _ _ (patchMove_aux_merge hR hsep
      (fun τ ↦ (C τ).sign (η τ)) _ onS offS).2
  have inU : v σ ∈ ⋃ g, lifted R fixed g := by
    rw [← cover (fun _ ↦ true)]
    exact Set.mem_iUnion.mpr ⟨m σ,by rw [loc]; exact yes⟩
  have fresh : ι (v σ) ∉ base σ := by
    let z := fun _ : sites ↦ false
    have nz : v σ ∉ B z (m σ) := by rw [loc]; exact notMem
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show v σ ∈ ⋃ g, B z g by rw [cover]; exact inU)
    have ne : i ≠ m σ := by rintro rfl; contradiction
    have out := Set.disjoint_left.mp ((hpartition z).1.1 ne)
      (show ι (v σ) ∈ ι '' B z i ∪ extra i from Or.inl ⟨v σ,hi,rfl⟩)
    dsimp only at out
    rw [loc] at out
    exact out
  have eq : ι '' B ξ (m σ) ∪ extra (m σ) =
      if ξ σ then insert (ι (v σ)) (base σ) else base σ := by
    rw [loc]
    cases ξ σ
    · rfl
    simp [plus,base,Set.insert_union]
  exact patchMove_aux_column N (ι (v σ)) (fun g ↦ ι '' B ξ g ∪ extra g)
    (fun g ↦ ι '' A σ false g ∪ extra g) (m σ) (ξ σ) fresh eq

/-- Disjoint supports determine the changed blocks uniquely. Site separation
also ensures that at most one switch prescribes a kept step on each path. -/
private theorem patchMove_aux_combine {d : WallEdge r → ℕ}
    {sites : Set (WallVertex r)} {R : Grid ν → Set (WallVertex r)}
    {s : ∀ σ : sites, Switch ν σ.val} (hr : 2 ≤ r) (hn : 2 ≤ ν)
    (hR : Admissible (wall r).graph R) (sep : SeparatedSwitches R sites s)
    (fixed : Kept d) (C : sites → Choices ν d) (ξ : sites → Bool) :
    ∃ B, Combined R s fixed C ξ B ∧ Admissible (subdivision d).graph B ∧
      (⋃ g, B g) = ⋃ g, lifted R fixed g := by
  let A (i : sites) := (s i).family ((C i).sign (ξ i))
  let T (g) := if h : ∃ i, g ∈ (s i).support R then A h.choose g else R g
  have onS (i g) (hi : g ∈ (s i).support R) : T g = A i g := by
    have h : ∃ j, g ∈ (s j).support R := ⟨i,hi⟩
    have he : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (sep.2.1 _ _ ne).2.1 h.choose_spec hi
    unfold T
    rw [dite_eq_left h,he]
  have offS (g) (h : ∀ i, g ∉ (s i).support R) : T g = R g :=
    dite_eq_right (not_exists.mpr h)
  let k : Kept d := fun e ↦ if h : ∃ i : sites, Incident i.val e then
    (C h.choose).kept (ξ h.choose) e else fixed e
  obtain ⟨adm,cov⟩ := patchMove_aux_merge hR sep (fun i ↦ (C i).sign (ξ i)) T onS offS
  obtain ⟨conn,adj,_⟩ := contractionToGrid.2 r hr d ν (by omega) T adm k
  refine ⟨lifted T k,⟨T,k,rfl,onS,offS,?_,fun e he ↦ dite_eq_right (not_exists.mpr he)⟩,
    ⟨contractionToGrid_aux_disjoint d T adm k,conn,adj⟩,patchMove_aux_liftUnion k fixed cov⟩
  intro i e hi
  have h : ∃ j : sites, Incident j.val e := ⟨i,hi⟩
  have eq : h.choose = i := by
    by_contra ne
    have far := (sep.2.1 _ _ ne).1
    have dist := switches_aux_dist e
    rcases h.choose_spec with a|a <;> rcases hi with b|b <;>
      rw [← a,← b] at far <;> unfold wallDist boxDist Nat.dist at far dist <;> omega
  rw [show k e = _ from dite_eq_left h,eq]

/-- Equation (D.1) (Contracted readings at measured blocks). Combining the separated switches
gives admissible blocks covering the same vertices of the subdivided wall for every ξ. If their
images under ι, enlarged by fixed sets, form a grid partition of Ĥ for every ξ, the measured
column at σ is a constant independent of ξ plus ξ_σ times the column of N at ι (v σ). -/
theorem patchMove {r ν : ℕ} (hr : 2 ≤ r) (hν : 2 ≤ ν)
    (d : WallEdge r → ℕ) (R : Grid ν → Set (WallVertex r)) (hR : Admissible (wall r).graph R)
    (sites : Set (WallVertex r)) (s : ∀ σ : sites, Switch ν σ.val)
    (hsep : SeparatedSwitches R sites s) (v : sites → Vertex d)
    (hv : ∀ σ, owner d (v σ) = σ.val) (fixed : Kept d) (C : sites → Choices ν d)
    (hC : ∀ σ, Moves (s σ) (v σ) fixed (C σ)) :
    ∃ B : (sites → Bool) → Grid ν → Set (Vertex d),
      (∀ ξ, Combined R s fixed C ξ (B ξ) ∧ Admissible (subdivision d).graph (B ξ) ∧
        (⋃ g, B ξ g) = ⋃ g, lifted R fixed g) ∧
      ∀ {U E I 𝕜 : Type} [Field 𝕜] [Fintype U] [Fintype E] [Fintype I]
        (H : OrientedGraph U E) (hH : H.graph.Connected)
        (ι : Vertex d → U) (hι : Set.InjOn ι (⋃ g, lifted R fixed g))
        (extra : Grid ν → Set U)
        (hpartition : ∀ ξ, GridPartition H.graph (fun g ↦ ι '' B ξ g ∪ extra g))
        (N : Matrix I U 𝕜) (hN : ∀ i, ∑ u, N i u = 0),
        ∃ c : sites → I → 𝕜, ∀ (ξ : sites → Bool) (σ : sites),
          let A := contracted N (fun g ↦ ι '' B ξ g ∪ extra g)
          A.col (C σ).measured = c σ + (if ξ σ then (1 : 𝕜) else 0) • N.col (ι (v σ)) := by
  choose B good using patchMove_aux_combine hr hν hR hsep fixed C
  refine ⟨B,good,?_⟩
  intro U E I 𝕜 _ _ _ _ H hH ι hι extra hpartition N hN
  exact patchMove_aux_columns hr hν d R hR sites s hsep v hv fixed C hC B
    (fun ξ ↦ (good ξ).1) H hH ι hι extra hpartition N hN

private theorem rationalMinors_aux_clique [Fintype E] (D p : ℕ) (hp : 5 ≤ p)
    (L : RationalSpace E) (hL : μ L ≤ D) (hK : ¬ HasCliqueMinor (bin L) p) :
    ¬ HasCliqueMinor L (p + 8 * Nat.log 2 D) := by
  let b := 2 * Nat.log 2 D
  rw [show 8 * Nat.log 2 D = 4 * b by unfold b; omega]
  rintro ⟨rev,hm⟩
  let G := orient (cliqueEdges (p + 4*b)) rev
  let V := LinearMap.range (gradient (ZMod 2) G)
  obtain ⟨J,M,m,e,eq⟩ := (coordinateMinor_iff_hasMinor _ _).mp hm
  let := Fintype.ofEquiv _ e
  obtain ⟨N,h⟩ := m.pair_rational
  let W := Shared.Replication.copies N e
  have red : bin (LinearMap.range (gradient ℚ G)) = V :=
    Shared.RationalWall.tensionReduction G.tail G.head
  have hd : dist V W ≤ b := by
    rw [← red, show LinearMap.range (gradient ℚ G) = _ from eq.symm,bin_eq,
      Shared.Replication.modTwo_copies e.surjective]
    have mapBound := (basicProperties (bin M) N N ∅).2.1.2.2.2.2.2 (read (ZMod 2) e)
    exact mapBound.1.trans ((h.distance_le_log (μ_le_iff.mp hL)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have excl : Disk.excludes W p := by
    intro rev' g
    exact hK ⟨rev',(coordinateMinor_iff_hasMinor _ _).mpr
      ((h.binary.has.relabel e).trans ((coordinateMinor_iff_hasMinor _ _).mp g))⟩
  exact (Disk.sparseReadingsAtSeparatedVertices p b 2 hp le_rfl).2 V W hd excl rev
    ((coordinateMinor_iff_hasMinor _ _).mpr Shared.Minor.refl.has)

private theorem rationalMinors_aux_ratios [Fintype E] (D : ℕ) (L : RationalSpace E)
    (hL : μ L ≤ D) : (ratios L).encard ≤ ↑(2 * D ^ 2 + 1 : ℕ) := by
  let f : Bool × Fin D × Fin D → ℚ := fun p ↦
    let t := ((p.2.1.val + 1 : ℕ) : ℚ) / (p.2.2.val + 1 : ℕ)
    if p.1 then t else -t
  have cover : ratios L ⊆ insert 0 (Set.range f) := by
    rintro u ⟨m,x,i,j,nz,hmin,sign⟩
    let A : Matrix (Fin 1) (Fin m) ℚ := Matrix.of fun _ k ↦ x k / x j
    have one : A.submatrix id (fun _ : Fin 1 ↦ j) = 1 := by
      ext l t
      simp [A,Matrix.one_apply,Subsingleton.elim l t,div_self nz]
    have eq : Shared.Display.space A = ℚ ∙ x := by
      have range : Set.range A.row = {((x j)⁻¹ • x)} := by
        ext w
        have row (k) : A.row k = (x j)⁻¹ • x := funext fun l ↦ by
          simp [Matrix.row,A,div_eq_mul_inv,mul_comm]
        simp [row,eq_comm]
      rw [Shared.Display.space,range,Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero nz))]
    have cap : μ (Shared.Display.space A) ≤ D := by
      rw [eq]
      exact ((projectionsSectionsAndReduction.1 L ∅).2.2.1 _ hmin).trans hL
    have ht : x i / x j ∈ Shared.Detour.Observations.terms D :=
      Shared.Detour.Observations.entry one cap 0 i
    have hu : u = 0 ∨ |u| ∈ Shared.Display.ratio D := by
      rcases sign with rfl|rfl
      · exact ht
      rw [neg_eq_zero,abs_neg]
      exact ht
    rcases hu with h|⟨a,b,ha,ua,hb,ub,val⟩
    · exact Or.inl h
    right
    let y : Fin D := ⟨a-1,by omega⟩
    let z : Fin D := ⟨b-1,by omega⟩
    have ey : y.val + 1 = a := Nat.sub_add_cancel ha
    have ez : z.val + 1 = b := Nat.sub_add_cancel hb
    rcases le_total 0 u with h|h
    · exact ⟨(true,y,z),by simp only [f,ey,ez,ite_true,← val,abs_of_nonneg h]⟩
    exact ⟨(false,y,z),by simp only [f,ey,ez,Bool.false_eq_true,ite_false,← val,abs_of_nonpos h,neg_neg]⟩
  refine (Set.encard_le_encard cover).trans ((Set.encard_insert_le _ _).trans ?_)
  rw [← Set.image_univ]
  simpa [ENat.card_eq_coe_fintype_card,pow_two,mul_assoc] using add_le_add_left (Set.encard_image_le f Set.univ) 1

/-- Lemma D.7 (Rational minors). Project to X and take the section on Y ⊆ X. The bound
on μ persists and binary reduction costs at most 2c in distance. No orientation of K_{p+8c}
occurs as a gradient minor, and all lines together give at most 2D²+1 signed ratios. -/
theorem rationalMinors {E : Type} [Fintype E] (D p : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p)
    (L : RationalSpace E) (hL : μ L ≤ D) (hK : ¬ HasCliqueMinor (bin L) p) :
    let c := Nat.log 2 D
    (∀ (X : Set E) (Y : Set X),
      let L' := sect (proj L X) Y
      let V' := sect (proj (bin L) X) Y
      μ L' ≤ D ∧ dist (bin L') V' ≤ 2 * c) ∧
    ¬ HasCliqueMinor L (p + 8 * c) ∧ (ratios L).encard ≤ ↑(2 * D ^ 2 + 1 : ℕ) := by
  refine ⟨?_, ?_⟩
  · intro X Y
    have paired : Shared.PairedMinor L (sect (proj L X) Y) (sect (proj (bin L) X) Y) :=
      .sectionSpace (.project .refl X) Y
    exact ⟨paired.rational.rho_le.trans hL,
      (paired.distance_le_log (μ_le_iff.mp hL)).trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  · exact ⟨rationalMinors_aux_clique D p hp L hL hK,rationalMinors_aux_ratios D L hL⟩

/-- Lemma D.8 (Exposed vectors). For a binary row basis with identity positions B and
connected row graph, two nonzero functionals are both one on a vector z whose support
carries only zero and z in T. -/
theorem exposedVectors {F : Type} [Fintype F] (T : BinarySpace F) (B : Set F)
    (hB : CoordinateBasis T B) (rows : B → T) (hrows : UnitPreimages rows)
    (hconn : (rowGraph rows).Connected)
    (θ θ' : T →ₗ[ZMod 2] ZMod 2) (hθ : θ ≠ 0) (hθ' : θ' ≠ 0) :
    ∃ z : T, θ z = 1 ∧ θ' z = 1 ∧
      ∀ y : T, support y.val ⊆ support z.val → y = 0 ∨ y = z := by
  obtain ⟨tag, _, comp⟩ := Shared.Clique.splitComponents T
  -- Restricting a row to the component of its pivot leaves its basis coordinates intact.
  have same (i : B) (f : F) (hf : (rows i).val f ≠ 0) : tag f = tag i := by
    let S := tag ⁻¹' {tag i.val}
    have h : S.indicator (rows i).val ∈ T := (comp i.val).2.1 _ (rows i).property
    have eq : (⟨_, h⟩ : T) = rows i := by
      apply hB.1
      funext j
      change S.indicator (rows i).val j = (rows i).val j
      by_cases hij : i = j
      · subst j
        exact Set.indicator_of_mem (show i.val ∈ S from rfl) _
      simp [Set.indicator, hrows i j, hij]
    by_contra ne
    exact hf ((congrArg (fun x : T ↦ x.val f) eq).symm.trans
      (Set.indicator_of_notMem (show f ∉ S from ne) _))
  obtain ⟨i₀⟩ := hconn.nonempty
  let S := tag ⁻¹' {tag i₀.val}
  have allPivots (i : B) : i.val ∈ S := by
    change tag i.val = tag i₀.val
    obtain ⟨walk⟩ := hconn i i₀
    induction walk with
    | nil => rfl
    | cons edge _ ih =>
      obtain ⟨_, f, hu, hv⟩ := edge
      exact (same _ f hu).symm.trans ((same _ f hv).trans ih)
  have full : Shared.Block.center T Sᶜ = T := by
    refine le_antisymm inf_le_left fun x hx ↦ ?_
    have h : S.indicator x ∈ T := (comp i₀.val).2.1 x hx
    have eq : (⟨_, h⟩ : T) = ⟨x, hx⟩ :=
      hB.1 (funext fun i ↦ Set.indicator_of_mem (allPivots i) x)
    exact Shared.Pair.mem_onSet.mpr ⟨hx, by
      rw [← show S.indicator x = x from congrArg Subtype.val eq]
      exact Set.support_indicator_subset ..⟩
  obtain ⟨f, rfl⟩ := θ.exists_extend
  obtain ⟨g, rfl⟩ := θ'.exists_extend
  have active (a : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2) (ha : a.comp T.subtype ≠ 0) :
      ∃ x ∈ T, a x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext fun x ↦ h x.val x.property)
  have joint := Shared.Clique.together T S (comp i₀.val) f g
  rw [full] at joint
  obtain ⟨z, hz, hf, hg⟩ := joint (active f hθ) (active g hθ')
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨⟨z, hz.1⟩, one _ hf, one _ hg, fun y hy ↦ ?_⟩
  by_cases h : y.val = 0
  · exact Or.inl (Subtype.ext h)
  exact Or.inr (Subtype.ext (Shared.Relations.bits_equal
    (Set.Subset.antisymm hy (hz.2.2 _ y.property h hy))))

/-! ## The regular square -/

section

private theorem movingOneWallVertex_aux_whole {G : SimpleGraph U} {B : Grid ν → Set U}
    (hn : 2 ≤ ν) (part : GridPartition G B) : G.Connected := by
  cases ν with
  | zero => omega
  | succ n =>
    have ne (g) := (part.1.2.1 g).nonempty
    let t (g) : B g := Classical.choice (ne g)
    let : Nonempty U := ⟨(t (0,0)).val⟩
    refine ⟨?_⟩
    intro u v
    let w := fun x ↦ G.Reachable u x
    have same (g x) (hx : x ∈ B g) : w (t g) = w x :=
      contractionToGrid_aux_const (part.1.2.1 g) (fun y ↦ w y.val)
        (fun a b h ↦ propext ⟨fun z ↦ z.trans (show G.Adj a.val b.val from h).reachable,
          fun z ↦ z.trans (show G.Adj b.val a.val from h.symm).reachable⟩) (t g) ⟨x,hx⟩
    have step (e : DeltaModularIP.GridEdge n) :
        w (t ((Disk.grid n).tail e)) = w (t ((Disk.grid n).head e)) := by
      obtain ⟨x,hx,y,hy,adj⟩ := part.1.2.2 _ _ (switchingSites_aux_adj e)
      rw [same _ _ hx,same _ _ hy]
      exact propext ⟨fun z ↦ z.trans adj.reachable,fun z ↦ z.trans adj.symm.reachable⟩
    have cover (x : U) : ∃ g, x ∈ B g :=
      Set.mem_iUnion.mp (by rw [part.2]; trivial)
    obtain ⟨g,hg⟩ := cover u
    obtain ⟨j,hj⟩ := cover v
    have eq : w u = w v := (same g _ hg).symm.trans
      ((switchingSites_aux_all (fun i ↦ w (t i)) step g j).trans (same j _ hj))
    exact eq.mp (show G.Reachable u u from .rfl)

private theorem movingOneWallVertex_aux_apply {d : WallEdge r → ℕ}
    {sites : Set (WallVertex r)} {R : Grid ν → Set (WallVertex r)}
    {s : ∀ σ : sites, Switch ν σ.val} (hr : 2 ≤ r) (hn : 2 ≤ ν)
    (part : GridPartition (wall r).graph R) (sep : SeparatedSwitches R sites s)
    (v : sites → Vertex d) (hv : ∀ i, owner d (v i) = i.val) :
    ∃ g : sites → Grid ν, (∀ i, g i ∈ (s i).support R) ∧
      ∀ (I : Type) [Fintype I] (N : Matrix I (Vertex d) (ZMod 2)),
        (∀ i, ∑ u, N i u = 0) → ∃ c : sites → I → ZMod 2, ∀ ξ : sites → ZMod 2,
          ∃ (A : Matrix I (Grid ν) (ZMod 2)) (rev : GridEdge ν → Bool),
            (∃ (Y : Set (Step d ⊕ I)) (f : GridEdge ν ⊕ I ↪ ↥(Yᶜ)),
              (∀ i, (f (.inr i)).val = .inr i) ∧
              (sect (X (subdivision d) N) Yᶜ).map (read (ZMod 2) f) =
                X (orient (gridSteps ν ν) rev) A) ∧
            (∀ i, ∑ g, A i g = 0) ∧
            ∀ σ, A.col (g σ) = c σ + ξ σ • N.col (v σ) := by
  let fixed : Kept d := fun _ ↦ 0
  choose C move using fun i ↦ switches hr (show 1 ≤ ν by omega) d _ (s i)
    (by intro b u _; rw [sep.1,part.2]; trivial) (v i) (hv i) fixed
  refine ⟨fun i ↦ (C i).measured,?_,?_⟩
  · intro i
    change (C i).measured ∈ (s i).support R
    rcases (move i).1 with h|h
    · exact (show (C i).measured = _ from h) ▸ patchMove_aux_index _ _ true
    exact (show (C i).measured = _ from h) ▸ patchMove_aux_index _ _ false
  obtain ⟨B,good,columns⟩ := patchMove hr hn d R part.1 sites s sep v hv fixed C move
  have base := (contractionToGrid.2 r hr d ν (by omega) R part.1 fixed).2.2 part.2
  have allB (ξ) : GridPartition (subdivision d).graph (B ξ) :=
    ⟨(good ξ).2.1,(good ξ).2.2.trans base.2⟩
  have conn := movingOneWallVertex_aux_whole hn base
  intro I _ N even
  obtain ⟨c,col⟩ := columns (subdivision d) conn id (fun _ _ _ _ e ↦ e) (fun _ ↦ ∅)
    (by simpa using allB) N even
  refine ⟨c,fun ξ ↦ ?_⟩
  let b := fun i ↦ decide (ξ i = 1)
  obtain ⟨rev,_,sums,contract⟩ :=
    contractionToGrid.1 _ _ _ _ (subdivision d) conn N even ν hn (B b) (allB b)
  have minor := contractionToGrid_aux_keep (subdivision d) N (B b) (allB b) rev contract
  refine ⟨_,rev,minor,sums,fun i ↦ ?_⟩
  have val : (if b i then (1 : ZMod 2) else 0) = ξ i := by
    have e : ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by decide
    exact e _
  simpa [val] using col b i

end

section

private abbrev movingOneWallVertex_aux_x (u : WallVertex r) := (coords u.val).1
private abbrev movingOneWallVertex_aux_y (u : WallVertex r) := (coords u.val).2

local notation "wx" => movingOneWallVertex_aux_x
local notation "wy" => movingOneWallVertex_aux_y

private theorem movingOneWallVertex_aux_point (u : WallVertex r) :
    1 ≤ wx u ∧ wx u ≤ 2*r ∧ 1 ≤ wy u ∧ wy u ≤ r := by
  simp only [movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,coords]
  omega

private theorem movingOneWallVertex_aux_shift {c : ℕ} {sites : Set (WallVertex r)}
    (colors : (color c '' sites).ncard ≤ 2) (f : ℕ × ℕ → ℕ)
    (pick : f = Prod.fst ∨ f = Prod.snd) :
    ∃ s : ℕ, 10 ≤ s ∧ s ≤ 50 ∧ ∀ u ∈ sites, ∀ i : ℕ,
      8 ≤ Nat.dist (f (coords u.val)) (100*i+s) := by
  by_contra! h
  choose u mem j bad using fun i : Fin 3 ↦ h (20*i.val+10) (by omega) (by omega)
  have near (i : Fin 3) :
      20*i.val+2 < f (color c (u i)) % 100 ∧ f (color c (u i)) % 100 < 20*i.val+18 := by
    have dv : 100 ∣ 4 * cFar c := ⟨80 * (c+2),by unfold cFar; ring⟩
    have eq : f (color c (u i)) % 100 = f (coords (u i).val) % 100 := by
      rcases pick with rfl|rfl <;> exact Nat.mod_mod_of_dvd _ dv
    rw [eq]
    have H := bad i
    unfold Nat.dist at H
    have e : f (coords (u i).val) / 100 = j i := by omega
    omega
  have inj : Injective (fun i ↦ color c (u i)) := by
    intro i k eq
    have a := near i
    have b := near k
    change color c (u i) = color c (u k) at eq
    rw [eq] at a
    omega
  have count := Set.ncard_le_ncard (show Set.range (fun i ↦ color c (u i)) ⊆ color c '' sites by
    rintro _ ⟨i,rfl⟩; exact ⟨_,mem i,rfl⟩)
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at count
  omega

private structure movingOneWallVertex_aux_Axis (ν m : ℕ) where
  l : Fin ν → ℕ
  u : Fin ν → ℕ
  size : ∀ i, 1 ≤ l i ∧ l i + 40 ≤ u i ∧ u i ≤ m
  next : ∀ i j, i.val+1 = j.val → u i+1 = l j
  order : ∀ i j, i.val < j.val → u i < l j
  full : ∀ x : ℕ, 1 ≤ x → x ≤ m → ∃ i, l i ≤ x ∧ x ≤ u i

local notation "Axis" => movingOneWallVertex_aux_Axis

set_option maxHeartbeats 800000 in
private theorem movingOneWallVertex_aux_axis {s t m : ℕ} (ht : t = 100 ∨ t = 200)
    (hs : 10 ≤ s) (hu : s ≤ 50) (big : 2 ≤ ν) (low : t*ν ≤ m) (high : m < t*(ν+1)) :
    ∃ A : Axis ν m,
      (∀ i, t*i.val < A.l i ∧ A.u i ≤ t*i.val+400) ∧
      ∀ i x, A.l i ≤ x → x ≤ A.u i → (∀ j : ℕ, 8 ≤ Nat.dist x (100*j+s)) →
        (A.l i = 1 ∨ A.l i+6 ≤ x) ∧ (A.u i = m ∨ x+6 ≤ A.u i) := by
  let l (i : Fin ν) := if i.val = 0 then 1 else t*i.val+s+1
  let u (i : Fin ν) := if i.val+1 = ν then m else t*(i.val+1)+s
  have size (i) : 1 ≤ l i ∧ l i + 40 ≤ u i ∧ u i ≤ m := by
    unfold l u
    rcases ht with rfl|rfl <;> split_ifs <;> omega
  have next (i j : Fin ν) (h : i.val+1 = j.val) : u i+1 = l j := by
    unfold l u
    split_ifs <;> first | omega | rw [h]
  have ord (i j : Fin ν) (h : i.val < j.val) : u i < l j := by
    unfold l u
    rcases ht with rfl|rfl <;> split_ifs <;> omega
  have full (x : ℕ) (a : 1 ≤ x) (b : x ≤ m) : ∃ i, l i ≤ x ∧ x ≤ u i := by
    let i : Fin ν := ⟨min (ν-1) ((x-1-s)/t),by omega⟩
    refine ⟨i,?_⟩
    unfold l u
    rcases ht with rfl|rfl <;> simp only [i] <;> split_ifs <;> omega
  refine ⟨⟨l,u,size,next,ord,full⟩,?_,?_⟩
  · intro i
    change t*i.val < l i ∧ u i ≤ _
    unfold l u
    rcases ht with rfl|rfl <;> split_ifs <;> omega
  intro i x a b gap
  change l i ≤ x at a
  change x ≤ u i at b
  change (l i = 1 ∨ l i + 6 ≤ x) ∧ (u i = m ∨ x + 6 ≤ u i)
  have g : 8 ≤ Nat.dist x (t*i.val+s) ∧ 8 ≤ Nat.dist x (t*(i.val+1)+s) := by
    rcases ht with rfl|rfl
    · exact ⟨gap _,gap _⟩
    have := gap (2*i.val)
    have := gap (2*(i.val+1))
    unfold Nat.dist at *
    omega
  unfold l u at *
  unfold Nat.dist at g
  split_ifs at * <;> omega

private def movingOneWallVertex_aux_box (r a b l t : ℕ) : Set (WallVertex r) :=
  {u | a ≤ wx u ∧ wx u ≤ b ∧ l ≤ wy u ∧ wy u ≤ t}

local notation "box" => movingOneWallVertex_aux_box

private theorem movingOneWallVertex_aux_at {x y : ℕ} (lx : 1 ≤ x) (ux : x ≤ 2*r)
    (ly : 1 ≤ y) (uy : y ≤ r) (inner : 1 < x ∧ x < 2*r ∨ 1 < y ∧ y < r) :
    ∃ u : WallVertex r, wx u = x ∧ wy u = y := by
  obtain ⟨f,hf⟩ := connectivityOfWalls_aux_locs r
  obtain ⟨P,hx,hy⟩ := (Shared.Tracks.wallPoints r).2.1 x y (by
    unfold Shared.Tracks.Point
    split_ifs <;> omega)
  exact ⟨f P,by simp [movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,hf,hx,hy]⟩

private theorem movingOneWallVertex_aux_hEdge {a y : ℕ} (ha : 1 ≤ a) (hb : a < 2*r) (hl : 1 < y) (ht : y < r) :
    ∃ u v : WallVertex r, wx u = a ∧ wx v = a+1 ∧ wy u = y ∧ wy v = y ∧
      (wall r).graph.Adj u v := by
  obtain ⟨u,x,z⟩ := movingOneWallVertex_aux_at ha hb.le hl.le ht.le (.inr ⟨hl,ht⟩)
  obtain ⟨v,x',z'⟩ := movingOneWallVertex_aux_at (by omega : 1 ≤ a+1) hb hl.le ht.le (.inr ⟨hl,ht⟩)
  refine ⟨u,v,x,x',z,z',?_⟩
  have e : (u,v) ∈ wallEdges r := by
    simp only [wallEdges,gridSteps,Set.mem_ofPred_eq,Fin.ext_iff,movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,coords] at *
    omega
  exact ⟨by rintro rfl; omega,.inl ⟨⟨_,e⟩,rfl,rfl⟩⟩

private theorem movingOneWallVertex_aux_vEdge {a b y : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2*r) (hl : 1 ≤ y) (ht : y < r)
    (gap : a < b ∨ a = b ∧ (a+y)%2 = 1) :
    ∃ u v : WallVertex r, a ≤ wx u ∧ wx u ≤ b ∧ wx v = wx u ∧ wy u = y ∧ wy v = y+1 ∧
      (wall r).graph.Adj u v := by
  obtain ⟨f,hf⟩ := connectivityOfWalls_aux_locs r
  obtain ⟨x,hx,hx',odd⟩ : ∃ x, a ≤ x ∧ x ≤ b ∧ (x+y)%2 = 1 := by
    by_cases h : (a+y)%2 = 1
    · exact ⟨a,le_rfl,by omega,h⟩
    exact ⟨a+1,by omega,by omega,by omega⟩
  obtain ⟨e,x₁,x₂,y₁,y₂⟩ := connectivityOfWalls_aux_verticalAt (ha.trans hx) (hx'.trans hb) hl ht odd
  refine ⟨_,_,?_,?_,?_,?_,?_,connectivityOfWalls_aux_adj f hf e⟩ <;>
    simp [movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,hf,x₁,x₂,y₁,y₂,hx,hx']

private abbrev movingOneWallVertex_aux_flat (S : Set (WallVertex r)) (w : WallVertex r → Prop) :=
  ∀ u ∈ S, ∀ v ∈ S, (wall r).graph.Adj u v → w u = w v

private theorem movingOneWallVertex_aux_line {S : Set (WallVertex r)} {w : WallVertex r → Prop}
    (flat : movingOneWallVertex_aux_flat S w) (u v : WallVertex r) (hy : wy u = wy v)
    (seg : ∀ p, wy p = wy u → min (wx u) (wx v) ≤ wx p → wx p ≤ max (wx u) (wx v) → p ∈ S) :
    w u = w v := by
  obtain ⟨f,hf⟩ := connectivityOfWalls_aux_locs r
  obtain ⟨P,rfl⟩ := f.surjective u
  obtain ⟨Q,rfl⟩ := f.surjective v
  simp only [movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,hf] at hy seg
  apply contractionToGrid_aux_bits
  refine Shared.Tracks.wallLine r P Q (f ⁻¹' S) (fun p ↦ if w (f p) then 1 else 0)
    hy ?_ ?_
  · intro p h l t
    apply seg (f p) <;> simp [hf,h,l,t]
  intro e he he'
  rw [flat _ he _ he' (connectivityOfWalls_aux_adj f hf e)]

private theorem movingOneWallVertex_aux_core {S : Set (WallVertex r)} {a b l t : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ 2*r) (ab : a+3 ≤ b) (hl : 1 ≤ l) (ht : t ≤ r) (lt : l ≤ t)
    (sub : box r a b l t ⊆ S)
    (reach : ∀ w, movingOneWallVertex_aux_flat S w → ∀ u ∈ S, ∃ v ∈ box r a b l t, w u = w v) :
    ((wall r).graph.induce S).Connected := by
  obtain ⟨u,x,y⟩ := movingOneWallVertex_aux_at (by omega : 1 ≤ a+1) (by omega : a+1 ≤ 2*r)
    hl (lt.trans ht) (.inl ⟨by omega,by omega⟩)
  refine contractionToGrid_aux_conn _ _ ⟨u,sub ⟨by omega,by omega,by omega,by omega⟩⟩ ?_
  intro w flat p hp q hq
  obtain ⟨p',h,e⟩ := reach w flat p hp
  obtain ⟨q',h',e'⟩ := reach w flat q hq
  rw [e,e']
  obtain ⟨f,hf⟩ := connectivityOfWalls_aux_locs r
  obtain ⟨P,rfl⟩ := f.surjective p'
  obtain ⟨Q,rfl⟩ := f.surjective q'
  have mem (A) : f A ∈ box r a b l t ↔
      A ∈ Shared.Perimeter.box Shared.Tracks.col Shared.Tracks.row a b l t := by
    simp [movingOneWallVertex_aux_box,movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,hf,Shared.Perimeter.box]
  apply contractionToGrid_aux_bits
  refine Shared.Perimeter.rectTied r a b l t ha ab hb hl lt ht
    (fun p ↦ if w (f p) then 1 else 0) ?_ P ((mem _).mp h) Q ((mem _).mp h')
  intro e h1 h2
  rw [flat _ (sub ((mem _).mpr h1)) _ (sub ((mem _).mpr h2)) (connectivityOfWalls_aux_adj f hf e)]

variable (L : Axis ν (2*r)) (M : Axis ν r)

private def movingOneWallVertex_aux_R (g : Grid ν) := box r (L.l g.1) (L.u g.1) (M.l g.2) (M.u g.2)
local notation "rect" => movingOneWallVertex_aux_R

private def movingOneWallVertex_aux_side (g j : Grid ν) (S : Set (WallVertex r)) :=
  ∀ u ∈ rect L M g, (g.1.val < j.1.val → wx u ≤ L.l g.1+3) →
    (j.1.val < g.1.val → L.u g.1 ≤ wx u+3) →
    (g.2.val < j.2.val → wy u ≤ M.l g.2+3) →
    (j.2.val < g.2.val → M.u g.2 ≤ wy u+3) → u ∈ S

private def movingOneWallVertex_aux_step (g h : Grid ν) :=
  (g.1.val+1 = h.1.val ∧ g.2.val = h.2.val) ∨
  (h.1.val+1 = g.1.val ∧ g.2.val = h.2.val) ∨
  (g.2.val+1 = h.2.val ∧ g.1.val = h.1.val) ∨
  (h.2.val+1 = g.2.val ∧ g.1.val = h.1.val)

private theorem movingOneWallVertex_aux_step_iff (g h : Grid ν) : (grid ν).Adj g h ↔ movingOneWallVertex_aux_step g h := by
  constructor
  · rintro ⟨_,⟨⟨⟨a,b⟩,e⟩,rfl,rfl⟩|⟨⟨⟨a,b⟩,e⟩,rfl,rfl⟩⟩ <;>
      simp only [movingOneWallVertex_aux_step,gridSteps,Set.mem_ofPred_eq,Fin.ext_iff,orient,Bool.false_eq_true,ite_false] at e ⊢ <;> omega
  intro h
  have step (g h : Grid ν) (eq : (g,h) ∈ gridSteps ν ν) : (grid ν).Adj g h :=
    ⟨(contractionToGrid_aux_step ⟨_,eq⟩).1,.inl ⟨⟨_,eq⟩,rfl,rfl⟩⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact step _ _ (.inl ⟨a,Fin.ext b⟩)
  · exact (step _ _ (.inl ⟨a,Fin.ext b.symm⟩)).symm
  · exact step _ _ (.inr ⟨Fin.ext b,a⟩)
  exact (step _ _ (.inr ⟨Fin.ext b.symm,a⟩)).symm

private theorem movingOneWallVertex_aux_swap {G : SimpleGraph U} {S T : Set U} (h : Joined G S T) : Joined G T S := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨v,hv,u,hu,e.symm⟩

set_option maxHeartbeats 600000 in
private theorem movingOneWallVertex_aux_contact {g j h : Grid ν} {S : Set (WallVertex r)}
    (along : g = j ∨ (grid ν).Adj g j) (ne : h ≠ j) (edge : (grid ν).Adj g h)
    (side : movingOneWallVertex_aux_side L M g j S) :
    Joined (wall r).graph S (rect L M h) := by
  rw [movingOneWallVertex_aux_step_iff] at edge
  rw [movingOneWallVertex_aux_step_iff] at along
  simp only [movingOneWallVertex_aux_step,ne_eq,Prod.ext_iff,Fin.ext_iff] at along ne
  obtain ⟨a,b,c⟩ := L.size g.1
  obtain ⟨l,m,t⟩ := M.size g.2
  have H : ∃ y, 1 < y ∧ y < r ∧ M.l g.2 ≤ y ∧ y ≤ M.u g.2 ∧
      (g.2.val < j.2.val → y ≤ M.l g.2+3) ∧ (j.2.val < g.2.val → M.u g.2 ≤ y+3) := by
    by_cases test : g.2.val < j.2.val
    · exact ⟨M.l g.2+1,by omega⟩
    exact ⟨M.u g.2-1,by omega⟩
  have V : ∃ x, L.l g.1 ≤ x ∧ x+1 ≤ L.u g.1 ∧
      (g.1.val < j.1.val → x+1 ≤ L.l g.1+3) ∧ (j.1.val < g.1.val → L.u g.1 ≤ x+3) := by
    by_cases test : g.1.val < j.1.val
    · exact ⟨L.l g.1,by omega⟩
    exact ⟨L.u g.1-1,by omega⟩
  rcases edge with ⟨e,q⟩|⟨e,q⟩|⟨e,q⟩|⟨e,q⟩
  · have z := L.next _ _ e
    have sz := L.size h.1
    obtain ⟨y,p,d,f⟩ := H
    obtain ⟨u,v,ux,vx,uy,vy,adj⟩ := movingOneWallVertex_aux_hEdge (a:=L.u g.1) (by omega) (by omega) p d
    refine ⟨u,side u ⟨by omega,by omega,by omega,by omega⟩ (by omega) (by omega) (by omega)
      (by omega),v,?_,adj⟩
    simp only [movingOneWallVertex_aux_R,movingOneWallVertex_aux_box,Set.mem_ofPred_eq,← Fin.ext q]
    omega
  · have z := L.next _ _ e
    have sz := L.size h.1
    obtain ⟨y,p,d,f⟩ := H
    obtain ⟨v,u,vx,ux,vy,uy,adj⟩ := movingOneWallVertex_aux_hEdge (a:=L.u h.1) (by omega) (by omega) p d
    refine ⟨u,side u ⟨by omega,by omega,by omega,by omega⟩ (by omega) (by omega) (by omega)
      (by omega),v,?_,adj.symm⟩
    simp only [movingOneWallVertex_aux_R,movingOneWallVertex_aux_box,Set.mem_ofPred_eq,← Fin.ext q]
    omega
  · have z := M.next _ _ e
    have sz := M.size h.2
    obtain ⟨x,p,d,f⟩ := V
    obtain ⟨u,v,ux,vx,hx,uy,vy,adj⟩ := movingOneWallVertex_aux_vEdge (a:=x) (b:=x+1) (y:=M.u g.2) (r:=r)
      (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
    refine ⟨u,side u ⟨by omega,by omega,by omega,by omega⟩ (by omega) (by omega) (by omega)
      (by omega),v,?_,adj⟩
    simp only [movingOneWallVertex_aux_R,movingOneWallVertex_aux_box,Set.mem_ofPred_eq,← Fin.ext q]
    omega
  have z := M.next _ _ e
  have sz := M.size h.2
  obtain ⟨x,p,d,f⟩ := V
  obtain ⟨v,u,vx,ux,hx,vy,uy,adj⟩ := movingOneWallVertex_aux_vEdge (a:=x) (b:=x+1) (y:=M.u h.2) (r:=r)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  refine ⟨u,side u ⟨by omega,by omega,by omega,by omega⟩ (by omega) (by omega) (by omega)
    (by omega),v,?_,adj.symm⟩
  simp only [movingOneWallVertex_aux_R,movingOneWallVertex_aux_box,Set.mem_ofPred_eq,← Fin.ext q]
  omega

private theorem movingOneWallVertex_aux_part : GridPartition (wall r).graph (rect L M) := by
  refine ⟨⟨?_,?_,fun g h e ↦ movingOneWallVertex_aux_contact L M (.inl rfl) e.ne.symm e
    (fun _ h _ _ _ _ ↦ h)⟩,Set.eq_univ_of_forall ?_⟩
  · intro g h ne
    refine Set.disjoint_left.mpr fun u hu hv ↦ ne (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · have := L.order g.1 h.1
      have := L.order h.1 g.1
      change _ ∧ _ ∧ _ ∧ _ at hu hv
      omega
    have := M.order g.2 h.2
    have := M.order h.2 g.2
    change _ ∧ _ ∧ _ ∧ _ at hu hv
    omega
  · intro g
    obtain ⟨a,b,c⟩ := L.size g.1
    obtain ⟨l,m,t⟩ := M.size g.2
    exact movingOneWallVertex_aux_core a c (by omega) l t (by omega) (Set.Subset.refl _)
      (fun _ _ u h ↦ ⟨u,h,rfl⟩)
  intro u
  obtain ⟨a,b,l,t⟩ := movingOneWallVertex_aux_point u
  obtain ⟨i,hi,hi'⟩ := L.full _ a b
  obtain ⟨j,hj,hj'⟩ := M.full _ l t
  exact Set.mem_iUnion.mpr ⟨(i,j),hi,hi',hj,hj'⟩

private theorem movingOneWallVertex_aux_replace {g h : Grid ν} (edge : (grid ν).Adj g h)
    {σ : WallVertex r} (A B : Bool → Set (WallVertex r))
    (parts : ∀ b, A b ∪ B b = rect L M g ∪ rect L M h)
    (dis : ∀ b, Disjoint (A b) (B b))
    (ca : ∀ b, ((wall r).graph.induce (A b)).Connected)
    (cb : ∀ b, ((wall r).graph.induce (B b)).Connected)
    (sideA : ∀ b, movingOneWallVertex_aux_side L M g h (A b)) (sideB : ∀ b, movingOneWallVertex_aux_side L M h g (B b))
    (touch : ∀ b, Joined (wall r).graph (A b) (B b))
    (hit : σ ∈ A true ∧ σ ∈ B false) (same : ∀ u ≠ σ, u ∈ A true ↔ u ∈ A false) :
    ∃ s : Switch ν σ, (∀ b, (⋃ j, s.family b j) = Set.univ) ∧
      s.support (rect L M) = {g,h} := by
  let R := rect L M
  have base := movingOneWallVertex_aux_part L M
  let T (b : Bool) (j) := if j = g then A b else if j = h then B b else R j
  have left (b) : T b g = A b := ite_eq_left rfl
  have right (b) : T b h = B b := by simp [T,edge.ne.symm]
  have other (b j) (ng : j ≠ g) (nh : j ≠ h) : T b j = R j := by simp [T,ng,nh]
  have outer (b i j u) (ng : j ≠ g) (nh : j ≠ h) (hi : u ∈ T b i) (hj : u ∈ T b j) :
      i = j := by
    rw [other _ _ ng nh] at hj
    by_cases p : i = g ∨ i = h
    · have mem : u ∈ A b ∪ B b := by
        rcases p with rfl|rfl
        · exact .inl ((left b) ▸ hi)
        exact .inr ((right b) ▸ hi)
      rw [parts] at mem
      rcases mem with m|m
      · exact (ng (patchMove_aux_unique base.1.1 hj m)).elim
      exact (nh (patchMove_aux_unique base.1.1 hj m)).elim
    rw [other b i (not_or.mp p).1 (not_or.mp p).2] at hi
    exact patchMove_aux_unique base.1.1 hi hj
  have extJ (b i j) (ng : j ≠ g) (nh : j ≠ h) (e : (grid ν).Adj i j) :
      Joined (wall r).graph (T b i) (T b j) := by
    rw [other b j ng nh]
    by_cases p : i = g
    · subst i
      rw [left]
      exact movingOneWallVertex_aux_contact L M (.inr edge) nh e (sideA b)
    by_cases q : i = h
    · subst i
      rw [right]
      exact movingOneWallVertex_aux_contact L M (.inr edge.symm) ng e (sideB b)
    rw [other _ _ p q]
    exact base.1.2.2 i j e
  have adm (b) : Admissible (wall r).graph (T b) := by
    refine ⟨?_,?_,?_⟩
    · intro i j ne
      by_cases p : j = g ∨ j = h
      · by_cases q : i = g ∨ i = h
        · rcases q with rfl|rfl <;> rcases p with rfl|rfl <;> simp only [left,right] <;>
            first | contradiction | exact dis b | exact (dis b).symm
        exact Set.disjoint_left.mpr fun u hi hj ↦ ne
          (outer b j i u (not_or.mp q).1 (not_or.mp q).2 hj hi).symm
      exact Set.disjoint_left.mpr fun u hi hj ↦ ne (outer b i j u (not_or.mp p).1 (not_or.mp p).2 hi hj)
    · intro j
      by_cases hj : j = g
      · rw [hj,left]; exact ca _
      by_cases hh : j = h
      · rw [hh,right]; exact cb _
      rw [other _ _ hj hh]
      exact base.1.2.1 _
    intro i j e
    by_cases p : j = g ∨ j = h
    · by_cases q : i = g ∨ i = h
      · have ne := e.ne
        rcases q with rfl|rfl <;> rcases p with rfl|rfl <;> simp only [left,right] <;>
          first | contradiction | exact touch b | exact movingOneWallVertex_aux_swap (touch b)
      exact movingOneWallVertex_aux_swap (extJ b j i (not_or.mp q).1 (not_or.mp q).2 e.symm)
    exact extJ b i j (not_or.mp p).1 (not_or.mp p).2 e
  have agree (j) : T true j \ {σ} = T false j \ {σ} := by
    ext u
    by_cases he : u = σ
    · simp [he]
    have hh := same u he
    have eq (b) : u ∈ B b ↔ u ∈ rect L M g ∪ rect L M h ∧ u ∉ A b := by
      rw [← parts b]
      exact ⟨fun h ↦ ⟨.inr h,fun a ↦ Set.disjoint_left.mp (dis b) a h⟩,
        fun ⟨p,q⟩ ↦ p.resolve_left q⟩
    simp only [T,Set.mem_sdiff,Set.mem_singleton_iff]
    split_ifs <;> simp [eq,hh]
  let s : Switch ν σ := ⟨T,fun b ↦ if b then g else h,adm,by
    intro b
    cases b
    · rw [ite_eq_right (by decide : ¬ false = true),right]; exact hit.2
    rw [ite_eq_left rfl,left]; exact hit.1,edge.ne,agree⟩
  refine ⟨s,?_,?_⟩
  · intro b
    change (⋃ j, T b j) = Set.univ
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show u ∈ ⋃ j, R j by change u ∈ ⋃ j, rect L M j; rw [base.2]; trivial)
    by_cases p : j = g ∨ j = h
    · have m : u ∈ A b ∪ B b := by
        rw [parts]
        rcases p with rfl|rfl
        · exact .inl hj
        exact .inr hj
      rcases m with m|m
      · exact Set.mem_iUnion.mpr ⟨g,(left b).symm ▸ m⟩
      exact Set.mem_iUnion.mpr ⟨h,(right b).symm ▸ m⟩
    exact Set.mem_iUnion.mpr ⟨j,(other b j (not_or.mp p).1 (not_or.mp p).2).symm ▸ hj⟩
  apply Set.Subset.antisymm
  · rintro j ⟨b,ne⟩
    by_contra h
    exact ne (other b j (not_or.mp h).1 (not_or.mp h).2)
  rintro j (rfl|hj)
  · exact patchMove_aux_index s R true
  change j = _ at hj
  subst j
  exact patchMove_aux_index s R false

private theorem movingOneWallVertex_aux_diff (σ u : WallVertex r) (h : u ≠ σ) :
    wx u ≠ wx σ ∨ wy u ≠ wy σ := by
  simp only [movingOneWallVertex_aux_x,movingOneWallVertex_aux_y,coords]
  simp only [ne_eq,Subtype.ext_iff,Prod.ext_iff,Fin.ext_iff] at h
  omega

set_option maxHeartbeats 900000 in
private theorem movingOneWallVertex_aux_horizontal (σ : WallVertex r) (i j k : Fin ν)
    (e : i.val+1 = j.val) (xl : L.l i+5 ≤ wx σ) (xr : wx σ+5 ≤ L.u j)
    (yl : M.l k ≤ wy σ) (yr : wy σ ≤ M.u k) :
    ∃ s : Switch ν σ, (∀ b, (⋃ j, s.family b j) = Set.univ) ∧
      s.support (rect L M) = {(i,k),(j,k)} := by
  have edge : (grid ν).Adj (i,k) (j,k) := (movingOneWallVertex_aux_step_iff _ _).mpr (.inl ⟨e,rfl⟩)
  obtain ⟨a,b,c⟩ := L.size i
  obtain ⟨a',b',c'⟩ := L.size j
  obtain ⟨l,m,t⟩ := M.size k
  have cut := L.next _ _ e
  let f (z : Bool) (y : ℕ) := if y = wy σ then (if z then wx σ else wx σ-1) else L.u i
  have fit (z y) : L.l i+3 ≤ f z y ∧ f z y+4 ≤ L.u j := by
    unfold f
    split_ifs <;> omega
  let A (z : Bool) := {u : WallVertex r | L.l i ≤ wx u ∧ wx u ≤ f z (wy u) ∧
    M.l k ≤ wy u ∧ wy u ≤ M.u k}
  let B (z : Bool) := {u : WallVertex r | f z (wy u) < wx u ∧ wx u ≤ L.u j ∧
    M.l k ≤ wy u ∧ wy u ≤ M.u k}
  apply movingOneWallVertex_aux_replace L M edge A B
  · intro z
    ext u
    have := fit z (wy u)
    simp only [A,B,movingOneWallVertex_aux_R,movingOneWallVertex_aux_box,Set.mem_union,Set.mem_ofPred_eq]
    omega
  · intro z
    exact Set.disjoint_left.mpr fun _ p q ↦ (not_lt_of_ge p.2.1) q.1
  · intro z
    refine movingOneWallVertex_aux_core (b:=L.l i+3) a (by omega) (by omega) l t (by omega) ?_ ?_
    · rintro u ⟨h1,h2,h3,h4⟩
      exact ⟨h1,h2.trans (fit z _).1,h3,h4⟩
    rintro w flat u ⟨h1,h2,h3,h4⟩
    obtain ⟨v,hv,hy⟩ := movingOneWallVertex_aux_at (x:=L.l i+1) (by omega) (by omega : L.l i+1 ≤ 2*r)
      (l.trans h3) (h4.trans t) (.inl (by omega))
    refine ⟨v,⟨by omega,by omega,by omega,by omega⟩,movingOneWallVertex_aux_line flat _ _ hy.symm ?_⟩
    intro p p1 p2 p3
    have := fit z (wy u)
    simp only [A,Set.mem_ofPred_eq,p1]
    omega
  · intro z
    refine movingOneWallVertex_aux_core (a:=L.u j-3) (by omega) c' (by omega) l t (by omega) ?_ ?_
    · rintro u ⟨h1,h2,h3,h4⟩
      have := fit z (wy u)
      exact ⟨by omega,h2,h3,h4⟩
    rintro w flat u ⟨h1,h2,h3,h4⟩
    obtain ⟨v,hv,hy⟩ := movingOneWallVertex_aux_at (x:=L.u j-1) (by omega) (by omega : L.u j-1 ≤ 2*r)
      (l.trans h3) (h4.trans t) (.inl (by omega))
    refine ⟨v,⟨by omega,by omega,by omega,by omega⟩,movingOneWallVertex_aux_line flat _ _ hy.symm ?_⟩
    intro p p1 p2 p3
    have := fit z (wy u)
    simp only [B,Set.mem_ofPred_eq,p1]
    omega
  · intro z u hu p _ _ _
    have xx : wx u ≤ L.l i+3 := p (by dsimp; omega)
    exact ⟨hu.1,xx.trans (fit z _).1,hu.2.2⟩
  · intro z u hu _ q _ _
    have xx : L.u j ≤ wx u+3 := q (by dsimp; omega)
    have := fit z (wy u)
    exact ⟨by omega,hu.2⟩
  · intro z
    have := fit z (M.l k+1)
    obtain ⟨u,v,ux,vx,uy,vy,adj⟩ := movingOneWallVertex_aux_hEdge (r:=r) (a:=f z (M.l k+1))
      (y:=M.l k+1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨u,?_,v,?_,adj⟩
    · simp only [A,Set.mem_ofPred_eq,uy]
      omega
    simp only [B,Set.mem_ofPred_eq,vy]
    omega
  · simp [A,B,f]
    omega
  intro u ne
  have := movingOneWallVertex_aux_diff σ u ne
  simp [A,f]
  split_ifs <;> omega

/-- On a short piece of the split row the extreme column supplies the
vertical edge. On a longer piece one of two consecutive columns works. -/
private def movingOneWallVertex_aux_piece (c : ℕ) (left mid : Prop) (x : ℕ) :=
  (x < c ∧ left) ∨ (x = c ∧ mid) ∨ (c < x ∧ ¬left)
local notation "piece" => movingOneWallVertex_aux_piece

private theorem movingOneWallVertex_aux_pieceEdge {a b c x y : ℕ} {p q : Prop}
    (ab : a+4 ≤ b) (ac : a ≤ c) (cb : c ≤ b)
    (l : p → c ≤ a+1 → (a+y)%2 = 1) (h : ¬p → b ≤ c+1 → (b+y)%2 = 1)
    (ax : a ≤ x) (xb : x ≤ b) (hx : piece c p q x) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ piece c p q i ∧ (i+y)%2 = 1 := by
  unfold movingOneWallVertex_aux_piece at *
  by_cases hp : p
  · by_cases e : (a+y)%2 = 1
    · exact ⟨a,by by_cases hq : q <;> simp [hp,hq] at hx ⊢ <;> omega⟩
    have := l hp
    exact ⟨a+1,by by_cases hq : q <;> simp [hp,hq] at hx ⊢ <;> omega⟩
  by_cases e : (b+y)%2 = 1
  · exact ⟨b,by by_cases hq : q <;> simp [hp,hq] at hx ⊢ <;> omega⟩
  have := h hp
  exact ⟨b-1,by by_cases hq : q <;> simp [hp,hq] at hx ⊢ <;> omega⟩

private theorem movingOneWallVertex_aux_touch {S T : Set (WallVertex r)}
    (cs : ((wall r).graph.induce S).Connected) (ct : ((wall r).graph.induce T).Connected)
    (cu : ((wall r).graph.induce (S ∪ T)).Connected) (dis : Disjoint S T) :
    Joined (wall r).graph S T := by
  obtain ⟨⟨u,hu⟩⟩ := cs.nonempty
  obtain ⟨⟨v,hv⟩⟩ := ct.nonempty
  by_contra h
  have same (a b : ↥(S ∪ T)) (e : ((wall r).graph.induce (S ∪ T)).Adj a b) :
      (a.val ∈ S) = (b.val ∈ S) := by
    exact propext ⟨fun ha ↦ b.property.resolve_right (fun hb ↦ h ⟨_,ha,_,hb,e⟩),
      fun hb ↦ a.property.resolve_right (fun ha ↦ h ⟨_,hb,_,ha,e.symm⟩)⟩
  have eq : (u ∈ S) = (v ∈ S) := contractionToGrid_aux_const cu (fun a ↦ a.val ∈ S) same
    ⟨u,.inl hu⟩ ⟨v,.inr hv⟩
  exact Set.disjoint_left.mp dis (eq.mp hu) hv

private theorem movingOneWallVertex_aux_pieceConvex {c u v w : ℕ} {p q : Prop}
    (hu : piece c p q u) (hv : piece c p q v)
    (l : min u v ≤ w) (h : w ≤ max u v) : piece c p q w := by
  unfold movingOneWallVertex_aux_piece at *
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq] at * <;> omega

set_option maxHeartbeats 1600000 in
private theorem movingOneWallVertex_aux_vertical (σ : WallVertex r) (i j k : Fin ν)
    (e : j.val+1 = k.val) (xl : L.l i ≤ wx σ) (xr : wx σ ≤ L.u i)
    (yl : M.l j+5 ≤ wy σ) (yr : wy σ+5 ≤ M.u k) :
    ∃ s : Switch ν σ, (∀ b, (⋃ j, s.family b j) = Set.univ) ∧
      s.support (rect L M) = {(i,j),(i,k)} := by
  have edge : (grid ν).Adj (i,j) (i,k) := (movingOneWallVertex_aux_step_iff _ _).mpr (.inr (.inr (.inl ⟨e,rfl⟩)))
  obtain ⟨a,b,c⟩ := L.size i
  obtain ⟨l,m,t⟩ := M.size j
  obtain ⟨l',m',t'⟩ := M.size k
  have cut := M.next _ _ e
  let P := if wx σ ≤ L.l i+1 then (L.l i+(wy σ-1))%2 = 1 else (L.u i+wy σ)%2 = 1
  let A (z : Bool) := {u : WallVertex r | L.l i ≤ wx u ∧ wx u ≤ L.u i ∧ M.l j ≤ wy u ∧
    (wy u < wy σ ∨ wy u = wy σ ∧ piece (wx σ) P (z = true) (wx u))}
  let B (z : Bool) := {u : WallVertex r | L.l i ≤ wx u ∧ wx u ≤ L.u i ∧ wy u ≤ M.u k ∧
    (wy σ < wy u ∨ wy u = wy σ ∧ piece (wx σ) (¬P) (z = false) (wx u))}
  have both (z : Bool) : A z ∪ B z = box r (L.l i) (L.u i) (M.l j) (M.u k) := by
    ext u
    cases z <;> by_cases hp : P <;> simp [A,B,movingOneWallVertex_aux_piece,movingOneWallVertex_aux_box,hp] <;> omega
  have dis (z : Bool) : Disjoint (A z) (B z) := by
    refine Set.disjoint_left.mpr fun u hu hv ↦ ?_
    cases z <;> by_cases hp : P <;> simp [A,B,movingOneWallVertex_aux_piece,hp] at hu hv <;> omega
  have ca (z : Bool) : ((wall r).graph.induce (A z)).Connected := by
    refine movingOneWallVertex_aux_core a c (by omega) l (t:=wy σ-1) (by omega) (by omega) ?_ ?_
    · rintro u ⟨h1,h2,h3,h4⟩
      exact ⟨h1,h2,h3,.inl (by omega)⟩
    rintro w flat u ⟨h1,h2,h3,hu|⟨eq,hu⟩⟩
    · exact ⟨u,⟨h1,h2,h3,by omega⟩,rfl⟩
    obtain ⟨x,hx,hx',px,odd⟩ := movingOneWallVertex_aux_pieceEdge (y:=wy σ-1) (by omega) xl xr
      (by unfold P; split <;> omega) (by unfold P; split <;> omega) h1 h2 hu
    obtain ⟨v,u',v1,v2,u1,v3,u3,adj⟩ := movingOneWallVertex_aux_vEdge (r:=r) (a:=x) (b:=x) (y:=wy σ-1)
      (by omega) (by omega) (by omega) (by omega) (.inr ⟨rfl,odd⟩)
    have pe : piece (wx σ) P (z = true) (wx u') := by rw [show wx u' = x by omega]; exact px
    refine ⟨v,⟨by omega,by omega,by omega,by omega⟩,Eq.trans
      (movingOneWallVertex_aux_line flat u u' (by omega) ?_)
      (flat u' ⟨by omega,by omega,by omega,.inr ⟨by omega,pe⟩⟩ v
        ⟨by omega,by omega,by omega,.inl (by omega)⟩ adj.symm)⟩
    intro p hy h4 h5
    exact ⟨by omega,by omega,by omega,.inr ⟨by omega,movingOneWallVertex_aux_pieceConvex hu pe h4 h5⟩⟩
  have cb (z : Bool) : ((wall r).graph.induce (B z)).Connected := by
    refine movingOneWallVertex_aux_core a c (by omega) (l:=wy σ+1) (by omega) t' (by omega) ?_ ?_
    · rintro u ⟨h1,h2,h3,h4⟩
      exact ⟨h1,h2,h4,.inl (by omega)⟩
    rintro w flat u ⟨h1,h2,h3,hu|⟨eq,hu⟩⟩
    · exact ⟨u,⟨h1,h2,by omega,h3⟩,rfl⟩
    obtain ⟨x,hx,hx',px,odd⟩ := movingOneWallVertex_aux_pieceEdge (y:=wy σ) (by omega) xl xr
      (by unfold P; split <;> omega) (by unfold P; split <;> omega) h1 h2 hu
    obtain ⟨u',v,v1,v2,u1,u3,v3,adj⟩ := movingOneWallVertex_aux_vEdge (r:=r) (a:=x) (b:=x) (y:=wy σ)
      (by omega) (by omega) (by omega) (by omega) (.inr ⟨rfl,odd⟩)
    have pe : piece (wx σ) (¬P) (z = false) (wx u') := by rw [show wx u' = x by omega]; exact px
    refine ⟨v,⟨by omega,by omega,by omega,by omega⟩,Eq.trans
      (movingOneWallVertex_aux_line flat u u' (by omega) ?_)
      (flat u' ⟨by omega,by omega,by omega,.inr ⟨by omega,pe⟩⟩ v
        ⟨by omega,by omega,by omega,.inl (by omega)⟩ adj)⟩
    intro p hy h4 h5
    exact ⟨by omega,by omega,by omega,.inr ⟨by omega,movingOneWallVertex_aux_pieceConvex hu pe h4 h5⟩⟩
  refine movingOneWallVertex_aux_replace L M edge A B ?_ dis ca cb ?_ ?_ ?_ ?_ ?_
  · intro z
    rw [both]
    ext u
    simp only [movingOneWallVertex_aux_R,movingOneWallVertex_aux_box,Set.mem_union,Set.mem_ofPred_eq]
    omega
  · intro z u hu _ _ p _
    have y : wy u ≤ M.l j+3 := p (by dsimp; omega)
    exact ⟨hu.1,hu.2.1,hu.2.2.1,.inl (by omega)⟩
  · intro z u hu _ _ _ p
    have y : M.u k ≤ wy u+3 := p (by dsimp; omega)
    exact ⟨hu.1,hu.2.1,hu.2.2.2,.inl (by omega)⟩
  · intro z
    apply movingOneWallVertex_aux_touch (ca z) (cb z) _ (dis z)
    rw [both]
    exact movingOneWallVertex_aux_core a c (by omega) l t' (by omega) (Set.Subset.refl _) (fun _ _ u h ↦ ⟨u,h,rfl⟩)
  · simp [A,B,movingOneWallVertex_aux_piece,xl,xr]
    omega
  intro u ne
  have d := movingOneWallVertex_aux_diff σ u ne
  by_cases h1 : wx u = wx σ
  · have h2 := d.resolve_left (not_not.mpr h1)
    simp [A,h2]
  simp [A,movingOneWallVertex_aux_piece,h1]

private theorem movingOneWallVertex_aux_pair {m : ℕ} (D : Axis ν m) (big : 2 ≤ ν) (k : Fin ν) :
    ∃ i j : Fin ν, i.val+1 = j.val ∧ (k = i ∨ k = j) ∧ D.l i ≤ D.l k ∧ D.u k ≤ D.u j := by
  by_cases h : k.val+1 < ν
  · let j : Fin ν := ⟨k.val+1,h⟩
    have a := D.next k j rfl
    have b := D.size j
    exact ⟨k,j,rfl,.inl rfl,le_rfl,by omega⟩
  let i : Fin ν := ⟨k.val-1,by omega⟩
  have hi : i.val+1 = k.val := by simp only [i]; omega
  have a := D.next i k hi
  have b := D.size i
  exact ⟨i,k,hi,.inr rfl,by omega,le_rfl⟩

private def movingOneWallVertex_aux_near (σ : WallVertex r) (g : Grid ν) :=
  200*g.1.val ≤ wx σ+200 ∧ wx σ ≤ 200*g.1.val+600 ∧
  100*g.2.val ≤ wy σ+100 ∧ wy σ ≤ 100*g.2.val+500

set_option maxHeartbeats 800000 in
private theorem movingOneWallVertex_aux_one (big : 2 ≤ ν)
    (bx : ∀ i, 200*i.val < L.l i ∧ L.u i ≤ 200*i.val+400)
    (by' : ∀ i, 100*i.val < M.l i ∧ M.u i ≤ 100*i.val+400)
    (σ : WallVertex r) (valid : ¬ Exempt σ)
    (gx : ∀ i, L.l i ≤ wx σ → wx σ ≤ L.u i →
      (L.l i = 1 ∨ L.l i+6 ≤ wx σ) ∧ (L.u i = 2*r ∨ wx σ+6 ≤ L.u i))
    (gy : ∀ i, M.l i ≤ wy σ → wy σ ≤ M.u i →
      (M.l i = 1 ∨ M.l i+6 ≤ wy σ) ∧ (M.u i = r ∨ wy σ+6 ≤ M.u i)) :
    ∃ s : Switch ν σ, (∀ b, (⋃ j, s.family b j) = Set.univ) ∧
      (∀ g ∈ s.support (rect L M), movingOneWallVertex_aux_near σ g) ∧
      ∀ b u, wallDist u σ = 1 → ∃ g ∈ s.support (rect L M), u ∈ s.family b g := by
  obtain ⟨a,b,c,d⟩ := movingOneWallVertex_aux_point σ
  obtain ⟨i,x1,x2⟩ := L.full _ a b
  obtain ⟨j,y1,y2⟩ := M.full _ c d
  have hx := gx _ x1 x2
  have hy := gy _ y1 y2
  obtain ⟨s,cov,home,small⟩ : ∃ s : Switch ν σ, (∀ b, (⋃ j, s.family b j) = Set.univ) ∧
      (i,j) ∈ s.support (rect L M) ∧
      ∀ g ∈ s.support (rect L M), g = (i,j) ∨ (grid ν).Adj (i,j) g := by
    by_cases interior : L.l i+5 ≤ wx σ ∧ wx σ+5 ≤ L.u i
    · obtain ⟨p,q,e,mem,lp,uq⟩ := movingOneWallVertex_aux_pair L big i
      obtain ⟨s,cov,sup⟩ := movingOneWallVertex_aux_horizontal L M σ p q j e (by omega) (by omega) y1 y2
      refine ⟨s,cov,?_,?_⟩
      · rw [sup]; rcases mem with rfl|rfl <;> simp
      rw [sup]
      intro g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      have adj : (grid ν).Adj (p,j) (q,j) := (movingOneWallVertex_aux_step_iff _ _).mpr (.inl ⟨e,rfl⟩)
      rcases mem with rfl|rfl <;> rcases hg with rfl|rfl <;>
        first | exact Or.inl rfl | exact Or.inr adj | exact Or.inr adj.symm
    have ends : wx σ ≤ 8 ∨ 2*r ≤ wx σ+8 := by omega
    have middle : M.l j+5 ≤ wy σ ∧ wy σ+5 ≤ M.u j := by
      by_contra h
      have rim : wy σ ≤ 8 ∨ r ≤ wy σ+8 := by omega
      apply valid
      refine ⟨if wx σ ≤ 8 then 1 else 2*r,by split <;> simp,
        if wy σ ≤ 8 then 1 else r,by split <;> simp,?_⟩
      change max (Nat.dist (wx σ) _) (Nat.dist (wy σ) _) ≤ 20
      dsimp only
      unfold Nat.dist
      split_ifs <;> omega
    obtain ⟨p,q,e,mem,lp,uq⟩ := movingOneWallVertex_aux_pair M big j
    obtain ⟨s,cov,sup⟩ := movingOneWallVertex_aux_vertical L M σ i p q e x1 x2 (by omega) (by omega)
    refine ⟨s,cov,?_,?_⟩
    · rw [sup]; rcases mem with rfl|rfl <;> simp
    rw [sup]
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    have adj : (grid ν).Adj (i,p) (i,q) := (movingOneWallVertex_aux_step_iff _ _).mpr (.inr (.inr (.inl ⟨e,rfl⟩)))
    rcases mem with rfl|rfl <;> rcases hg with rfl|rfl <;>
      first | exact Or.inl rfl | exact Or.inr adj | exact Or.inr adj.symm
  refine ⟨s,cov,?_,?_⟩
  · intro g hg
    have close := small g hg
    rw [movingOneWallVertex_aux_step_iff] at close
    simp only [movingOneWallVertex_aux_step,Prod.ext_iff,Fin.ext_iff] at close
    have := bx i
    have := by' j
    unfold movingOneWallVertex_aux_near
    omega
  intro z u dist
  have sz := movingOneWallVertex_aux_point u
  change max (Nat.dist (wx u) (wx σ)) (Nat.dist (wy u) (wy σ)) = 1 at dist
  unfold Nat.dist at dist
  have old : u ∈ rect L M (i,j) := ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (show u ∈ ⋃ g, s.family z g by rw [cov]; trivial)
  refine ⟨g,?_,hg⟩
  by_contra ng
  have eq : s.family z g = rect L M g := by_contra fun ne ↦ ng ⟨z,ne⟩
  rw [eq] at hg
  exact ng ((patchMove_aux_unique (movingOneWallVertex_aux_part L M).1.1 old hg) ▸ home)

private theorem movingOneWallVertex_aux_far {c : ℕ} {σ τ : WallVertex r} {g h : Grid ν}
    (sep : cFar c ≤ wallDist σ τ) (p : movingOneWallVertex_aux_near σ g) (q : movingOneWallVertex_aux_near τ h) :
    max 2 c ≤ gridDist g h := by
  change cFar c ≤ max (Nat.dist (wx σ) (wx τ)) (Nat.dist (wy σ) (wy τ)) at sep
  unfold movingOneWallVertex_aux_near at p q
  unfold gridDist boxDist coords
  unfold cFar Nat.dist at *
  omega

private theorem movingOneWallVertex_aux_depth {c : ℕ} {σ : WallVertex r} {g : Grid (r/100)}
    (size : cFar c ≤ r) (near : NearCenter σ) (p : movingOneWallVertex_aux_near σ g) :
    c ≤ depth g := by
  change 500 * Nat.dist (wx σ) r ≤ r ∧ 250 * Nat.dist (2 * wy σ) r ≤ r at near
  unfold movingOneWallVertex_aux_near at p
  unfold depth
  unfold cFar Nat.dist at *
  omega

end

/-- Lemma D.9 (Moving one wall vertex). For the constants fixed in Section D.5 and
sufficiently large r, the nonexempt separated sites of at most two colors have separated
measured grid vertices, deep for central sites. For every binary N with even rows and
every ξ, the grid minor X_A of X_N keeps each reading at its original label. The rows of A
are even, and the column at g_σ is c_σ + ξ_σ N[·,v_σ] with c independent of ξ. -/
theorem movingOneWallVertex (D p : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p) (cSep k : ℕ)
    -- Lemma 8.4 gives a correction of rank at most k on the separated set Π. If Π is deep,
    -- each corrected row has weight at most one. For Π = S ⊔ S′ with S deep,
    -- a correction of rank at most k leaves no row meeting both sides.
    (hsep : BinarySparseConstants p (Nat.log 2 D) cSep k) :
    ∃ r₀ : ℕ, ∀ r : ℕ, max 4 r₀ ≤ r →
      ∀ (d : WallEdge r → ℕ) (sites : Set (WallVertex r)),
        (∀ σ ∈ sites, ¬ Exempt σ) → (color cSep '' sites).ncard ≤ 2 →
        sites.Pairwise (fun σ τ ↦ cFar cSep ≤ wallDist σ τ) →
        ∀ v : sites → Vertex d, (∀ σ, owner d (v σ) = σ.val) →
          let ν := r / 100
          ∃ g : sites → Grid ν,
            Pairwise (fun σ τ ↦ cSep ≤ gridDist (g σ) (g τ)) ∧
            (∀ σ, NearCenter σ.val → cSep ≤ depth (g σ)) ∧
            ∀ (I : Type) [Fintype I] (N : Matrix I (Vertex d) (ZMod 2)),
              (∀ i, ∑ u, N i u = 0) → ∃ c : sites → I → ZMod 2, ∀ ξ : sites → ZMod 2,
                ∃ (A : Matrix I (Grid ν) (ZMod 2)) (rev : GridEdge ν → Bool),
                  -- The section pins Y to zero. Every reading .inr i survives at its own label.
                  -- By injectivity, f sends the grid edges .inl e to distinct surviving wall steps.
                  (∃ (Y : Set (Step d ⊕ I)) (f : GridEdge ν ⊕ I ↪ ↥(Yᶜ)),
                    (∀ i, (f (.inr i)).val = .inr i) ∧
                    (sect (X (subdivision d) N) Yᶜ).map (read (ZMod 2) f) =
                      X (orient (gridSteps ν ν) rev) A) ∧
                  (∀ i, ∑ g, A i g = 0) ∧
                  ∀ σ, A.col (g σ) = c σ + ξ σ • N.col (v σ) := by
  refine ⟨cFar cSep,?_⟩
  intro r big d sites valid colors sep v hv
  have size := (max_le_iff.mp big).2
  have hr : 2 ≤ r := by omega
  have hn : 2 ≤ r/100 := by unfold cFar at size; omega
  obtain ⟨s,hs,us,col⟩ := movingOneWallVertex_aux_shift colors Prod.fst (.inl rfl)
  obtain ⟨t,ht,ut,row⟩ := movingOneWallVertex_aux_shift colors Prod.snd (.inr rfl)
  obtain ⟨L,bx,gx⟩ := movingOneWallVertex_aux_axis (m:=2*r) (.inr rfl) hs us hn (by omega) (by omega)
  obtain ⟨M,by',gy⟩ := movingOneWallVertex_aux_axis (m:=r) (.inl rfl) ht ut hn (by omega) (by omega)
  choose S cov near localize using fun i : sites ↦ movingOneWallVertex_aux_one L M hn bx by' i.val
    (valid _ i.property) (fun j a b ↦ gx j _ a b (col _ i.property))
    (fun j a b ↦ gy j _ a b (row _ i.property))
  let R := movingOneWallVertex_aux_R L M
  have part := movingOneWallVertex_aux_part L M
  have apart (i j : sites) (ne : i ≠ j) : cFar cSep ≤ wallDist i.val j.val :=
    sep i.property j.property (fun eq ↦ ne (Subtype.ext eq))
  have separated : SeparatedSwitches R sites S := by
    refine ⟨fun i b ↦ (cov i b).trans part.2.symm,?_,?_⟩
    · intro i j ne
      have dist := apart i j ne
      have far (g h) (a : g ∈ (S i).support R) (b : h ∈ (S j).support R) :
          2 ≤ gridDist g h :=
        le_trans (le_max_left _ _) (movingOneWallVertex_aux_far dist (near i _ a) (near j _ b))
      refine ⟨by unfold cFar at dist; omega,Set.disjoint_left.mpr ?_,?_⟩
      · intro g a b
        have := far g g a b
        simp [gridDist,boxDist,Nat.dist] at this
      rintro ⟨g,a,h,b,adj⟩
      have f := far _ _ a b
      rw [movingOneWallVertex_aux_step_iff] at adj
      unfold movingOneWallVertex_aux_step at adj
      unfold gridDist boxDist coords Nat.dist at f
      omega
    intro i b u e
    obtain ⟨g,hg,mem⟩ := localize i b u e
    exact ⟨g,mem,.inl hg⟩
  obtain ⟨g,hg,readings⟩ := movingOneWallVertex_aux_apply hr hn part separated v hv
  refine ⟨g,?_,fun i center ↦ movingOneWallVertex_aux_depth size center (near i _ (hg i)),readings⟩
  intro i j ne
  exact le_trans (le_max_right _ _) (movingOneWallVertex_aux_far (apart i j ne) (near i _ (hg i)) (near j _ (hg j)))

end GroupOptimization.DeltaModularIP.RegularPatches
