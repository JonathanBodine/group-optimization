import GroupOptimization.GroupConstrainedIP.OptimizationOverFlows
import GroupOptimization.GroupConstrainedIP.OptimizationOverPotentials
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Proximity

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM.Machine
open scoped Classical

open Assembly Signed Circuits Ports ResiduePatterns

variable {n b k : ℕ}

open GroupSFM hiding Table
open StarRefinement Traces

open private replacingMarkerSets_aux_env replacingMarkerSets_aux_flat
  replacingMarkerSets_aux_flatten replacingMarkerSets_aux_nz
  replacingMarkerSets_aux_output replacingMarkerSets_aux_p
  replacingMarkerSets_aux_result replacingMarkerSets_aux_run
  replacingMarkerSets_aux_spec replacingMarkerSets_aux_tag
  replacingMarkerSets_aux_unflatten replacingMarkerSets_aux_zero
  from GroupOptimization.GroupConstrainedIP.Lemmas.MarkerSets

/-- Kernel identity for Lemma 5.3. Assume projection to J is bijective on the real image.
The remaining coordinates in I are P times the J coordinates over both ℝ and ℤ,
with [−P I] TU. Here Jᶜ is taken within I and i.val forgets membership in J or Jᶜ. -/
theorem projectionKernel :
    ∀ (S : SignedTree n b k), S.Valid → ∀ U, Subtree S U →
      ∀ (I : Set (Coordinates n k)), I ⊆ scope S U →
      ∀ J : Finset I, ImageBasis S U I J →
        ∃ P : Matrix ↥(Jᶜ) J ℤ, TotallyUnimodular ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)) ∧
          (∀ y : I → ℤ, jointImage S U I y ↔
            (fun i : ↥(Jᶜ) ↦ y i.val) = P *ᵥ (fun i ↦ y i.val)) ∧
          ∀ y : I → ℝ, jointImage S U I y ↔
            (fun i : ↥(Jᶜ) ↦ y i.val) = realMat P *ᵥ (fun i ↦ y i.val) := by
  intro S V U _ I hi J h
  exact Traces.basisKernel V hi h

/-- Lemma 5.3. Look up a tree coordinate in a specified block of I. Failure means
that the corresponding position in the full array is padding. -/
def blockIndex {I : Set (Coordinates n k)} (J : Finset I) (i : Coordinates n k) : Option J :=
  if hi : i ∈ I then
    if hj : (⟨i,hi⟩ : I) ∈ J then some ⟨⟨i,hi⟩,hj⟩ else none
  else none

/-- Lemma 5.3. The basis search receives only the tree and masks for U and I. -/
def projectionInput (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k)) :=
  Value.pair S.encode (.pair (.mask U) (coordinateArray fun i ↦ .bit (decide (i ∈ I))))

/-- Lemma 5.3. The basis mask has a bit for every tree coordinate and is zero off I. -/
def basisMask {I : Set (Coordinates n k)} (J : Finset I) :=
  coordinateArray fun i ↦ .bit (blockIndex J i).isSome

/-- Lemma 5.3. Encode P in tree order. Rows outside I ∖ J and columns outside J are
padding. Restricting to the supplied masks recovers all the entries of P. -/
def projectionOutput (I : Set (Coordinates n k)) (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ) :=
  coordinateArray fun r : Coordinates n k ↦ coordinateArray fun c : Coordinates n k ↦
    match blockIndex Jᶜ r, blockIndex J c with
    | some i, some j => tuEntry (P i j)
    | _, _ => tuEntry 0

/-- Lemma 5.3. With Jᶜ taken inside I, the TU matrix [−P I] describes the projected
joint solutions over both rings. Over ℤ the equivalence includes integral lifting. -/
def JointProjection (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k))
    (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ) :=
  TotallyUnimodular ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)) ∧
  -- Over ℤ the equation y_{I ∖ J} = P y_J also guarantees an integral lift.
  (∀ y : I → ℤ, jointImage S U I y ↔
    (fun i : ↥(Jᶜ) ↦ y i.val) = P *ᵥ (fun i ↦ y i.val)) ∧
  -- Over ℝ the same equation y_{I ∖ J} = P y_J uses P cast to the reals.
  ∀ y : I → ℝ, jointImage S U I y ↔
    (fun i : ↥(Jᶜ) ↦ y i.val) = realMat P *ᵥ (fun i ↦ y i.val)

/-- Lemma 5.3. The basis search returns J and P together from just S, U and I. -/
def ChoosesBasis (q : ICode) (d e : ℕ) (S : SignedTree n b k) (U : Finset (Fin b))
    (I : Set (Coordinates n k)) :=
  let input := projectionInput S U I
  Runs q d e (input.words + input.width) input fun out ↦
    ∃ (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ), ImageBasis S U I J ∧
      JointProjection S U I J P ∧ out = .pair (basisMask J) (projectionOutput I J P)

/-- Lemma 5.3. When J is supplied, compute the projection on that very basis. -/
def ProjectsOnBasis (q : ICode) (d e : ℕ) (S : SignedTree n b k) (U : Finset (Fin b))
    (I : Set (Coordinates n k)) (J : Finset I) :=
  let input := Value.pair (projectionInput S U I) (basisMask J)
  Runs q d e (input.words + input.width) input fun out ↦
    ∃ P : Matrix ↥(Jᶜ) J ℤ, JointProjection S U I J P ∧ out = projectionOutput I J P

-- Elimination is performed over the field of three elements. On ternary
-- entries reduction is reversible. We first verify that this reduction
-- commutes with matching and with fixing a subset of the coordinates at zero.
private abbrev jointTUSystem_aux_F := ZMod 3

section
local notation "𝔽" => jointTUSystem_aux_F
variable {S : SignedTree n b k} {U : Finset (Fin b)} {Z : Set (Coordinates n k)}

private theorem jointTUSystem_aux_liftTU {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α β ℤ) (ha : TotallyUnimodular A)
    (x : β → 𝔽) (hx : castM 𝔽 A *ᵥ x = 0) :
    ∃ y : β → ℤ, A *ᵥ y = 0 ∧ ∀ i, (y i : 𝔽) = x i := by
  let z := fun i ↦ (x i).valMinAbs
  have hz (i) : (z i : 𝔽) = x i := ZMod.coe_valMinAbs _
  have div (i) : ∃ d : ℤ, (A *ᵥ z) i = 3*d := by
    change (3 : ℤ) ∣ _
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [castM,mulVec,dotProduct,hz] using congrFun hx i
  choose d hd using div
  obtain ⟨B,_,he⟩ := Traces.project A (1 : Matrix α α ℤ) (by
    apply Traces.append ha
    intro i
    exact ⟨i,by ext; simp [Matrix.one_apply,Pi.single_apply]⟩)
  have key (w : α → ℤ) : B *ᵥ w = 0 ↔ ∃ y, A *ᵥ y = w := by
    simpa using he ℤ w
  have zero : B *ᵥ d = 0 := by
    have h := (key (3 • d)).mpr ⟨z,by ext i; simp [hd]⟩
    rw [mulVec_smul] at h
    ext i
    have hh := congrFun h i
    simp at hh
    simpa using hh
  obtain ⟨w,hw⟩ := (key d).mp zero
  refine ⟨z - 3 • w,?_,fun i ↦ ?_⟩
  · rw [mulVec_sub,mulVec_smul,hw]
    ext i
    simp [hd]
  simp [hz,show (3 : 𝔽) = 0 by decide]

private theorem jointTUSystem_aux_local (V : S.Valid) (u : Fin b)
    {x : Coordinates n k → 𝔽} (hx : Joint S {u} x) (hz : ∀ a ∈ Z, x a = 0) :
    ∃ y : Coordinates n k → ℤ, Joint S {u} y ∧ (∀ a, (y a : 𝔽) = x a) ∧
      ∀ a ∈ Z, y a = 0 := by
  obtain ⟨ha,h⟩ := replacingMarkerSets_aux_spec S u V
  let I := Cols S u
  let L := {i : I // i.val ∈ Z}
  let B : Matrix L I ℤ := fun i ↦ Pi.single i.val 1
  let A := replacingMarkerSets_aux_result S u
  have hu : TotallyUnimodular (A.fromRows B) :=
    ha.fromRows_unitlike fun _ i ↦ ⟨i.val,1,rfl⟩
  have hh : castM 𝔽 (A.fromRows B) *ᵥ (fun i ↦ x i.val) = 0 := by
    ext (i|i)
    · exact congrFun ((h 𝔽 x).mpr hx) i
    change (fun j ↦ (B i j : 𝔽)) ⬝ᵥ (fun j ↦ x j.val) = 0
    simp [B,dotProduct,Pi.single_apply,ite_mul,hz _ i.property]
  obtain ⟨w,hw,hc⟩ := jointTUSystem_aux_liftTU _ hu _ hh
  rw [fromRows_mulVec] at hw
  let y := fun a ↦ if ha : a ∈ scope S {u} then w ⟨a,ha⟩ else (x a).valMinAbs
  refine ⟨y,(h ℤ y).mp ?_,fun a ↦ ?_,fun a hza ↦ ?_⟩
  · have e : A *ᵥ w = 0 := funext fun i ↦ congrFun hw (.inl i)
    simpa [y,A] using e
  · unfold y
    split
    · exact hc _
    exact ZMod.coe_valMinAbs _
  unfold y
  split
  · next ha =>
    let i : L := ⟨⟨a,ha⟩,hza⟩
    have e : B i ⬝ᵥ w = 0 := congrFun hw (.inr i)
    simpa [B,dotProduct,Pi.single_apply,ite_mul,i] using e
  rw [hz _ hza,ZMod.valMinAbs_zero]

private theorem jointTUSystem_aux_linear {R : Type} [CommRing R] (V : S.Valid)
    {x y : Coordinates n k → R} (hx : Joint S U x) (hy : Joint S U y) (a : R) :
    Joint S U (fun i ↦ x i + a * y i) := by
  apply atNode.mpr
  intro u hu
  obtain ⟨_,h⟩ := replacingMarkerSets_aux_spec S u V
  apply (h R _).mp
  change castM R _ *ᵥ ((fun i : Cols S u ↦ x i.val) + a • (fun i : Cols S u ↦ y i.val)) = 0
  rw [mulVec_add,mulVec_smul,(h R x).mpr (single hx hu),(h R y).mpr (single hy hu),
    smul_zero,add_zero]

private theorem jointTUSystem_aux_adjust (V : S.Valid) {u : Fin b} (hu : u ∈ U)
    {j : Fin k} (hj : S.incident u j) {y : Coordinates n k → ℤ}
    (hy : Joint S U y) (hz : ∀ a ∈ Z, y a = 0)
    (t : Fin 3 → ℤ) (ht : Balance t)
    (h₀ : ∀ i, port y j i = 0 → t i = 0)
    (hc : ∀ i, (t i : 𝔽) = ((port y j i : ℤ) : 𝔽)) :
    ∃ w : Coordinates n k → ℤ, Joint S U w ∧ (∀ a, (w a : 𝔽) = (y a : 𝔽)) ∧
      (∀ a ∈ Z, w a = 0) ∧ port w j = t := by
  let z := fun a ↦ (y a : ℝ)
  have triple : ∃ i l r : Fin 3, Together (port z j i) (port z j l) ∧
      (∀ a, a = i ∨ a = l ∨ a = r) ∧ ∀ b, Balance b → b i + b l + b r = 0 := by
    by_cases h : Together (port z j 0) (port z j 1)
    · exact ⟨0,1,2,h,by decide,fun _ h ↦ h⟩
    by_cases h' : Together (port z j 1) (port z j 2)
    · exact ⟨1,2,0,h',by decide,fun b hb ↦ by unfold Balance at hb; omega⟩
    have hu' : Together (port z j 0) (port z j 2) := by unfold Together at *; grind
    exact ⟨0,2,1,hu',by decide,fun b hb ↦ by unfold Balance at hb; omega⟩
  obtain ⟨i,l,r,hl,all,bal⟩ := triple
  have unit (a b : Fin 3) (hab : Together (port z j a) (port z j b))
      (eq : ∀ q, Balance q → q a + q b + q r = 0) :
      ∃ d : Coordinates n k → ℤ, Joint S U d ∧ (∀ c ∈ Z, d c = 0) ∧
        port d j b = 0 ∧ port y j a + 3 * port d j a = t a := by
    by_cases hn : port y j a = 0
    · exact ⟨0,zeros V,fun _ _ ↦ rfl,rfl,by simp [h₀ _ hn,hn,port]⟩
    have hm : port z j a ≠ 0 := Int.cast_ne_zero.mpr hn
    obtain ⟨w,hw,nw,pw⟩ := extract V (castJoint V hy ℝ) (.inr (j,a)) ⟨_,hu,hj⟩ hm
    have vac : port w j b = 0 := by
      have sign : (0 ≤ port w j a ∧ 0 ≤ port w j b) ∨
          (port w j a ≤ 0 ∧ port w j b ≤ 0) := hab.pair (pw _) (pw _)
      have br : (port w j r).natAbs ≤ 1 := (pw _).bound
      have := eq (port w j) (traceSum hw hu hj)
      change port w j a ≠ 0 at nw
      omega
    have div : (3 : ℤ) ∣ t a - port y j a := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub,hc,sub_self]
    obtain ⟨d,hd⟩ := div
    let c := d * port w j a
    refine ⟨_,jointTUSystem_aux_linear V (zeros V) hw c,fun v hv ↦ ?_,?_,?_⟩
    · rw [(pw v).forced (by simp [hz v hv]),mul_zero,Pi.zero_apply,zero_add]
    · change 0 + c * port w j b = 0
      rw [vac,mul_zero,zero_add]
    change port y j a + 3 * (0 + c * port w j a) = t a
    have ha : (port w j a).natAbs ≤ 1 := (pw _).bound
    change port w j a ≠ 0 at nw
    unfold c
    rcases show port w j a = 1 ∨ port w j a = -1 by omega with e|e <;> rw [e] <;> linarith
  obtain ⟨x,hx,zx,xb,xa⟩ := unit i l hl bal
  obtain ⟨v,hv,zv,va,vb⟩ := unit l i hl.symm (fun q h ↦ by rw [add_comm (q l)]; exact bal q h)
  let w := fun a ↦ y a + 3 * x a + 3 * v a
  have hw : Joint S U w := jointTUSystem_aux_linear V (jointTUSystem_aux_linear V hy hx 3) hv 3
  refine ⟨w,hw,fun a ↦ by simp [w,show (3 : 𝔽) = 0 by decide],
    fun a ha ↦ by simp [w,hz a ha,zx a ha,zv a ha],?_⟩
  have e₁ : port w j i = t i := by simp [port,w] at va xa ⊢; simp [va,xa]
  have e₂ : port w j l = t l := by simp [port,w] at xb vb ⊢; simp [xb,vb]
  have := bal (port w j) (traceSum hw hu hj)
  have := bal t ht
  ext a
  rcases all a with rfl|rfl|rfl <;> omega
end

section
local notation "𝔽" => jointTUSystem_aux_F
variable {S : SignedTree n b k} {U : Finset (Fin b)} {Z : Set (Coordinates n k)}

private theorem jointTUSystem_aux_triple (a : Fin 3 → 𝔽) (h : a 0 + a 1 + a 2 = 0) :
    ∃ t : Fin 3 → ℤ, Balance t ∧ (∀ i, (t i : 𝔽) = a i) ∧ ∀ i, a i = 0 → t i = 0 := by
  have check : ∀ x y z : 𝔽, x + y + z = 0 → z = 0 →
      x.valMinAbs + y.valMinAbs = 0 := by decide
  refine ⟨![ (a 0).valMinAbs, (a 1).valMinAbs, -((a 0).valMinAbs + (a 1).valMinAbs)],
    by simp [Balance],?_,?_⟩
  · intro i
    fin_cases i <;> simp [ZMod.coe_valMinAbs]
    simpa using neg_eq_of_add_eq_zero_right h
  intro i hi
  fin_cases i <;> simp at hi ⊢
  · simp [hi]
  · simp [hi]
  simpa using congrArg Neg.neg (check _ _ _ h hi)

private theorem jointTUSystem_aux_lift (V : S.Valid) {x : Coordinates n k → 𝔽}
    (hx : Joint S U x) (hz : ∀ a ∈ Z, x a = 0) :
    ∃ y : Coordinates n k → ℤ, Joint S U y ∧ (∀ a, (y a : 𝔽) = x a) ∧
      ∀ a ∈ Z, y a = 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
  by_cases h : ∃ j, S.tree.parent j ∈ U ∧ S.tree.child j ∈ U
  · obtain ⟨j,hp,hc⟩ := h
    let L := U \ S.tree.branch j
    let W := U ∩ S.tree.branch j
    have p : S.tree.parent j ∈ L := Finset.mem_sdiff.mpr ⟨hp,S.tree.outside _⟩
    have c : S.tree.child j ∈ W := Finset.mem_inter.mpr ⟨hc,S.tree.inside _⟩
    have cut {u v} (hu : u ∈ L) (hv : v ∈ W) : u ≠ v := by
      rintro rfl; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hv).2
    have hL : L ⊂ U := ⟨Finset.sdiff_subset,fun f ↦ cut (f hc) c rfl⟩
    have hW : W ⊂ U := ⟨Finset.inter_subset_left,fun f ↦ cut p (f hp) rfl⟩
    obtain ⟨a,ha,ca,za⟩ := ih L hL (restrict hx hL.1)
    obtain ⟨d,hd,cd,zd⟩ := ih W hW (restrict hx hW.1)
    have bal : port x j 0 + port x j 1 + port x j 2 = 0 := by
      have hb := congrArg (Int.cast (R := 𝔽)) (traceSum ha p (Or.inl rfl))
      simpa [port,ca] using hb
    obtain ⟨t,ht,ct,zt⟩ := jointTUSystem_aux_triple _ bal
    obtain ⟨y,hy,cy,zy,ey⟩ := jointTUSystem_aux_adjust V p (Or.inl rfl) ha za t ht
      (fun i e ↦ zt i ((ca _).symm.trans (by rw [show a (.inr (j,i)) = 0 from e,Int.cast_zero])))
      (fun i ↦ (ct i).trans (ca _).symm)
    obtain ⟨w,hw,cw,zw,ew⟩ := jointTUSystem_aux_adjust V c (Or.inr rfl) hd zd t ht
      (fun i e ↦ zt i ((cd _).symm.trans (by rw [show d (.inr (j,i)) = 0 from e,Int.cast_zero])))
      (fun i ↦ (ct i).trans (cd _).symm)
    let r := fun i ↦ if i ∈ scope S L then y i else w i
    refine ⟨r,?_,fun i ↦ ?_,fun i hi ↦ ?_⟩
    · intro v hv
      by_cases hv' : v ∈ S.tree.branch j
      · have vw : v ∈ W := Finset.mem_inter.mpr ⟨hv,hv'⟩
        suffices he : ∀ i ∈ scope S {v}, r i = w i from
          congrLocal V (single hw vw) he v (by simp)
        intro i hi
        unfold r
        split
        · next e =>
          obtain ⟨l,hl,hil⟩ := e
          obtain ⟨g,m,rfl,hg⟩ := overlap V (cut hl vw) ((loc l i).mpr hil) hi
          have eg : j = g := by
            by_contra ne
            have hc' := S.tree.cut j g ne
            have hn := (Finset.mem_sdiff.mp hl).2
            rcases hg with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hc' <;> tauto
          subst g
          exact congrFun (ey.trans ew.symm) m
        rfl
      have vl : v ∈ L := Finset.mem_sdiff.mpr ⟨hv,hv'⟩
      exact congrLocal (w := r) V (single hy vl)
        (fun i hi ↦ ite_eq_left (belongs hi vl)) v (by simp)
    · unfold r
      split
      · exact (cy _).trans (ca _)
      exact (cw _).trans (cd _)
    unfold r
    split
    · exact zy _ hi
    exact zw _ hi
  have one (u : U) := jointTUSystem_aux_local V u.val (single hx u.property) hz
  choose y hy cy zy using one
  let owns := fun i (u : U) ↦ i ∈ scope S {u.val}
  let w := fun i ↦ if he : ∃ u, owns i u then y he.choose i else (x i).valMinAbs
  refine ⟨w,?_,fun a ↦ ?_,fun a ha ↦ ?_⟩
  · intro v hv
    let u : U := ⟨v,hv⟩
    suffices he : ∀ i ∈ scope S {v}, w i = y u i from congrLocal V (hy u) he v (by simp [u])
    intro i hi
    have ex : ∃ u, owns i u := ⟨u,hi⟩
    have eq : ex.choose = u := by
      apply Subtype.ext
      by_contra ne
      obtain ⟨j,_,_,e⟩ := overlap V ne ex.choose_spec hi
      apply h
      refine ⟨j,?_⟩
      rcases e with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨Subtype.property _,Subtype.property _⟩
    unfold w
    rw [dite_eq_left ex,eq]
  · unfold w
    split
    · exact cy _ _
    exact ZMod.coe_valMinAbs _
  unfold w
  split
  · exact zy _ _ ha
  rw [hz _ ha,ZMod.valMinAbs_zero]
end

section
local notation "𝔽" => jointTUSystem_aux_F
variable {d : ℕ}

private abbrev jointTUSystem_aux_mat (d : ℕ) := Mat 𝔽 d d
private abbrev jointTUSystem_aux_row (d : ℕ) := Fin d → 𝔽

private def jointTUSystem_aux_step (a : jointTUSystem_aux_row d) (T : jointTUSystem_aux_mat d) :
    jointTUSystem_aux_mat d :=
  let v := fun i ↦ a ⬝ᵥ T.col i
  if h : ∃ i, v i ≠ 0 then
    let j := Machine.pick h
    Matrix.of fun i k ↦ T i k - (T i j * v j) * v k
  else T

private def jointTUSystem_aux_span (T : jointTUSystem_aux_mat d) (y : Fin d → 𝔽) :=
  ∃ x, T *ᵥ x = y

private theorem jointTUSystem_aux_step_iff (a : jointTUSystem_aux_row d) (T : jointTUSystem_aux_mat d)
    (y : Fin d → 𝔽) :
    jointTUSystem_aux_span (jointTUSystem_aux_step a T) y ↔
    jointTUSystem_aux_span T y ∧ a ⬝ᵥ y = 0 := by
  let v := fun i ↦ a ⬝ᵥ T.col i
  have he (x : Fin d → 𝔽) : v ⬝ᵥ x = a ⬝ᵥ (T *ᵥ x) := dotProduct_mulVec _ _ _ |>.symm
  simp only [jointTUSystem_aux_step]
  by_cases h : ∃ i, a ⬝ᵥ T.col i ≠ 0
  · rw [dite_eq_left h]
    let j := Machine.pick h
    have hj : v j * v j = 1 :=
      (show ∀ t : 𝔽, t ≠ 0 → t*t = 1 by decide) _ (Machine.pick_spec h)
    let N : jointTUSystem_aux_mat d := fun i k ↦ T i k - (T i j * v j) * v k
    change jointTUSystem_aux_span N y ↔ _
    have eq (x : Fin d → 𝔽) : N *ᵥ x = T *ᵥ x - (v j * (a ⬝ᵥ (T *ᵥ x))) • T.col j := by
      rw [← he]
      ext i
      simp only [N,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,Pi.sub_apply,
        Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
      simp_rw [mul_assoc,← Finset.mul_sum]
      ring
    constructor
    · rintro ⟨x,rfl⟩
      rw [eq]
      constructor
      · exact ⟨x - Pi.single j (v j * (a ⬝ᵥ (T *ᵥ x))),by
          rw [mulVec_sub,mulVec_single]; ext; simp [mul_comm]⟩
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      change _ - _ * v j = 0
      linear_combination -(a ⬝ᵥ (T *ᵥ x)) * hj
    rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,by rw [eq,hx,mul_zero,zero_smul,sub_zero]⟩
  · rw [dite_eq_right h]
    refine ⟨fun hx ↦ ⟨hx,?_⟩,And.left⟩
    obtain ⟨x,rfl⟩ := hx
    have hv : v = 0 := funext fun i ↦ not_not.mp fun ht ↦ h ⟨i,ht⟩
    rw [← he,hv,zero_dotProduct]

private def jointTUSystem_aux_solve (rows : List (jointTUSystem_aux_row d))
    (T : jointTUSystem_aux_mat d) := rows.foldr jointTUSystem_aux_step T

private def jointTUSystem_aux_all (blocks : List (List (jointTUSystem_aux_row d)))
    (T : jointTUSystem_aux_mat d) := blocks.foldr jointTUSystem_aux_solve T

private theorem jointTUSystem_aux_all_iff (blocks : List (List (jointTUSystem_aux_row d)))
    (T : jointTUSystem_aux_mat d) (y : Fin d → 𝔽) :
    jointTUSystem_aux_span (jointTUSystem_aux_all blocks T) y ↔
      jointTUSystem_aux_span T y ∧ ∀ A ∈ blocks, ∀ a ∈ A, a ⬝ᵥ y = 0 := by
  have solve (rows : List (jointTUSystem_aux_row d)) (N : jointTUSystem_aux_mat d) :
      jointTUSystem_aux_span (jointTUSystem_aux_solve rows N) y ↔
        jointTUSystem_aux_span N y ∧ ∀ a ∈ rows, a ⬝ᵥ y = 0 := by
    induction rows with
    | nil => simp [jointTUSystem_aux_solve]
    | cons a rows ih =>
      change jointTUSystem_aux_span (jointTUSystem_aux_step a (jointTUSystem_aux_solve rows N)) y ↔ _
      rw [jointTUSystem_aux_step_iff,ih]
      simp only [List.forall_mem_cons]
      tauto
  induction blocks with
  | nil => simp [jointTUSystem_aux_all]
  | cons A blocks ih =>
    change jointTUSystem_aux_span (jointTUSystem_aux_solve A (jointTUSystem_aux_all blocks T)) y ↔ _
    refine (solve A (jointTUSystem_aux_all blocks T)).trans ?_
    simp only [ih,List.forall_mem_cons]
    tauto
end

section
local notation "𝔽" => jointTUSystem_aux_F
variable (S : SignedTree n b k) (U : Finset (Fin b)) (Z : Set (Coordinates n k))

private def jointTUSystem_aux_block (u : Fin b) : List (jointTUSystem_aux_row (n+k*3)) :=
  if u ∈ U then
    List.ofFn fun i j ↦
      let a := (replacingMarkerSets_aux_flat n k).symm j
      if ha : a ∈ scope S {u} then ((replacingMarkerSets_aux_result S u i ⟨a,ha⟩ : ℤ) : 𝔽)
      else 0
  else []

private def jointTUSystem_aux_start : jointTUSystem_aux_mat (n+k*3) :=
  fun i j ↦ if (replacingMarkerSets_aux_flat n k).symm i ∈ Z then 0 else if i = j then 1 else 0

private def jointTUSystem_aux_space :=
  jointTUSystem_aux_all (List.ofFn (jointTUSystem_aux_block S U)) (jointTUSystem_aux_start Z)

private theorem jointTUSystem_aux_space_iff (V : S.Valid) (y : Fin (n+k*3) → 𝔽) :
    jointTUSystem_aux_span (jointTUSystem_aux_space S U Z) y ↔
      Joint S U (y ∘ replacingMarkerSets_aux_flat n k) ∧
      ∀ a ∈ Z, y (replacingMarkerSets_aux_flat n k a) = 0 := by
  let f := replacingMarkerSets_aux_flat n k
  have start : jointTUSystem_aux_span (jointTUSystem_aux_start Z) y ↔ ∀ a ∈ Z, y (f a) = 0 := by
    constructor
    · rintro ⟨x,rfl⟩ a ha
      simp [jointTUSystem_aux_start,mulVec,dotProduct,f,ha]
    intro h
    refine ⟨y,?_⟩
    ext i
    by_cases hi : f.symm i ∈ Z
    · have hz : y i = 0 := by simpa using h _ hi
      simp [jointTUSystem_aux_start,mulVec,dotProduct,show replacingMarkerSets_aux_flat n k = f from rfl,hi,hz]
    simp [jointTUSystem_aux_start,mulVec,dotProduct,show replacingMarkerSets_aux_flat n k = f from rfl,hi,ite_mul]
  rw [jointTUSystem_aux_space,jointTUSystem_aux_all_iff,start,and_comm,atNode]
  refine and_congr ?_ Iff.rfl
  simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  apply forall_congr'
  intro u
  by_cases hu : u ∈ U
  · rw [jointTUSystem_aux_block,ite_eq_left hu,← (replacingMarkerSets_aux_spec _ _ V).2 𝔽]
    simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
      forall_const,hu]
    rw [funext_iff]
    apply forall_congr'
    intro i
    apply Iff.of_eq
    congr 1
    simp only [mulVec,dotProduct,castM,Matrix.map_apply,Function.comp_apply]
    rw [← Equiv.sum_comp f]
    let g := fun a ↦ if ha : a ∈ scope S {u} then
      ((replacingMarkerSets_aux_result S u i ⟨a,ha⟩ : ℤ) : 𝔽) * y (f a) else 0
    have sum : ∑ a, g a = ∑ a : Cols S u, g a.val := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun a ↦ a ∈ scope S {u})
        (p := fun a ↦ a ∈ scope S {u}) (by simp) g,Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by by_cases e : a ∈ scope S {u} <;> simp [g,e]
    simpa [g,f,dite_mul] using sum
  simp [jointTUSystem_aux_block,hu]
end

section
local notation "𝔽" => jointTUSystem_aux_F
variable {S : SignedTree n b k} {U : Finset (Fin b)} {Z I : Set (Coordinates n k)}

private def jointTUSystem_aux_active (S : SignedTree n b k) (U : Finset (Fin b))
    (Z : Set (Coordinates n k)) (a : Coordinates n k) :=
  ∃ j, jointTUSystem_aux_space S U Z (replacingMarkerSets_aux_flat n k a) j ≠ 0

private theorem jointTUSystem_aux_active_iff (V : S.Valid) {a : Coordinates n k}
    (ha : a ∈ scope S U) :
    jointTUSystem_aux_active S U Z a ↔
      ∃ x : Coordinates n k → ℝ, Joint S U x ∧ (∀ i ∈ Z, x i = 0) ∧ x a ≠ 0 := by
  let f := replacingMarkerSets_aux_flat n k
  let T := jointTUSystem_aux_space S U Z
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hx,hz⟩ := (jointTUSystem_aux_space_iff S U Z V (T.col j)).mp
      ⟨Pi.single j 1,mulVec_single_one _ _⟩
    obtain ⟨y,hy,hc,zy⟩ := jointTUSystem_aux_lift V hx hz
    refine ⟨_,castJoint V hy ℝ,fun i hi ↦ by rw [zy i hi,Int.cast_zero],Int.cast_ne_zero.mpr ?_⟩
    intro e
    exact hj ((hc a).symm.trans (by rw [e,Int.cast_zero]))
  rintro ⟨x,hx,hz,hn⟩
  obtain ⟨w,hw,nw,pw⟩ := extract V hx a ha hn
  let z := fun i ↦ (w (f.symm i) : 𝔽)
  have hs : jointTUSystem_aux_span T z := by
    apply (jointTUSystem_aux_space_iff S U Z V z).mpr
    simp only [Function.comp_def,z,show replacingMarkerSets_aux_flat n k = f from rfl,
      Equiv.symm_apply_apply]
    exact ⟨castJoint V hw 𝔽,fun i hi ↦ by rw [(pw i).forced (hz i hi),Int.cast_zero]⟩
  obtain ⟨v,hv⟩ := hs
  by_contra h
  have zero : ∀ j, T (f a) j = 0 := fun j ↦ not_not.mp fun he ↦ h ⟨j,he⟩
  have he := congrFun hv (f a)
  simp [mulVec,dotProduct,zero,z] at he
  have hb := (pw a).bound
  rcases show w a = 1 ∨ w a = -1 by omega with e|e <;> simp [e] at he

private def jointTUSystem_aux_prior (I : Set (Coordinates n k)) (a : Coordinates n k) :=
  {i | i ∈ I ∧ replacingMarkerSets_aux_flat n k i < replacingMarkerSets_aux_flat n k a}

private def jointTUSystem_aux_basis (S : SignedTree n b k) (U : Finset (Fin b))
    (I : Set (Coordinates n k)) : Finset I :=
  Finset.univ.filter fun a ↦ jointTUSystem_aux_active S U (jointTUSystem_aux_prior I a.val) a.val

private theorem jointTUSystem_aux_basis_ok (V : S.Valid) (hi : I ⊆ scope S U) :
    ImageBasis S U I (jointTUSystem_aux_basis S U I) := by
  let J := jointTUSystem_aux_basis S U I
  let f := replacingMarkerSets_aux_flat n k
  have step (a : I) : a ∈ J ↔
      ∃ x : Coordinates n k → ℝ, Joint S U x ∧
        (∀ i ∈ jointTUSystem_aux_prior I a.val, x i = 0) ∧ x a.val ≠ 0 := by
    simp only [J,jointTUSystem_aux_basis,Finset.mem_filter,Finset.mem_univ,true_and]
    exact jointTUSystem_aux_active_iff V (hi a.property)
  intro z
  have fill (m : ℕ) : ∃ x : Coordinates n k → ℝ, Joint S U x ∧
      ∀ i : J, (f i.val.val).val < m → x i.val.val = z i := by
    induction m with
    | zero => exact ⟨0,zeros V,by simp⟩
    | succ m ih =>
      obtain ⟨x,hx,h⟩ := ih
      by_cases eq : ∃ i : J, (f i.val.val).val = m
      · obtain ⟨i,rfl⟩ := eq
        obtain ⟨w,hw,zero,hn⟩ := (step i.val).mp i.property
        refine ⟨_,jointTUSystem_aux_linear V hx hw ((z i - x i.val.val) / w i.val.val),?_⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|e
        · rw [zero j.val.val ⟨j.val.property,lt⟩,mul_zero,add_zero,h _ lt]
        have he : j = i := Subtype.ext (Subtype.ext (f.injective (Fin.ext e)))
        subst j
        rw [div_mul_cancel₀ _ hn]
        ring
      exact ⟨x,hx,fun i hh ↦ h i (lt_of_le_of_ne (Nat.le_of_lt_succ hh) (fun e ↦ eq ⟨i,e⟩))⟩
  obtain ⟨x,hx,h⟩ := fill (n+k*3)
  refine ⟨fun a ↦ x a.val,⟨⟨x,hx,fun _ ↦ rfl⟩,fun i ↦ h i (f _).isLt⟩,?_⟩
  rintro y ⟨⟨w,hw,hy⟩,hey⟩
  let t := fun i ↦ w i + (-1) * x i
  have ht : Joint S U t := jointTUSystem_aux_linear V hw hx _
  have zero (m : ℕ) (a : I) (ha : (f a.val).val = m) : t a.val = 0 := by
    induction m using Nat.strong_induction_on generalizing a with
    | ind m ih =>
      by_contra hn
      have hj : a ∈ J := (step a).mpr ⟨t,ht,fun i hi ↦
        ih (f i).val (ha ▸ (show (f i).val < (f a.val).val from hi.2)) ⟨i,hi.1⟩ rfl,hn⟩
      let j : J := ⟨a,hj⟩
      apply hn
      unfold t
      rw [hy,show y a = z j from hey j,show x a.val = z j from h j (f _).isLt]
      ring
  funext a
  rw [← hy]
  simpa [t,sub_eq_add_neg,← sub_eq_zero] using zero _ a rfl
end

section
local notation "𝔽" => jointTUSystem_aux_F
variable {S : SignedTree n b k} {U : Finset (Fin b)}
    {I : Set (Coordinates n k)} {J : Finset I}

private def jointTUSystem_aux_set (J : Finset I) : Set (Coordinates n k) :=
  {a | (blockIndex J a).isSome}

private theorem jointTUSystem_aux_mem (a : Coordinates n k) :
    a ∈ jointTUSystem_aux_set J ↔ ∃ j : J, j.val.val = a := by
  by_cases ha : a ∈ I
  · by_cases hj : (⟨a,ha⟩ : I) ∈ J
    · exact iff_of_true (by simp [jointTUSystem_aux_set,blockIndex,ha,hj]) ⟨⟨⟨a,ha⟩,hj⟩,rfl⟩
    simp only [jointTUSystem_aux_set,Set.mem_ofPred_eq,blockIndex,dite_eq_left ha,
      dite_eq_right hj,Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨j,rfl⟩
    exact hj j.property
  simp only [jointTUSystem_aux_set,Set.mem_ofPred_eq,blockIndex,dite_eq_right ha,
    Option.isSome_none,Bool.false_eq_true,false_iff]
  rintro ⟨j,rfl⟩
  exact ha j.val.property

private def jointTUSystem_aux_other (J : Finset I) (c : Coordinates n k) :=
  {a | a ∈ jointTUSystem_aux_set J ∧ a ≠ c}

private def jointTUSystem_aux_coeff {d : ℕ} (T : jointTUSystem_aux_mat d) (r c : Fin d) : 𝔽 :=
  if h : ∃ j, T c j ≠ 0 then
    T r (Machine.pick h) * T c (Machine.pick h)
  else 0

private theorem jointTUSystem_aux_readCoeff (V : S.Valid) (hi : I ⊆ scope S U)
    (h : ImageBasis S U I J) {P : Matrix ↥(Jᶜ) J ℤ} (hp : JointProjection S U I J P)
    (r : ↥(Jᶜ)) (c : J) :
    let f := replacingMarkerSets_aux_flat n k
    let Z := jointTUSystem_aux_other J c.val.val
    let T := jointTUSystem_aux_space S U Z
    (jointTUSystem_aux_coeff T (f r.val.val) (f c.val.val)).valMinAbs = P r c := by
  intro f Z T
  have active : ∃ j, T (f c.val.val) j ≠ 0 := by
    apply (jointTUSystem_aux_active_iff (Z := Z) V (hi c.val.property)).mpr
    obtain ⟨y,⟨⟨x,hx,hxy⟩,hy⟩,_⟩ := h (Pi.single c 1)
    refine ⟨x,hx,?_,by rw [hxy,hy,Pi.single_eq_same]; exact one_ne_zero⟩
    rintro a ⟨ha,hne⟩
    obtain ⟨j,rfl⟩ := (jointTUSystem_aux_mem _).mp ha
    rw [hxy,hy,Pi.single_eq_of_ne (show j ≠ c from fun e ↦ hne (by rw [e]))]
  let j := Machine.pick active
  have nz : T (f c.val.val) j ≠ 0 := Machine.pick_spec active
  obtain ⟨hx,hz⟩ := (jointTUSystem_aux_space_iff S U Z V (T.col j)).mp
    ⟨Pi.single j 1,mulVec_single_one _ _⟩
  obtain ⟨x,hx,ex,zx⟩ := jointTUSystem_aux_lift V hx hz
  have idc : (fun i : J ↦ x i.val.val) = Pi.single c (x c.val.val) := by
    ext i
    by_cases e : i = c
    · simp [e]
    rw [Pi.single_eq_of_ne e]
    exact zx _ ⟨(jointTUSystem_aux_mem _).mpr ⟨i,rfl⟩,fun eq ↦ e (Subtype.ext (Subtype.ext eq))⟩
  have he : (fun i : ↥(Jᶜ) ↦ x i.val.val) = P *ᵥ (fun i : J ↦ x i.val.val) :=
    (hp.2.1 (fun i ↦ x i.val)).mp ⟨x,hx,fun _ ↦ rfl⟩
  rw [idc,mulVec_single] at he
  have hr : (T (f r.val.val) j) = (P r c : 𝔽) * T (f c.val.val) j := by
    change (T.col j ∘ f) r.val.val = _ * (T.col j ∘ f) c.val.val
    rw [← ex,← ex,← Int.cast_mul]
    exact congrArg Int.cast (congrFun he r)
  rw [jointTUSystem_aux_coeff,dite_eq_left active]
  change (T (f r.val.val) j * T (f c.val.val) j).valMinAbs = _
  rw [hr,mul_assoc,(show ∀ a : 𝔽, a ≠ 0 → a*a = 1 by decide) _ nz,mul_one]
  have hb : |-P r c| ≤ 1 := (sign_iff_abs_le _).mp (hp.1.apply r (.inl c))
  rw [abs_neg] at hb
  have := abs_le.mp hb
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by norm_num; omega,by norm_num; omega⟩

private def jointTUSystem_aux_cell (S : SignedTree n b k) (U : Finset (Fin b))
    (I : Set (Coordinates n k)) (J : Finset I) (r c : Coordinates n k) :=
  let f := replacingMarkerSets_aux_flat n k
  if (r ∈ I ∧ r ∉ jointTUSystem_aux_set J) ∧ c ∈ jointTUSystem_aux_set J then
    tuEntry (jointTUSystem_aux_coeff (jointTUSystem_aux_space S U (jointTUSystem_aux_other J c))
      (f r) (f c)).valMinAbs
  else tuEntry 0

private theorem jointTUSystem_aux_output (V : S.Valid) (hi : I ⊆ scope S U)
    (h : ImageBasis S U I J) {P : Matrix ↥(Jᶜ) J ℤ} (hp : JointProjection S U I J P) :
    (coordinateArray fun r ↦ coordinateArray fun c ↦ jointTUSystem_aux_cell S U I J r c) =
      projectionOutput I J P := by
  unfold projectionOutput
  congr 1
  funext r
  congr 1
  funext c
  have neg : (blockIndex Jᶜ r).isSome ↔ r ∈ I ∧ r ∉ jointTUSystem_aux_set J := by
    by_cases hr : r ∈ I
    · by_cases hj : (⟨r,hr⟩ : I) ∈ J <;> simp [jointTUSystem_aux_set,blockIndex,hr,hj]
    simp [jointTUSystem_aux_set,blockIndex,hr]
  simp only [jointTUSystem_aux_cell,← neg,show c ∈ jointTUSystem_aux_set J ↔
    (blockIndex J c).isSome from Iff.rfl]
  have get {K : Finset I} {a : Coordinates n k} {i : K} (he : blockIndex K a = some i) :
      i.val.val = a := by
    unfold blockIndex at he
    split_ifs at he
    simp only [Option.some.injEq] at he
    subst i
    rfl
  cases er : blockIndex Jᶜ r <;> cases ec : blockIndex J c <;> simp
  next i j =>
    rw [← get er,← get ec,jointTUSystem_aux_readCoeff V hi h hp i j]
end

section
local notation "𝔽" => jointTUSystem_aux_F

private def jointTUSystem_aux_enc (a : 𝔽) := tuEntry a.valMinAbs
private def jointTUSystem_aux_vec {d : ℕ} (a : jointTUSystem_aux_row d) :=
  Value.vec d fun j ↦ jointTUSystem_aux_enc (a j)
private def jointTUSystem_aux_arr {d : ℕ} (T : jointTUSystem_aux_mat d) :=
  Value.vec d fun i ↦ jointTUSystem_aux_vec (T i)

variable {Ω : Type*} {E : Env Ω} {d : Ω → ℕ}
    {x y : Ω → 𝔽} {a : ∀ u, jointTUSystem_aux_row (d u)}
    {T : ∀ u, jointTUSystem_aux_mat (d u)}

private theorem jointTUSystem_aux_const (E : Env Ω) (a : 𝔽) :
    Seed.SP E (fun _ ↦ jointTUSystem_aux_enc a) :=
  (Seed.Run.bit _).both (Seed.Run.bit _)

private theorem jointTUSystem_aux_choose {z : Ω → 𝔽 → Value}
    (h : Seed.SP E (fun u ↦ jointTUSystem_aux_enc (x u)))
    (hz : ∀ a, Seed.SP E (fun u ↦ z u a)) :
    Seed.SP E (fun u ↦ z u (x u)) := by
  have casesF : ∀ a : 𝔽, (a.valMinAbs < 0 → a = -1) ∧ (0 < a.valMinAbs → a = 1) ∧
      (¬a.valMinAbs < 0 → ¬0 < a.valMinAbs → a = 0) := by decide
  refine (h.fst.ite (hz (-1)) (h.snd.ite (hz 1) (hz 0))).congr fun u ↦ ?_
  have ⟨l,r,t⟩ := casesF (x u)
  split_ifs with ha hb
  · rw [l ha]
  · rw [r hb]
  · rw [t ha hb]

private theorem jointTUSystem_aux_op (op : 𝔽 → 𝔽 → 𝔽)
    (h : Seed.SP E (fun u ↦ jointTUSystem_aux_enc (x u)))
    (k : Seed.SP E (fun u ↦ jointTUSystem_aux_enc (y u))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_enc (op (x u) (y u))) :=
  jointTUSystem_aux_choose (z := fun u a ↦ jointTUSystem_aux_enc (op a (y u))) h fun a ↦
    jointTUSystem_aux_choose (z := fun _ b ↦ jointTUSystem_aux_enc (op a b)) k
      fun _ ↦ jointTUSystem_aux_const E _

private theorem jointTUSystem_aux_nz (h : Seed.SP E (fun u ↦ jointTUSystem_aux_enc (x u))) :
    Seed.SP E (fun u ↦ .bit (decide (x u ≠ 0))) :=
  (replacingMarkerSets_aux_nz h).iff fun _ ↦ not_congr (ZMod.valMinAbs_eq_zero _)

private theorem jointTUSystem_aux_startCell {C : Ω → Prop} [DecidablePred C]
    (h : Seed.SP E (fun u ↦ .bit (decide (C u)))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_enc (if C u then 1 else 0)) :=
  (h.ite (jointTUSystem_aux_const E 1) (jointTUSystem_aux_const E 0)).congr fun _ ↦ by split <;> rfl

private theorem jointTUSystem_aux_apply (h : Seed.SP E (fun u ↦ jointTUSystem_aux_vec (a u)))
    (k : Seed.SP E (fun u ↦ jointTUSystem_aux_arr (T u))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_vec fun j ↦ a u ⬝ᵥ (T u).col j) := by
  refine h.len.vec fun D l hj ↦ ?_
  let v := fun (i : Steps d) (r : Fin (d i.1)) ↦ a i.1 r * T i.1 r i.2
  have w : Seed.SP D (fun i ↦ jointTUSystem_aux_vec (v i)) :=
    (h.len.pull l).vec fun _ f hr ↦
      jointTUSystem_aux_op (· * ·) ((h.pull (f.trans l)).get hr)
        (((k.pull (f.trans l)).get hr).get (hj.pull f))
  exact w.sumArray (G := fun _ ↦ 𝔽) (x := v) (enc := fun _ ↦ jointTUSystem_aux_enc)
    (jointTUSystem_aux_const D 0) ⟨.const 3,.const 0⟩ fun _ _ x y ↦ jointTUSystem_aux_op (· + ·) x y

private theorem jointTUSystem_aux_pivot (h : Seed.SP E (fun u ↦ jointTUSystem_aux_vec (a u)))
    (k : Seed.SP E (fun u ↦ jointTUSystem_aux_arr (T u))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_arr (jointTUSystem_aux_step (a u) (T u))) := by
  let R := fun u i ↦ a u ⬝ᵥ (T u).col i ≠ 0
  let C := fun u ↦ ∃ i, R u i
  have v := jointTUSystem_aux_apply h k
  have q : Seed.SP E (fun u ↦ .bit (decide (C u))) :=
    h.len.any (R := R) fun _ l hi ↦ jointTUSystem_aux_nz ((v.pull l).get hi)
  apply q.branch
  · have l := Seed.liftOn E C
    have j := (v.len.pull l).selectIndex (R := fun u ↦ R u.1) (fun u ↦ u.2)
      fun _ f hi ↦ jointTUSystem_aux_nz ((v.pull (f.trans l)).get hi)
    have z := (v.pull l).get j
    refine (v.len.pull l).vec fun _ f hi ↦ ?_
    have row := (k.pull (f.trans l)).get hi
    have m := jointTUSystem_aux_op (· * ·) (row.get (j.pull f)) (z.pull f)
    refine row.len.vec fun _ w hr ↦ ?_
    exact (jointTUSystem_aux_op (· - ·) ((row.pull w).get hr)
      (jointTUSystem_aux_op (· * ·) (m.pull w) ((v.pull (w.trans (f.trans l))).get hr))).congr
      fun i ↦ by
        simp only [jointTUSystem_aux_step]
        rw [dite_eq_left i.1.1.2,Matrix.of_apply]
  exact (k.pull (Seed.liftOn E fun u ↦ ¬ C u)).congr fun i ↦ by
    simp only [jointTUSystem_aux_step]
    rw [dite_eq_right i.2]

private theorem jointTUSystem_aux_fold {A : Ω → Type} {xs : ∀ u, List (A u)}
    {enc : ∀ u, A u → Value}
    (op : ∀ u, A u → jointTUSystem_aux_mat (d u) → jointTUSystem_aux_mat (d u))
    (h : Seed.SP E (fun u ↦ .list (enc u) (xs u)))
    (k : Seed.SP E (fun u ↦ jointTUSystem_aux_arr (T u)))
    (step : ∀ D : Env (Seed.Scan xs), Seed.Lift D E Sigma.fst →
      ∀ (a : ∀ i : Seed.Scan xs, A i.1) (B : ∀ i : Seed.Scan xs, jointTUSystem_aux_mat (d i.1)),
      Seed.SP D (fun i ↦ enc i.1 (a i)) → Seed.SP D (fun i ↦ jointTUSystem_aux_arr (B i)) →
      Seed.SP D (fun i ↦ jointTUSystem_aux_arr (op i.1 (a i) (B i)))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_arr ((xs u).foldr (op u) (T u))) := by
  refine h.scan (g := fun u ys ↦ jointTUSystem_aux_arr (ys.foldr (op u) (T u))) k ⟨?_,?_⟩ ?_
  · refine (k.words.pull Sigma.fst).mono fun i ↦ ?_
    simp [jointTUSystem_aux_arr,jointTUSystem_aux_vec,jointTUSystem_aux_enc,tuEntry,Value.words]
  · refine (Small.const 0).mono fun i ↦ ?_
    simp [jointTUSystem_aux_arr,jointTUSystem_aux_vec,jointTUSystem_aux_enc,tuEntry,Value.width]
  exact fun D l a ys ha ht ↦ step D l a _ ha ht

private theorem jointTUSystem_aux_elim {L : ∀ u, List (List (jointTUSystem_aux_row (d u)))}
    (h : Seed.SP E (fun u ↦ .list (Value.list jointTUSystem_aux_vec) (L u)))
    (k : Seed.SP E (fun u ↦ jointTUSystem_aux_arr (T u))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_arr (jointTUSystem_aux_all (L u) (T u))) := by
  refine jointTUSystem_aux_fold (fun _ ↦ jointTUSystem_aux_solve) h k ?_
  intro D _ a B ha hb
  exact jointTUSystem_aux_fold (fun _ ↦ jointTUSystem_aux_step) ha hb
    fun _ _ _ _ x y ↦ jointTUSystem_aux_pivot x y

private theorem jointTUSystem_aux_coefficient {r c : ∀ u, Fin (d u)}
    (t : Seed.SP E (fun u ↦ jointTUSystem_aux_arr (T u)))
    (hr : Seed.SP E (fun u ↦ .idx (r u).val)) (hc : Seed.SP E (fun u ↦ .idx (c u).val)) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_enc (jointTUSystem_aux_coeff (T u) (r u) (c u))) := by
  let R := fun u j ↦ T u (c u) j ≠ 0
  let C := fun u ↦ ∃ j, R u j
  have v := t.get hc
  have q : Seed.SP E (fun u ↦ .bit (decide (C u))) :=
    v.len.any (R := R) fun _ l hi ↦ jointTUSystem_aux_nz ((v.pull l).get hi)
  apply q.branch
  · have l := Seed.liftOn E C
    have j := (v.len.pull l).selectIndex (R := fun u ↦ R u.1) (fun u ↦ u.2)
      fun _ f hi ↦ jointTUSystem_aux_nz ((v.pull (f.trans l)).get hi)
    exact (jointTUSystem_aux_op (· * ·) (((t.get hr).pull l).get j)
      ((v.pull l).get j)).congr fun i ↦ by rw [jointTUSystem_aux_coeff,dite_eq_left i.2]
  exact (jointTUSystem_aux_const _ 0).congr fun i ↦ by rw [jointTUSystem_aux_coeff,dite_eq_right i.2]
end

section
local notation "𝔽" => jointTUSystem_aux_F
variable {Ω : Type*} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ u, SignedTree (n u) (b u) (k u)}
    {U : ∀ u, Finset (Fin (b u))} {I Z : ∀ u, Set (Coordinates (n u) (k u))}
    {J : ∀ u, Finset (I u)}

private theorem jointTUSystem_aux_blocks
    (hs : Seed.SP E (fun u ↦ (S u).encode)) (hu : Seed.SP E (fun u ↦ .mask (U u)))
    (V : ∀ u, (S u).Valid) :
    Seed.SP E (fun u ↦ .list (Value.list jointTUSystem_aux_vec)
      (List.ofFn (jointTUSystem_aux_block (S u) (U u)))) := by
  simp only [Value.list_fn]
  refine hu.len.vec fun D l hi ↦ ?_
  let C := fun i : Steps b ↦ i.2 ∈ U i.1
  have out := replacingMarkerSets_aux_output (hs.pull l) hi (fun i ↦ V i.1)
  apply ((hu.pull l).mem hi).branch
  · have f := Seed.liftOn D C
    have w := out.pull f
    let blocks := fun i : {i // C i} ↦ jointTUSystem_aux_block (S i.1.1) (U i.1.1) i.1.2
    have e (i : {i // C i}) : Value.list jointTUSystem_aux_vec (blocks i) =
        Value.vec (replacingMarkerSets_aux_p (S i.1.1) i.1.2 + (n i.1.1 + k i.1.1*3)) fun r ↦
          .vec (n i.1.1 + k i.1.1*3) fun j ↦
            let a := (replacingMarkerSets_aux_flat _ _).symm j
            tuEntry (if h : a ∈ scope (S i.1.1) {i.1.2} then
              replacingMarkerSets_aux_result (S i.1.1) i.1.2 r ⟨a,h⟩ else 0) := by
      unfold blocks jointTUSystem_aux_block
      rw [ite_eq_left i.2,Value.list_fn]
      refine Value.vec_eq rfl fun r t eq ↦ ?_
      obtain rfl := Fin.ext eq
      refine Value.vec_eq rfl fun j l eq ↦ ?_
      obtain rfl := Fin.ext eq
      dsimp only [jointTUSystem_aux_enc]
      split
      · next h =>
        have hb := (sign_iff_abs_le _).mp
          ((replacingMarkerSets_aux_spec _ _ (V i.1.1)).1.apply r ⟨_,h⟩)
        have := abs_le.mp hb
        exact congrArg tuEntry ((ZMod.valMinAbs_spec _ _).mpr
          ⟨rfl,by norm_num; omega,by norm_num; omega⟩)
      rfl
    change Seed.SP (D.on C) (fun i ↦ .list jointTUSystem_aux_vec (blocks i))
    simp_rw [e]
    exact w.len.vec fun _ t hr ↦ replacingMarkerSets_aux_flatten ((w.pull t).get hr)
  exact (Seed.Run.nil _ (fun _ ↦ jointTUSystem_aux_vec)).congr fun i ↦ by
    rw [jointTUSystem_aux_block,ite_eq_right i.2]

private def jointTUSystem_aux_flatMask {n k : ℕ} (Z : Set (Coordinates n k)) :=
  Value.vec (n+k*3) fun i ↦ .bit (decide ((replacingMarkerSets_aux_flat n k).symm i ∈ Z))

private theorem jointTUSystem_aux_solveProgram
    (hs : Seed.SP E (fun u ↦ (S u).encode)) (hu : Seed.SP E (fun u ↦ .mask (U u)))
    (V : ∀ u, (S u).Valid)
    (hz : Seed.SP E (fun u ↦ jointTUSystem_aux_flatMask (Z u))) :
    Seed.SP E (fun u ↦ jointTUSystem_aux_arr (jointTUSystem_aux_space (S u) (U u) (Z u))) := by
  refine jointTUSystem_aux_elim (jointTUSystem_aux_blocks hs hu V) ?_
  refine hz.len.vec fun _ l hi ↦ (hz.len.pull l).vec fun _ f hj ↦ ?_
  have test := (((hz.pull l).get hi).pull f).neg.conj ((hi.pull f).eqFin hj)
  exact (jointTUSystem_aux_startCell test).congr fun _ ↦ by
    unfold jointTUSystem_aux_start; split_ifs <;> first | rfl | tauto

private theorem jointTUSystem_aux_basisProgram
    (h : Seed.SP E (fun u ↦ projectionInput (S u) (U u) (I u))) (V : ∀ u, (S u).Valid) :
    Seed.SP E (fun u ↦ basisMask (jointTUSystem_aux_basis (S u) (U u) (I u))) := by
  have mask := replacingMarkerSets_aux_flatten h.snd.snd
  let f := fun u ↦ replacingMarkerSets_aux_flat (n u) (k u)
  refine replacingMarkerSets_aux_unflatten h.snd.snd.fst.len h.snd.snd.snd.len ?_
  refine mask.len.vec fun D l hi ↦ ?_
  have hz : Seed.SP D (fun i ↦ jointTUSystem_aux_flatMask (jointTUSystem_aux_prior
      (I i.1) ((f i.1).symm i.2))) := by
    refine (mask.len.pull l).vec fun _ r hj ↦ ?_
    exact (((mask.pull (r.trans l)).get hj).conj (hj.lt (hi.pull r))).iff fun i ↦ by
      simp [jointTUSystem_aux_prior,f]
  have t := jointTUSystem_aux_solveProgram (h.fst.pull l) (h.snd.fst.pull l) (fun i ↦ V i.1) hz
  have row := t.get hi
  have check := row.len.any (R := fun i j ↦ jointTUSystem_aux_space (S i.1) (U i.1)
      (jointTUSystem_aux_prior (I i.1) ((f i.1).symm i.2)) i.2 j ≠ 0)
    fun _ w hj ↦ jointTUSystem_aux_nz ((row.pull w).get hj)
  exact (((mask.pull l).get hi).conj check).congr fun i ↦ by
    by_cases he : (f i.1).symm i.2 ∈ I i.1
    · simp [f] at he
      have bit {n k} {I : Set (Coordinates n k)} (J : Finset I) (a : Coordinates n k) (ha : a ∈ I) :
          (blockIndex J a).isSome = decide ((⟨a,ha⟩ : I) ∈ J) := by
        by_cases h : (⟨a,ha⟩ : I) ∈ J <;> simp [blockIndex,ha,h]
      rw [bit _ _ he]
      apply congrArg Value.bit
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff,decide_eq_true_iff]
      rw [jointTUSystem_aux_basis,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      simp only [true_and,he,jointTUSystem_aux_active,f,Equiv.apply_symm_apply]
    simp [f] at he
    simp [blockIndex,he]

private theorem jointTUSystem_aux_projectionProgram
    (h : Seed.SP E (fun u ↦ projectionInput (S u) (U u) (I u))) (V : ∀ u, (S u).Valid)
    (hj : Seed.SP E (fun u ↦ basisMask (J u))) :
    Seed.SP E (fun u ↦ coordinateArray fun r ↦ coordinateArray fun c ↦
      jointTUSystem_aux_cell (S u) (U u) (I u) (J u) r c) := by
  have mi := replacingMarkerSets_aux_flatten h.snd.snd
  have mj : Seed.SP E (fun u ↦ jointTUSystem_aux_flatMask (jointTUSystem_aux_set (J u))) :=
    (replacingMarkerSets_aux_flatten hj).congr fun _ ↦ by
      refine Value.vec_eq rfl fun i j e ↦ ?_
      obtain rfl := Fin.ext e
      apply congrArg Value.bit
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      rfl
  let f := fun u ↦ replacingMarkerSets_aux_flat (n u) (k u)
  have hn := hj.fst.len
  have hk := hj.snd.len
  refine replacingMarkerSets_aux_unflatten hn hk ?_
  refine mi.len.vec fun _ l hr ↦ replacingMarkerSets_aux_unflatten (hn.pull l) (hk.pull l) ?_
  refine (mi.len.pull l).vec fun D t hc ↦ ?_
  have a := t.trans l
  have hz : Seed.SP D (fun i ↦ jointTUSystem_aux_flatMask (jointTUSystem_aux_other
      (J i.1.1) ((f i.1.1).symm i.2))) := by
    refine (mj.len.pull a).vec fun _ w hi ↦ ?_
    exact (((mj.pull (w.trans a)).get hi).conj (hi.eqFin (hc.pull w)).neg).iff fun _ ↦ by
      simp [jointTUSystem_aux_other,f]
  have B := jointTUSystem_aux_solveProgram (h.fst.pull a) (h.snd.fst.pull a) (fun i ↦ V i.1.1) hz
  have entry := jointTUSystem_aux_coefficient B (hr.pull t) hc
  have test := ((((mi.pull l).get hr).conj ((mj.pull l).get hr).neg).pull t).conj ((mj.pull a).get hc)
  exact (test.ite entry (replacingMarkerSets_aux_zero D)).congr fun i ↦ by
    simp only [jointTUSystem_aux_cell,Equiv.apply_symm_apply,jointTUSystem_aux_enc,f]
end

private structure jointTUSystem_aux_data where
  n : ℕ
  b : ℕ
  k : ℕ
  S : SignedTree n b k
  U : Finset (Fin b)
  I : Set (Coordinates n k)
  valid : S.Valid
  sub : Subtree S U
  inside : I ⊆ scope S U

private theorem jointTUSystem_aux_search :
    ∃ (q : ICode) (d e : ℕ), ∀ i : jointTUSystem_aux_data,
      ChoosesBasis q d e i.S i.U i.I := by
  let src := fun i : jointTUSystem_aux_data ↦ projectionInput i.S i.U i.I
  let E := replacingMarkerSets_aux_env src
  have arg : Seed.SP E src := Seed.Run.arg E
  have m := jointTUSystem_aux_basisProgram arg (fun i ↦ i.valid)
  have out := m.both (jointTUSystem_aux_projectionProgram arg (fun i ↦ i.valid) m)
  obtain ⟨q,d,e,run⟩ := replacingMarkerSets_aux_run (src := src)
    (b := fun i ↦ i.b) (f := fun (i : jointTUSystem_aux_data) (j : Fin i.b) ↦ .bit (decide (j ∈ i.U))) out
    (fun x ↦ by
      have t := x.second.comp x.second.out.first
      exact ⟨_,t⟩)
    (fun i ↦ i.S.tree.root.pos) (fun x ↦ ⟨_,x.first.pair x.second⟩)
  refine ⟨q,d,e,fun i ↦ ?_⟩
  obtain ⟨t,y,ht,hc,hw,hb,rfl,_⟩ := run i
  have h := jointTUSystem_aux_basis_ok i.valid i.inside
  obtain ⟨P,hp⟩ := projectionKernel i.S i.valid i.U i.sub i.I i.inside _ h
  exact ⟨t,_,ht,hc,hw,hb,_,P,h,hp,congrArg (Value.pair _) (jointTUSystem_aux_output i.valid i.inside h hp)⟩

private theorem jointTUSystem_aux_project :
    ∃ (q : ICode) (d e : ℕ), ∀ i : jointTUSystem_aux_data,
      ∀ J, ImageBasis i.S i.U i.I J → ProjectsOnBasis q d e i.S i.U i.I J := by
  let Ω := Σ i : jointTUSystem_aux_data, Finset i.I
  let src := fun i : Ω ↦ Value.pair (projectionInput i.1.S i.1.U i.1.I) (basisMask i.2)
  let E := replacingMarkerSets_aux_env src
  have arg : Seed.SP E src := Seed.Run.arg E
  have out := jointTUSystem_aux_projectionProgram arg.fst (fun i ↦ i.1.valid) arg.snd
  obtain ⟨q,d,e,run⟩ := replacingMarkerSets_aux_run (src := src)
    (b := fun i ↦ i.1.b) (f := fun (i : Ω) (j : Fin i.1.b) ↦ .bit (decide (j ∈ i.1.U))) out
    (fun x ↦ by
      have y := x.first.comp x.first.out.second
      have t := y.comp y.out.first
      exact ⟨_,t⟩)
    (fun i ↦ i.1.S.tree.root.pos) (fun x ↦ ⟨_,x.first.pair x.second⟩)
  refine ⟨q,d,e,fun i J h ↦ ?_⟩
  obtain ⟨t,y,ht,hc,hw,hb,rfl,_⟩ := run ⟨i,J⟩
  obtain ⟨P,hp⟩ := projectionKernel i.S i.valid i.U i.sub i.I i.inside _ h
  exact ⟨t,_,ht,hc,hw,hb,P,hp,jointTUSystem_aux_output i.valid i.inside h hp⟩

private theorem jointTUSystem_aux_mono {p : ICode} {d e d' e' : ℕ} {x : Value} {ok : Value → Prop}
    (h : Runs p d e (x.words+x.width) x ok) (hd : d ≤ d') (he : e ≤ e') :
    Runs p d' e' (x.words+x.width) x ok := by
  obtain ⟨t,o,r,c,a,b,z⟩ := h
  exact ⟨t,o,r,c,a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)),
    b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)),z⟩

/-- Lemma 5.3 (Joint TU system). From the tree, connected subtree U and retained
coordinates I, construct a coordinate basis J and its matrix P in polynomial bit time.
For every supplied basis J one can also construct P within the same polynomial bounds. -/
theorem jointTUSystem :
    ∃ (choose project : ICode) (d e : ℕ), ∀ {n b k : ℕ} (S : SignedTree n b k), S.Valid →
      ∀ U, Subtree S U → ∀ (I : Set (Coordinates n k)), I ⊆ scope S U →
        ChoosesBasis choose d e S U I ∧
        ∀ J, ImageBasis S U I J → ProjectsOnBasis project d e S U I J := by
  obtain ⟨q,d,e,h⟩ := jointTUSystem_aux_search
  obtain ⟨p,d',e',g⟩ := jointTUSystem_aux_project
  refine ⟨q,p,max d d',max e e',?_⟩
  intro n b k S V U hU I hi
  let i : jointTUSystem_aux_data := ⟨n,b,k,S,U,I,V,hU,hi⟩
  exact ⟨jointTUSystem_aux_mono (h i) (le_max_left ..) (le_max_left ..),
    fun J hj ↦ jointTUSystem_aux_mono (g i J hj) (le_max_right ..) (le_max_right ..)⟩

/-- Apply Lemma 5.3 on the entire scope of a subtree, padding by zero
columns for unused coordinates. The full tree and every branch use this matrix. -/
private theorem jointMatrix (S : SignedTree n b k) (V : S.Valid)
    (U : Finset (Fin b)) (hU : Subtree S U) :
    ∃ (p : ℕ) (A : Matrix (Fin p) (Coordinates n k) ℤ), TotallyUnimodular A ∧
      ∀ x, A *ᵥ x = 0 ↔ Joint S U x := by
  let I := scope S U
  obtain ⟨_,_,_,_,alg⟩ := jointTUSystem
  obtain ⟨_,_,_,_,_,_,J,P,_,hp,_⟩ := (alg S V U hU I
    (Set.Subset.refl _)).1
  let e : J ⊕ ↥(Jᶜ) ≃ I :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl))).trans
      (Equiv.sumCompl (fun i : I ↦ i ∈ J))
  let B := ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)).submatrix id e.symm
  have hb : TotallyUnimodular B := hp.1.submatrix _ _
  have he (x : I → ℤ) : B *ᵥ x = 0 ↔ jointImage S U I x := by
    unfold B
    rw [hp.2.1,submatrix_mulVec_equiv,fromCols_mulVec,one_mulVec,neg_mulVec]
    change -(P *ᵥ (fun i : J ↦ x i.val)) + (fun i : ↥(Jᶜ) ↦ x i.val) = 0 ↔ _
    rw [neg_add_eq_zero,eq_comm]
  let C := B.fromCols (0 : Matrix ↥(Jᶜ) ↥(Iᶜ) ℤ)
  have hc : TotallyUnimodular C := by
    apply (transpose_isTotallyUnimodular_iff _).mp
    unfold C
    rw [transpose_fromCols]
    exact hb.transpose.fromRows_unitlike fun hn _ ↦ ⟨hn.some,0,by simp; rfl⟩
  let f := Equiv.Set.sumCompl I
  let g := Fintype.equivFin ↥(Jᶜ)
  refine ⟨_,C.submatrix g.symm f.symm,hc.submatrix _ _,fun x ↦ ?_⟩
  unfold C
  rw [submatrix_mulVec_equiv,fromCols_mulVec,zero_mulVec,add_zero]
  change (B *ᵥ (fun i : I ↦ x i.val)) ∘ g.symm = 0 ↔ _
  have eq (z : ↥(Jᶜ) → ℤ) : z ∘ g.symm = 0 ↔ z = 0 :=
    ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (g i),fun h ↦ by rw [h]; rfl⟩
  rw [eq,he]
  refine ⟨?_,fun h ↦ ⟨x,h,fun _ ↦ rfl⟩⟩
  rintro ⟨y,hy,hxy⟩
  apply atNode.mpr
  exact fun v hv ↦ congrLocal V (single hy hv) fun i hi ↦ (hxy ⟨i,belongs hi hv⟩).symm

private theorem jointEvaluation {I : Center.Data} {G : Type} [AddCommGroup G] (w : Fin I.n → G)
    (x : Coordinates I.n k → ℤ) :
    let f := replacingMarkerSets_aux_flat I.n k
    evaluate (Sum.elim w (fun _ ↦ 0) ∘ f.symm) (x ∘ f.symm) = evaluate w (x ∘ Sum.inl) := by
  intro f
  unfold evaluate
  rw [← Equiv.sum_comp f,Fintype.sum_sum_type]
  simp

/-- Claim 5.A (Simultaneous proximity). In the proof of Theorem 1.1 take the centered
instance of Corollary 2.4 with N ≥ 1 and the signed decomposition of Theorem 5.1.
If the label is attainable, one optimum satisfies (5.2) on every edge at once. -/
theorem simultaneousProximity :
    ∀ (I : Center.Data) (S : SignedTree I.n b k), CenteredTree I S → (∃ x, I.problem.Feasible x) →
      ∃ x, Joint S Finset.univ x ∧ I.problem.Correct (.optimal (x ∘ Sum.inl)) ∧
        ∀ j i, (x (.inr (j,i))).natAbs ≤ I.L.m-1 := by
  intro I S H ha
  obtain ⟨_,⟨hb,⟨zero,best⟩,_⟩,_,V,ker,_⟩ := H
  obtain ⟨p,A,tu,eq⟩ := jointMatrix S V _ (Traces.fullSubtree S)
  let f := replacingMarkerSets_aux_flat I.n k
  let ext := fun (v : Vec (Option ℤ) I.n) ↦ Sum.elim v (fun _ ↦ none) ∘ f.symm
  let P : Instance p (I.n + k*3) I.L.G :=
    ⟨⟨A.submatrix id f.symm,0,ext I.sys.lower,ext I.sys.upper⟩,
      Sum.elim I.c.val (fun _ ↦ 0) ∘ f.symm,Sum.elim I.L.γ (fun _ ↦ 0) ∘ f.symm,I.L.r⟩
  let orig (z : Vec ℤ (I.n + k*3)) := (z ∘ f) ∘ Sum.inl
  have cost (z) : evaluate P.c z = evaluate I.c.val (orig z) := by
    simpa [P,orig,f,Function.comp_assoc] using jointEvaluation (I := I) I.c.val (z ∘ f)
  have lab (z) : evaluate P.γ z = evaluate I.L.γ (orig z) := by
    simpa [P,orig,f,Function.comp_assoc] using jointEvaluation (I := I) I.L.γ (z ∘ f)
  have contains (z) : P.Contains z ↔ Joint S Finset.univ (z ∘ f) ∧
      Within I.sys.lower I.sys.upper (orig z) := by
    change (A.submatrix id f.symm *ᵥ z = 0 ∧ Within (ext _) (ext _) z) ↔ _
    rw [submatrix_mulVec_equiv,Equiv.symm_symm,Function.comp_id,eq]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_,?_⟩,fun h ↦ ⟨?_,?_⟩⟩
    · exact fun i v hv ↦ h.1 (f (.inl i)) v (by simpa [ext] using hv)
    · exact fun i v hv ↦ h.2 (f (.inl i)) v (by simpa [ext] using hv)
    · intro a v
      obtain ⟨i|i,rfl⟩ := f.surjective a
      · exact fun hv ↦ h.1 i v (by simpa [ext] using hv)
      simp [ext]
    · intro a v
      obtain ⟨i|i,rfl⟩ := f.surjective a
      · exact fun hv ↦ h.2 i v (by simpa [ext] using hv)
      simp [ext]
  have project (z) (hz : P.Contains z) : I.problem.Contains (orig z) :=
    ⟨((ker _).mpr (Traces.original ((contains z).mp hz).1)).trans hb.symm,((contains z).mp hz).2⟩
  have lift (y) (hy : I.problem.Feasible y) : ∃ z, P.Feasible z ∧ orig z = y := by
    obtain ⟨q,hq⟩ := (ker y).mp (hy.1.1.trans hb)
    let w := Sum.elim y (Function.uncurry q)
    have hw : Joint S Finset.univ w := by
      intro u _
      obtain ⟨x,hx,hp,ht⟩ := hq u
      exact ⟨x,hx,hp,fun j hj ↦ congrFun (ht j hj)⟩
    let z := w ∘ f.symm
    have zw : z ∘ f = w := by ext; simp [z]
    have zy : orig z = y := by unfold orig; rw [zw]; rfl
    exact ⟨z,⟨(contains z).mpr (by rw [zw,zy]; exact ⟨hw,hy.1.2⟩),
      by rw [lab,zy]; exact hy.2⟩,zy⟩
  have hzero : P.Contains 0 := (contains 0).mpr
    ⟨by rw [← eq]; exact mulVec_zero _,zero.2⟩
  have hmin (z) (hz : P.Contains z) : evaluate P.c 0 ≤ evaluate P.c z := by
    rw [cost,cost]
    exact best _ (project z hz)
  obtain ⟨y,hy⟩ := ha
  obtain ⟨w,hw,_⟩ := lift y hy
  obtain ⟨z,⟨hz,hopt⟩,bound,_⟩ := proximityInTUSystem I.L.G _ _ P 0
    (tu.submatrix _ _) hzero hmin ⟨w,hw⟩
  refine ⟨z ∘ f,((contains _).mp hz.1).1,⟨⟨project z hz.1,(lab z).symm.trans hz.2⟩,?_⟩,?_⟩
  · intro y hy
    obtain ⟨w,hw,ew⟩ := lift y hy
    have le := hopt w hw
    rw [cost,cost,ew] at le
    exact le
  · intro j i
    have card : Fintype.card I.L.G = I.L.m := by simpa using (Fintype.card_congr I.L.e).symm
    simpa [card] using bound (f (.inr (j,i)))

/-- Section 5.4. Branch below u, including u. -/
def branchAt (S : SignedTree n b k) (u : Fin b) :=
  Finset.univ.filter fun v ↦ ∀ j, S.tree.child j = u → v ∈ S.tree.branch j

/-- Section 5.4. Match the node solutions below u, impose the original box and
(5.2), and pad coordinates outside the subtree by zero. -/
def SubtreeSolution (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (x : Coordinates I.n k → ℤ) :=
  let U := branchAt S u
  Joint S U x ∧ (∀ i, i ∉ scope S U → x i = 0) ∧
  Within I.sys.lower I.sys.upper (x ∘ Sum.inl) ∧
  ∀ j i, (x (.inr (j,i))).natAbs ≤ I.L.m-1

/-- Section 5.4. The parent trace is zero at the root. Elsewhere it is the
trace on the edge whose child is u. -/
def ParentTrace (S : SignedTree n b k) (u : Fin b) (q : Triple) (x : Coordinates n k → ℤ) :=
  (u = S.tree.root → q = 0) ∧ ∀ j, S.tree.child j = u → ∀ i, q i = x (.inr (j,i))

/-- Claim 5.B. An assignment with parent trace q, label h and cost a.
Only the original elements contribute to the label and cost. -/
def SubtreeEntry (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (q : Triple) (h : I.L.G) (a : ℚ) (x : Coordinates I.n k → ℤ) :=
  SubtreeSolution I S u x ∧ ParentTrace S u q x ∧
  evaluate I.L.γ (x ∘ Sum.inl) = h ∧ evaluate I.c.val (x ∘ Sum.inl) = a

/-- Claim 5.B. Exactly the attainable minima, with missing pairs implicit. -/
def SubtreeTable (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b) (C : Table I.L.G) :=
  ∀ q h a, C.offers q h a ↔
    (∃ x, SubtreeEntry I S u q h a x) ∧ ∀ b x, SubtreeEntry I S u q h b x → a ≤ b

/-- Claim 5.B. Supply the centered data, tree, node and its child tables in edge order.
False is a dummy entry at each edge that does not lead to a child of u. -/
def childTableInput (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (a : ∀ j, Fractions (C j).size) :=
  Value.pair I.input (.pair S.encode (.pair (.idx u.val)
    (.vec k fun j ↦ if S.tree.parent j = u then menu I.L.e (C j) (a j) else .bit false)))

/-- Claim 5.B. Restrict x to the subtree below edge j, keeping the trace on j
and padding all coordinates outside the subtree by zero. -/
def childRestriction (S : SignedTree n b k) (j : Fin k) (x : Coordinates n k → ℤ) :=
  let below := scope S (branchAt S (S.tree.child j))
  fun t ↦ if t ∈ below then x t else 0

/-- Claim 5.B. The restriction below j attains the selected child entry. -/
def AttainsChildEntry (I : Center.Data) (S : SignedTree I.n b k) (j : Fin k)
    (x : Coordinates I.n k → ℤ) (row : Entry I.L.G) :=
  SubtreeEntry I S (S.tree.child j) row.q row.h row.c (childRestriction S j x)

/-- Claim 5.B. One assignment x attains the parent row. Its restriction at u is
the displayed local vector y, and its restriction below each child attains the
selected row of that child's table. Coordinates outside that subtree are padded by zero. -/
def AttainsRow (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (row : Entry I.L.G) (y : Vec ℤ (S.cols u))
    (idx : ∀ j, Option (Fin (C j).size)) :=
  ∃ x, SubtreeEntry I S u row.q row.h row.c x ∧ Kernel (S.display u) y ∧
    (∀ a l, S.pos u a = some l → y l = x (.inl a)) ∧
    (∀ j, S.incident u j → ∀ a, (S.slot u j).trace y a = x (.inr (j,a))) ∧
    ∀ j, S.tree.parent j = u → ∃ r, idx j = some r ∧ AttainsChildEntry I S j x ((C j).row r)

/-- Claim 5.B. For each finite parent row i store one vector y i at u and, on
each child edge j, the index idx i j of a minimizing row in child table C j.
A missing index is allowed only off the child edges of u. -/
def tableWithChoices (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (T : Table I.L.G) (c : Fractions T.size)
    (y : Fin T.size → Vec ℤ (S.cols u)) (idx : Fin T.size → ∀ j, Option (Fin (C j).size)) :=
  Value.pair (menu I.L.e T c) (.vec T.size fun i ↦
    .pair (.integerVector (y i)) (.vec k fun j ↦ .occurrence (idx i j)))

/-- Claim 5.B. Every finite entry has its displayed cost and attaining choices. -/
def AttainingTable (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (out : Value) :=
  ∃ (T : Table I.L.G) (c : Fractions T.size) (y : Fin T.size → Vec ℤ (S.cols u))
    (idx : Fin T.size → ∀ j, Option (Fin (C j).size)),
    SubtreeTable I S u T ∧ TURealizable T ∧ out = tableWithChoices I S u C T c y idx ∧
    ∀ i, c.val i = (T.row i).c ∧ AttainsRow I S u C (T.row i) (y i) (idx i)

end GroupOptimization.GroupConstrainedIP

namespace GroupOptimization.GroupConstrainedIP

open private replacingMarkerSets_aux_flat replacingMarkerSets_aux_tag
  from GroupOptimization.GroupConstrainedIP.Lemmas.MarkerSets

open Polyhedra Matrix IP GroupSFM.Machine
open GroupSFM hiding Table
open scoped Classical
open Assembly Signed Circuits Ports ResiduePatterns Traces

variable {n b k : ℕ}

section
variable (S : SignedTree n b k) (u : Fin b)

private theorem tableComputation_aux_self : u ∈ branchAt S u := by
  simp only [branchAt,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro i rfl
  exact S.tree.inside i

private theorem tableComputation_aux_branch (j : Fin k) :
    branchAt S (S.tree.child j) = S.tree.branch j := by
  ext v
  simp only [branchAt,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h ↦ h _ rfl,fun h i e ↦ (S.tree.injective e).symm ▸ h⟩

private theorem tableComputation_aux_connected : Subtree S (branchAt S u) := by
  have self := tableComputation_aux_self S u
  refine ⟨⟨u,self⟩,?_⟩
  intro W hw hn
  by_contra! h
  let P := fun v ↦ v ∈ branchAt S u → (v ∈ W ↔ u ∈ W)
  have start : P S.tree.root := by
    intro hr
    by_cases hu : u = S.tree.root
    · rw [hu]
    obtain ⟨j,rfl⟩ := S.tree.incoming hu
    rw [tableComputation_aux_branch] at hr
    exact (S.tree.start _ hr).elim
  have he : ∀ v, P v := by
    apply S.tree.connected P start
    intro j
    by_cases e : S.tree.child j = u
    · subst u
      simp [P,tableComputation_aux_branch,S.tree.outside]
    have same : S.tree.parent j ∈ branchAt S u ↔ S.tree.child j ∈ branchAt S u := by
      simp only [branchAt,Finset.mem_filter,Finset.mem_univ,true_and]
      exact forall_congr' fun i ↦ forall_congr' fun hi ↦ S.tree.cut i j (by rintro rfl; contradiction)
    exact ⟨fun hp hc ↦ (h j (same.mpr hc) hc).symm.trans (hp (same.mpr hc)),
      fun hc hp ↦ (h j hp (same.mp hp)).trans (hc (same.mp hp))⟩
  obtain ⟨v,hv⟩ := hn
  exact hw.2 fun i hi ↦ (he i hi).mpr ((he v (hw.1 hv)).mp hv)

private theorem tableComputation_aux_parent :
    ∃ B : Matrix (Fin 3) (Coordinates n k) ℤ,
      (∀ (_ : Nonempty (Coordinates n k)) i, ∃ (j : Coordinates n k) (s : SignType), B i = Pi.single j (s : ℤ)) ∧
      ∀ x q, B *ᵥ x + q = 0 ↔ ParentTrace S u q x := by
  by_cases hu : u = S.tree.root
  · subst u
    refine ⟨0,fun hn _ ↦ ⟨hn.some,0,by simp; rfl⟩,fun x q ↦ ?_⟩
    simp [ParentTrace,S.tree.not_root]
  obtain ⟨j,rfl⟩ := S.tree.incoming hu
  let B : Matrix (Fin 3) (Coordinates n k) ℤ := fun i ↦ Pi.single (.inr (j,i)) (-1)
  refine ⟨B,fun _ i ↦ ⟨_, -1,rfl⟩,fun x q ↦ ?_⟩
  have he : B *ᵥ x = -port x j := by
    ext i; simp [B,port,mulVec,dotProduct,Pi.single_apply,ite_mul]
  rw [he,neg_add_eq_zero]
  refine ⟨fun h ↦ ⟨fun a ↦ (hu a).elim,fun k e i ↦ ?_⟩,fun h ↦ funext fun i ↦ (h.2 j rfl i).symm⟩
  rw [S.tree.injective e,← h]

private theorem tableComputation_aux_matrix (V : S.Valid) :
    ∃ (p : ℕ) (A : Matrix (Fin p) (Coordinates n k ⊕ Fin 3) ℤ), TotallyUnimodular A ∧
      ∀ x q, A *ᵥ Sum.elim x q = 0 ↔ Joint S (branchAt S u) x ∧ ParentTrace S u q x := by
  obtain ⟨p,A,ha,he⟩ := jointMatrix S V _ (tableComputation_aux_connected S u)
  obtain ⟨B,hb,eq⟩ := tableComputation_aux_parent S u
  let M := A.fromRows B
  let N := (0 : Mat ℤ p 3).fromRows (1 : Mat ℤ 3 3)
  have ht : TotallyUnimodular (M.fromCols N) := by
    apply Traces.append (ha.fromRows_unitlike hb)
    intro j
    refine ⟨.inr j,?_⟩
    ext (i|i)
    · change (0 : ℤ) = _
      simp
    · change (1 : Mat ℤ 3 3) i j = _
      simp [Pi.single_apply,Matrix.one_apply]
  let f := finSumFinEquiv (m := p) (n := 3)
  refine ⟨_,(M.fromCols N).submatrix f.symm id,ht.submatrix _ _,fun x q ↦ ?_⟩
  change ((M.fromCols N) *ᵥ Sum.elim x q) ∘ f.symm = 0 ↔ _
  unfold M N
  rw [fromCols_mulVec_sumElim,fromRows_mulVec,fromRows_mulVec,zero_mulVec,one_mulVec,
    ← he,← eq,funext_iff,← f.forall_congr_right]
  simp [Sum.forall,funext_iff]

end

section
variable {I : Center.Data} {S : SignedTree I.n b k} {u : Fin b}

private def tableComputation_aux_end (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (l : Fin I.n → Option ℤ) (r : ℤ) (a : Coordinates I.n k) :=
  if a ∈ scope S (branchAt S u) then Sum.elim (fun i ↦ (l i).getD 0) (fun _ ↦ r) a else 0

private theorem tableComputation_aux_box (H : CenteredTree I S) (u : Fin b)
    (x : Coordinates I.n k → ℤ) :
    let r : ℤ := ↑(I.L.m-1)
    let l := tableComputation_aux_end I S u I.sys.lower (-r)
    let t := tableComputation_aux_end I S u I.sys.upper r
    SubtreeSolution I S u x ↔ Joint S (branchAt S u) x ∧ ∀ a, l a ≤ x a ∧ x a ≤ t a := by
  intro r l t
  have ends (i) : ∃ a b, I.sys.lower i = some a ∧ I.sys.upper i = some b ∧ a ≤ 0 ∧ 0 ≤ b := by
    obtain ⟨a,b,ha,hb,_,ha',hb',_⟩ := H.2.1.2.2 i
    exact ⟨a,b,ha,hb,ha',hb'⟩
  constructor
  · rintro ⟨hx,hz,⟨hl,hu⟩,hb⟩
    refine ⟨hx,fun a ↦ ?_⟩
    unfold l t tableComputation_aux_end
    split
    · rcases a with i|⟨j,i⟩
      · obtain ⟨a,b,ha,hb',_⟩ := ends i
        simp only [Sum.elim_inl,ha,hb',Option.getD_some]
        exact ⟨hl _ _ ha,hu _ _ hb'⟩
      have := hb j i
      simp only [Sum.elim_inr,r]
      omega
    next e => simp [hz _ e]
  rintro ⟨hx,hb⟩
  have off (a) (ha : a ∉ scope S (branchAt S u)) : x a = 0 := by
    have h := hb a
    simp [l,t,tableComputation_aux_end,ha] at h
    exact le_antisymm h.2 h.1
  have orig (i) : (I.sys.lower i).getD 0 ≤ x (.inl i) ∧ x (.inl i) ≤ (I.sys.upper i).getD 0 := by
    by_cases he : Sum.inl i ∈ scope S (branchAt S u)
    · simpa [l,t,tableComputation_aux_end,he] using hb (.inl i)
    obtain ⟨a,b,ha,ha',lo,hi⟩ := ends i
    simpa [ha,ha',off _ he] using And.intro lo hi
  refine ⟨hx,off,⟨fun i a e ↦ ?_,fun i a e ↦ ?_⟩,fun j i ↦ ?_⟩
  · simpa [e] using (orig i).1
  · simpa [e] using (orig i).2
  by_cases he : Sum.inr (j,i) ∈ scope S (branchAt S u)
  · have h := hb (.inr (j,i))
    simp [l,t,r,tableComputation_aux_end,he] at h
    omega
  simp [off _ he]

private theorem tableComputation_aux_read (I : Center.Data) (S : SignedTree I.n b k)
    (u : Fin b) (x : Coordinates I.n k → ℤ) (q : Triple)
    (h : Joint S (branchAt S u) x) (hq : ParentTrace S u q x) :
    q ∈ W ∧ ((∀ j i, (x (.inr (j,i))).natAbs ≤ I.L.m-1) → ∀ i, (q i).natAbs ≤ I.L.m-1) := by
  by_cases hu : u = S.tree.root
  · simp [hq.1 hu,W]
  obtain ⟨j,hj⟩ := S.tree.incoming hu
  rw [show q = port x j from funext (hq.2 j hj)]
  exact ⟨traceSum h (tableComputation_aux_self S u) (.inr hj),fun hb ↦ hb j⟩

private theorem tableComputation_aux_realized (H : CenteredTree I S)
    {T : Table I.L.G} (ht : SubtreeTable I S u T) : TURealizable T := by
  obtain ⟨p,A,ha,he⟩ := tableComputation_aux_matrix S u H.2.2.2.1
  let f := replacingMarkerSets_aux_flat I.n k
  let g := (Equiv.sumCongr f (Equiv.refl (Fin 3)))
  let M := A.submatrix id g.symm
  let s := I.n + k*3
  let r : ℤ := ↑(I.L.m-1)
  let lo := tableComputation_aux_end I S u I.sys.lower (-r)
  let up := tableComputation_aux_end I S u I.sys.upper r
  let l := Sum.elim (lo ∘ f.symm) (fun _ : Fin 3 ↦ -r)
  let t := Sum.elim (up ∘ f.symm) (fun _ : Fin 3 ↦ r)
  let c := Sum.elim I.c.val (fun _ ↦ 0) ∘ f.symm
  let γ := Sum.elim I.L.γ (fun _ ↦ 0) ∘ f.symm
  have mat (z : Fin s → ℤ) (q : Triple) :
      M *ᵥ Sum.elim z q = 0 ↔ Joint S (branchAt S u) (z ∘ f) ∧ ParentTrace S u q (z ∘ f) := by
    unfold M
    rw [submatrix_mulVec_equiv]
    have h : Sum.elim z q ∘ g = Sum.elim (z ∘ f) q := by ext (i|i) <;> rfl
    rw [Equiv.symm_symm,h]
    exact he _ _
  refine ⟨s,p,M,l,t,c,γ,ha.submatrix _ _,?_,?_⟩
  · intro z q h
    exact (tableComputation_aux_read I S u _ q ((mat z q).mp h).1 ((mat z q).mp h).2).1
  intro q _ h F
  have cost (z : Fin s → ℤ) : evaluate c z = evaluate I.c.val ((z ∘ f) ∘ Sum.inl) := by
    simpa [c,f,Function.comp_assoc] using jointEvaluation (I := I) I.c.val (z ∘ f)
  have label (z : Fin s → ℤ) : evaluate γ z = evaluate I.L.γ ((z ∘ f) ∘ Sum.inl) := by
    simpa [γ,f,Function.comp_assoc] using jointEvaluation (I := I) I.L.γ (z ∘ f)
  have toEntry (z : Fin s → ℤ) (hz : F z) : SubtreeEntry I S u q h (evaluate c z) (z ∘ f) := by
    obtain ⟨hm,hl,hu,hg⟩ := hz
    obtain ⟨hx,hq⟩ := (mat z q).mp hm
    refine ⟨(tableComputation_aux_box H u _).mpr ⟨hx,fun a ↦ ?_⟩,hq,(label _).symm.trans hg,(cost _).symm⟩
    have low : lo (f.symm (f a)) ≤ z (f a) := hl (.inl (f a))
    have high : z (f a) ≤ up (f.symm (f a)) := hu (.inl (f a))
    simpa using And.intro low high
  have fromEntry {a x} (hx : SubtreeEntry I S u q h a x) :
      ∃ z, F z ∧ evaluate c z = a := by
    let z := x ∘ f.symm
    have zx : z ∘ f = x := by ext; simp [z]
    obtain ⟨hs,hq,hg,hc⟩ := hx
    obtain ⟨hm,hb⟩ := (tableComputation_aux_box H u x).mp hs
    have ht' := (tableComputation_aux_read I S u _ _ hm hq).2 hs.2.2.2
    refine ⟨z,⟨(mat z q).mpr (by rw [zx]; exact ⟨hm,hq⟩),?_,?_,by rw [label,zx,hg]⟩,
      by rw [cost,zx,hc]⟩
    · rintro (i|i)
      · exact (hb (f.symm i)).1
      change -r ≤ q i
      have := ht' i
      unfold r
      omega
    rintro (i|i)
    · exact (hb (f.symm i)).2
    change q i ≤ r
    have := ht' i
    unfold r
    omega
  intro a
  rw [ht]
  constructor
  · rintro ⟨⟨x,hx⟩,hmin⟩
    exact ⟨fromEntry hx,fun z hz ↦ hmin _ _ (toEntry z hz)⟩
  rintro ⟨⟨z,hz,rfl⟩,hmin⟩
  refine ⟨⟨_,toEntry z hz⟩,fun b x hx ↦ ?_⟩
  obtain ⟨y,hy,rfl⟩ := fromEntry hx
  exact hmin y hy

private theorem tableComputation_aux_splitting (H : CenteredTree I S)
    {T : Table I.L.G} (ht : SubtreeTable I S u T) : T.Splitting :=
  (splittingAndInterpolation T).1 (tableComputation_aux_realized H ht)

end

section
variable {I : Center.Data} {S : SignedTree I.n b k} {u : Fin b}

theorem branchCoordinate {j : Fin k} {v : Fin b} {a : Coordinates I.n k}
    (V : S.Valid) (hv : v ∉ S.tree.branch j) (ha : a ∈ scope S {v})
    (hb : a ∈ scope S (branchAt S (S.tree.child j))) :
    ∃ i, a = .inr (j,i) := by
  obtain ⟨w,hw,hw'⟩ := hb
  change w ∈ S.tree.down _ at hw
  rw [S.tree.child_down] at hw
  obtain ⟨g,i,rfl,he⟩ := Traces.overlap V (show v ≠ w by rintro rfl; contradiction)
    ha ((Traces.loc _ _).mpr hw')
  have e : j = g := by
    by_contra ne
    have h := S.tree.cut j g ne
    rcases he with ⟨p,c⟩ | ⟨p,c⟩ <;> rw [p,c] at h <;> tauto
  exact ⟨i,by rw [e]⟩

end

section

variable {I : Center.Data} {S : SignedTree I.n b k} {u : Fin b}
  {C : Fin k → Table I.L.G} {q : Triple} {h : I.L.G}

private abbrev tableComputation_aux_below (S : SignedTree n b k) (j : Fin k) :=
  scope S (branchAt S (S.tree.child j))

private theorem tableComputation_aux_disjoint (V : S.Valid) {j l}
    (hp : S.tree.parent j = S.tree.parent l) (hne : j ≠ l) {a}
    (hj : a ∈ tableComputation_aux_below S j) (hl : a ∈ tableComputation_aux_below S l) :
    False := by
  obtain ⟨v,hv,ha⟩ := hl
  rw [tableComputation_aux_branch] at hv
  have nv : v ∉ S.tree.branch j := fun e ↦
    Finset.disjoint_left.mp (S.tree.siblings hp hne) e hv
  obtain ⟨i,rfl⟩ := branchCoordinate (I := I) V nv ((loc v a).mpr ha) hj
  change S.incident v j at ha
  rcases ha with he|he
  · rw [← he,hp] at hv
    exact S.tree.outside l hv
  exact nv (he ▸ S.tree.inside j)

private theorem tableComputation_aux_orig_side {j : Fin k} (V : S.Valid)
    (hj : S.tree.parent j = u) {a} (ha : Sum.inl a ∈ scope S {u}) :
    Sum.inl a ∉ tableComputation_aux_below S j := by
  intro h
  obtain ⟨_,e⟩ := branchCoordinate (I := I) V
    (hj ▸ S.tree.outside j : u ∉ S.tree.branch j) ha h
  cases e

private theorem tableComputation_aux_include {j : Fin k} (hj : S.tree.parent j = u) :
    branchAt S (S.tree.child j) ⊆ branchAt S u := by
  rw [tableComputation_aux_branch,← hj]
  exact S.tree.subtree j

private theorem tableComputation_aux_restrict {j : Fin k} (H : CenteredTree I S)
    (hj : S.tree.parent j = u) {x} (hx : SubtreeSolution I S u x) :
    SubtreeSolution I S (S.tree.child j) (childRestriction S j x) := by
  apply (tableComputation_aux_box H _ _).mpr
  constructor
  · intro v hv
    have hv' := tableComputation_aux_include hj hv
    exact congrLocal H.2.2.2.1 (single hx.1 hv') (w := childRestriction S j x)
      (fun a ha ↦ ite_eq_left (belongs ha hv)) v (by simp)
  intro a
  by_cases ha : a ∈ tableComputation_aux_below S j
  · obtain ⟨v,hv,hav⟩ := ha
    have hu : a ∈ scope S (branchAt S u) := ⟨v,tableComputation_aux_include hj hv,hav⟩
    have hb := ((tableComputation_aux_box H u x).mp hx).2 a
    have he : a ∈ tableComputation_aux_below S j := ⟨v,hv,hav⟩
    unfold tableComputation_aux_below at he
    simpa [childRestriction,tableComputation_aux_end,he,hu] using hb
  unfold tableComputation_aux_below at ha
  simp [tableComputation_aux_end,childRestriction,ha]

private def tableComputation_aux_orig (S : SignedTree n b k) (u : Fin b)
    (y : Vec ℤ (S.cols u)) : Vec ℤ n :=
  fun a ↦ ((S.pos u a).map y).getD 0

private theorem tableComputation_aux_sum (V : S.Valid) {y : Vec ℤ (S.cols u)}
    {x} (hx : SubtreeSolution I S u x)
    (hy : ∀ a l, S.pos u a = some l → y l = x (.inl a)) {G : Type} [AddCommGroup G]
    (w : Fin I.n → G) :
    evaluate w (x ∘ Sum.inl) = evaluate w (tableComputation_aux_orig S u y) +
      ∑ j, if S.tree.parent j = u then evaluate w (childRestriction S j x ∘ Sum.inl) else 0 := by
  have split (a : Fin I.n) : x (.inl a) = tableComputation_aux_orig S u y a +
      ∑ j, if S.tree.parent j = u then childRestriction S j x (.inl a) else 0 := by
    by_cases ha : Sum.inl a ∈ scope S {u}
    · obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((position S u a).mp ha)
      have e (j : Fin k) : (if S.tree.parent j = u then childRestriction S j x (.inl a) else 0) = 0 := by
        split
        next hj => exact ite_eq_right (tableComputation_aux_orig_side (I := I) V hj ha)
        · rfl
      simp only [e,Finset.sum_const_zero,add_zero,tableComputation_aux_orig,hl,
        Option.map_some,Option.getD_some,hy _ _ hl]
    have hp : S.pos u a = none := by
      simpa [position] using ha
    simp only [tableComputation_aux_orig,hp,Option.map_none,Option.getD_none,zero_add]
    by_cases hu : Sum.inl a ∈ scope S (branchAt S u)
    · obtain ⟨v,hv,hva⟩ := hu
      have ne : v ≠ u := by rintro rfl; exact ha ((loc _ _).mpr hva)
      obtain ⟨j,hj,hv'⟩ := S.tree.split hv ne
      have hj' : Sum.inl a ∈ tableComputation_aux_below S j :=
        ⟨v,by rwa [tableComputation_aux_branch],hva⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left hj]
      · exact (ite_eq_left hj').symm
      intro l _ hl
      split
      next he => exact ite_eq_right (fun h ↦ tableComputation_aux_disjoint (I := I) V
        (he.trans hj.symm) hl h hj')
      · rfl
    simp [childRestriction,hx.2.1 _ hu]
  simp only [evaluate,Function.comp_apply,Finset.ite_sum_zero]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [split a,add_smul,Finset.sum_smul]
  simp [ite_smul]

end

section
variable {I : Center.Data} {S : SignedTree I.n b k} {u : Fin b}
  {C : Fin k → Table I.L.G} {q : Triple} {h : I.L.G}

private def tableComputation_aux_feasible (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (q : Triple) (h : I.L.G)
    (X : TableAssignment I.L.G (S.cols u) k) : Prop :=
  Kernel (S.display u) X.x ∧
  Within I.sys.lower I.sys.upper (tableComputation_aux_orig S u X.x) ∧
  (∀ j, (S.slot u j).trace X.x = X.q j) ∧
  (∀ j, if S.tree.parent j = u then (C j).offers (X.q j) (X.h j) (X.c j)
    else X.q j = (if S.tree.child j = u then q else 0) ∧ X.h j = 0 ∧ X.c j = 0) ∧
  evaluate I.L.γ (tableComputation_aux_orig S u X.x) + ∑ j, X.h j = h

private def tableComputation_aux_cost (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (X : TableAssignment I.L.G (S.cols u) k) :=
  evaluate I.c.val (tableComputation_aux_orig S u X.x) + ∑ j, X.c j

private def tableComputation_aux_key (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (q : Triple) :=
  (u = S.tree.root → q = 0) ∧ q ∈ W ∧ ∀ i, (q i).natAbs ≤ I.L.m-1

private theorem tableComputation_aux_glue (H : CenteredTree I S)
    (ht : ∀ j, S.tree.parent j = u → SubtreeTable I S (S.tree.child j) (C j))
    (hk : tableComputation_aux_key I S u q)
    {X : TableAssignment I.L.G (S.cols u) k}
    (f : tableComputation_aux_feasible I S u C q h X)
    {idx : ∀ j, Option (Fin (C j).size)}
    (hi : ∀ j, S.tree.parent j = u → ∃ r, idx j = some r ∧
      (C j).row r = ⟨X.q j,X.h j,X.c j⟩) :
    AttainsRow I S u C ⟨q,h,tableComputation_aux_cost I S u X⟩ X.x idx := by
  have V := H.2.2.2.1
  obtain ⟨hy,hb,hm,ho,hg⟩ := f
  have child (j) : ∃ z, S.tree.parent j = u →
      SubtreeEntry I S (S.tree.child j) (X.q j) (X.h j) (X.c j) z := by
    by_cases hj : S.tree.parent j = u
    · obtain ⟨z,hz⟩ := ((ht j hj _ _ _).mp (by simpa [hj] using ho j)).1
      exact ⟨z,fun _ ↦ hz⟩
    exact ⟨0,fun h ↦ (hj h).elim⟩
  choose z hz using child
  let A (a : Coordinates I.n k) := ∃ j, S.tree.parent j = u ∧ a ∈ tableComputation_aux_below S j
  let x (a : Coordinates I.n k) : ℤ := if ha : A a then z ha.choose a else
    Sum.elim (tableComputation_aux_orig S u X.x) (fun t ↦ X.q t.1 t.2) a
  have onchild {j} (hj : S.tree.parent j = u) {a} (ha : a ∈ tableComputation_aux_below S j) :
      x a = z j a := by
    have e : A a := ⟨j,hj,ha⟩
    have eq : e.choose = j := by
      by_contra ne
      exact tableComputation_aux_disjoint (I := I) V (e.choose_spec.1.trans hj.symm)
        ne e.choose_spec.2 ha
    unfold x
    rw [dite_eq_left e,eq]
  have child_eq (j) (hj : S.tree.parent j = u) : childRestriction S j x = z j := by
    ext a
    unfold childRestriction
    split
    next ha => exact onchild hj ha
    next ha => exact ((hz j hj).1.2.1 _ ha).symm
  have orig (a l) (he : S.pos u a = some l) : X.x l = x (.inl a) := by
    have ha := (position S u a).mpr (by simp [he])
    have hn : ¬ A (.inl a) := by
      rintro ⟨j,hj,hj'⟩
      exact tableComputation_aux_orig_side (I := I) V hj ha hj'
    simp [x,hn,tableComputation_aux_orig,he]
  have trace (j) (he : S.incident u j) (i) : X.q j i = x (.inr (j,i)) := by
    by_cases ha : A (.inr (j,i))
    · obtain ⟨l,hl,ha⟩ := ha
      obtain ⟨a,eq⟩ := branchCoordinate (I := I) V
          (hl ▸ S.tree.outside l : u ∉ S.tree.branch l) ((Traces.marker S u j i).mpr he) ha
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
      rw [onchild hl ha]
      exact (hz j hl).2.1.2 _ rfl i
    · simp [x,ha]
  have link (j) (hj : S.incident u j) (i) :
      (S.slot u j).trace X.x i = x (.inr (j,i)) := by rw [hm,trace j hj]
  have sol : SubtreeSolution I S u x := by
    refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
    · intro v hv
      by_cases he : v = u
      · subst v
        exact ⟨X.x,hy,orig,link⟩
      obtain ⟨j,hj,hv'⟩ := S.tree.split hv he
      rw [← tableComputation_aux_branch S j] at hv'
      exact congrLocal V (single (hz j hj).1.1 hv') (w := x)
        (fun _ ha ↦ onchild hj (belongs ha hv')) v (by simp)
    · intro a ha
      have hn : ¬ A a := by
        rintro ⟨j,hj,v,hv,hav⟩
        exact ha ⟨v,tableComputation_aux_include hj hv,hav⟩
      have no : a ∉ scope S {u} := fun e ↦ ha (belongs e (tableComputation_aux_self S u))
      rcases a with a|⟨j,i⟩
      · have he : S.pos u a = none := by simpa [position] using no
        simp [x,hn,tableComputation_aux_orig,he]
      have he := V.off u j (mt (Traces.marker S u j i).mpr no)
      simp [x,hn,← hm j,he,Slot.trace]
    · intro i a ha
      by_cases e : A (.inl i)
      · obtain ⟨j,hj,hj'⟩ := e
        change a ≤ x (.inl i)
        rw [onchild hj hj']
        exact (hz j hj).1.2.2.1.1 i a ha
      simpa [x,e] using hb.1 i a ha
    · intro i a ha
      by_cases e : A (.inl i)
      · obtain ⟨j,hj,hj'⟩ := e
        change x (.inl i) ≤ a
        rw [onchild hj hj']
        exact (hz j hj).1.2.2.1.2 i a ha
      simpa [x,e] using hb.2 i a ha
    intro j i
    by_cases e : A (.inr (j,i))
    · obtain ⟨l,hl,hl'⟩ := e
      rw [onchild hl hl']
      exact (hz l hl).1.2.2.2 j i
    have no : S.tree.parent j ≠ u := fun hj ↦ e
      ⟨j,hj,S.tree.child j,tableComputation_aux_self _ _,Or.inr rfl⟩
    have he := ho j
    rw [ite_eq_right no] at he
    simp only [x,dite_eq_right e,Sum.elim_inr,he.1]
    split
    · exact hk.2.2 i
    simp
  refine ⟨x,⟨sol,⟨hk.1,?_⟩,?_,?_⟩,hy,orig,link,?_⟩
  · intro j hj i
    have ne : S.tree.parent j ≠ u := fun he ↦ S.tree.distinct j
      (hj.trans he.symm)
    have e := ho j
    rw [ite_eq_right ne,ite_eq_left hj] at e
    exact (congrFun e.1.symm i).trans (trace j (.inr hj) i)
  · rw [tableComputation_aux_sum V sol orig,← hg]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split
    next hj => rw [child_eq j hj]; exact (hz j hj).2.2.1
    next hj =>
      have he := ho j
      rw [ite_eq_right hj] at he
      exact he.2.1.symm
  · change evaluate I.c.val _ = tableComputation_aux_cost I S u X
    rw [tableComputation_aux_sum V sol orig,tableComputation_aux_cost]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split
    next hj => rw [child_eq j hj]; exact (hz j hj).2.2.2
    next hj =>
      have he := ho j
      rw [ite_eq_right hj] at he
      exact he.2.2.symm
  intro j hj
  obtain ⟨r,hr,hr'⟩ := hi j hj
  refine ⟨r,hr,?_⟩
  rw [hr']
  unfold AttainsChildEntry
  rw [child_eq j hj]
  exact hz j hj
end

section

variable {I : Center.Data} {S : SignedTree I.n b k} {u : Fin b}
  {C : Fin k → Table I.L.G} {q : Triple} {h : I.L.G} {c : ℚ}

private theorem tableComputation_aux_min (H : CenteredTree I S)
    {x} (hx : SubtreeEntry I S u q h c x) :
    ∃ a, (∃ z, SubtreeEntry I S u q h a z) ∧
      ∀ b y, SubtreeEntry I S u q h b y → a ≤ b := by
  let r : ℤ := ↑(I.L.m-1)
  let box := Finset.Icc (tableComputation_aux_end I S u I.sys.lower (-r))
    (tableComputation_aux_end I S u I.sys.upper r)
  let f (z : Coordinates I.n k → ℤ) := evaluate I.c.val (z ∘ Sum.inl)
  let F := box.filter fun z ↦ SubtreeEntry I S u q h (f z) z
  have mem {a z} (e : SubtreeEntry I S u q h a z) : z ∈ F := by
    have hb := ((tableComputation_aux_box H u z).mp e.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨fun i ↦ (hb i).1,fun i ↦ (hb i).2⟩,
      by unfold f; rw [e.2.2.2]; exact e⟩
  obtain ⟨z,hz,le⟩ := Finset.exists_min_image F f ⟨x,mem hx⟩
  refine ⟨f z,⟨z,(Finset.mem_filter.mp hz).2⟩,fun b y hy ↦ ?_⟩
  exact (le _ (mem hy)).trans_eq hy.2.2.2

private theorem tableComputation_aux_project (H : CenteredTree I S)
    (ht : ∀ j, S.tree.parent j = u → SubtreeTable I S (S.tree.child j) (C j))
    {x} (hx : SubtreeEntry I S u q h c x) :
    tableComputation_aux_key I S u q ∧
    ∃ X, tableComputation_aux_feasible I S u C q h X ∧ tableComputation_aux_cost I S u X ≤ c := by
  have V := H.2.2.2.1
  obtain ⟨hs,hq,hg,hc⟩ := hx
  have key := tableComputation_aux_read I S u x q hs.1 hq
  refine ⟨⟨hq.1,key.1,key.2 hs.2.2.2⟩,?_⟩
  obtain ⟨y,hy,orig,link⟩ := hs.1 u (tableComputation_aux_self _ _)
  let g (j) := evaluate I.L.γ (childRestriction S j x ∘ Sum.inl)
  let a (j) := evaluate I.c.val (childRestriction S j x ∘ Sum.inl)
  have child (j) : ∃ d, if S.tree.parent j = u then
      (C j).offers ((S.slot u j).trace y) (g j) d ∧ d ≤ a j else d = 0 := by
    by_cases hj : S.tree.parent j = u
    · have e : SubtreeEntry I S (S.tree.child j) ((S.slot u j).trace y) (g j) (a j)
          (childRestriction S j x) := by
        refine ⟨tableComputation_aux_restrict H hj hs,⟨fun h ↦
          (S.tree.not_root j h).elim,?_⟩,rfl,rfl⟩
        intro l hl i
        have el := S.tree.injective hl
        subst l
        have ha : Sum.inr (j,i) ∈ scope S (branchAt S (S.tree.child j)) :=
          ⟨_,tableComputation_aux_self _ _,Or.inr rfl⟩
        simpa [childRestriction,ha] using link j (.inl hj) i
      obtain ⟨d,hd⟩ := tableComputation_aux_min H e
      exact ⟨d,by rw [ite_eq_left hj]; exact ⟨(ht j hj _ _ _).mpr hd,hd.2 _ _ e⟩⟩
    exact ⟨0,by simp [hj]⟩
  choose d hd using child
  let X : TableAssignment I.L.G (S.cols u) k :=
    ⟨y,fun j ↦ (S.slot u j).trace y, fun j ↦ if S.tree.parent j = u then g j else 0,d⟩
  refine ⟨X,⟨hy,?_,fun _ ↦ rfl,?_,?_⟩,?_⟩
  · have orzero (a) : tableComputation_aux_orig S u X.x a = x (.inl a) ∨
        tableComputation_aux_orig S u X.x a = 0 := by
      cases he : S.pos u a with
      | none => exact Or.inr (by simp [tableComputation_aux_orig,he])
      | some i => exact Or.inl (by simp [tableComputation_aux_orig,he,X,orig _ _ he])
    have zero : Within I.sys.lower I.sys.upper 0 := H.2.1.2.1.1.2
    constructor
    · intro i l hl
      rcases orzero i with e|e <;> rw [e]
      · exact hs.2.2.1.1 _ _ hl
      exact zero.1 _ _ hl
    intro i l hl
    rcases orzero i with e|e <;> rw [e]
    · exact hs.2.2.1.2 _ _ hl
    exact zero.2 _ _ hl
  · intro j
    have he := hd j
    by_cases hj : S.tree.parent j = u
    · rw [ite_eq_left hj] at he
      simpa [X,hj] using he.1
    rw [ite_eq_right hj] at he ⊢
    refine ⟨?_,ite_eq_right hj,he⟩
    by_cases hj' : S.tree.child j = u
    · rw [ite_eq_left hj']
      exact funext fun i ↦ (link j (.inr hj') i).trans (hq.2 j hj' i).symm
    have off := V.off u j (not_or.mpr ⟨hj,hj'⟩)
    simp [X,off,hj',Slot.trace]
  · rw [← hg,tableComputation_aux_sum V hs orig]
  rw [← hc,tableComputation_aux_sum V hs orig,tableComputation_aux_cost]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  have he := hd j
  by_cases hj : S.tree.parent j = u
  · rw [ite_eq_left hj] at he ⊢
    exact he.2
  rw [ite_eq_right hj] at he ⊢
  exact he.le

end

section

open Certificates

/-- Input data and the promises for a single update. -/
private structure tableComputation_aux_Input where
  I : Center.Data
  b : ℕ
  k : ℕ
  S : SignedTree I.n b k
  u : Fin b
  C : Fin k → Table I.L.G
  a : ∀ j, Fractions (C j).size
  H : CenteredTree I S
  valid : ∀ j, S.tree.parent j = u → SubtreeTable I S (S.tree.child j) (C j) ∧
    ∀ i, (a j).val i = ((C j).row i).c

local notation "NodeData" => tableComputation_aux_Input
variable (D : NodeData)

private abbrev tableComputation_aux_Choice :=
  TableAssignment D.I.L.G (D.S.cols D.u) D.k

private structure tableComputation_aux_Result where
  found : Bool
  cost : ℚ
  y : Vec ℤ (D.S.cols D.u)
  idx : ∀ j, Option (Fin (D.C j).size)

local notation "Reply" => tableComputation_aux_Result

private def tableComputation_aux_ok (q : Triple) (h : D.I.L.G) (R : Reply D) :=
  if R.found then
    AttainsRow D.I D.S D.u D.C ⟨q,h,R.cost⟩ R.y R.idx ∧
    ∀ a x, SubtreeEntry D.I D.S D.u q h a x → R.cost ≤ a
  else ∀ a x, ¬ SubtreeEntry D.I D.S D.u q h a x

private def tableComputation_aux_none : Reply D := ⟨false,0,0,fun _ ↦ none⟩

private theorem tableComputation_aux_absent (q : Triple) (h : D.I.L.G)
    (hn : tableComputation_aux_key D.I D.S D.u q →
      ∀ X, ¬ tableComputation_aux_feasible D.I D.S D.u D.C q h X) :
    tableComputation_aux_ok D q h (tableComputation_aux_none D) := by
  intro a x he
  obtain ⟨hk,X,hf,_⟩ := tableComputation_aux_project D.H (fun j hj ↦ (D.valid j hj).1) he
  exact hn hk X hf

private theorem tableComputation_aux_present (q : Triple) (h : D.I.L.G)
    (hk : tableComputation_aux_key D.I D.S D.u q)
    (X : tableComputation_aux_Choice D)
    (f : tableComputation_aux_feasible D.I D.S D.u D.C q h X)
    (opt : ∀ Y, tableComputation_aux_feasible D.I D.S D.u D.C q h Y →
      tableComputation_aux_cost D.I D.S D.u X ≤ tableComputation_aux_cost D.I D.S D.u Y)
    (idx : ∀ j, Option (Fin (D.C j).size))
    (hi : ∀ j, D.S.tree.parent j = D.u → ∃ r, idx j = some r ∧
      (D.C j).row r = ⟨X.q j,X.h j,X.c j⟩) :
    tableComputation_aux_ok D q h ⟨true,tableComputation_aux_cost D.I D.S D.u X,X.x,idx⟩ := by
  refine ⟨tableComputation_aux_glue D.H (fun j hj ↦ (D.valid j hj).1) hk f hi,?_⟩
  intro a x he
  obtain ⟨_,Y,hy,hle⟩ := tableComputation_aux_project D.H (fun j hj ↦ (D.valid j hj).1) he
  exact (opt Y hy).trans hle

private def tableComputation_aux_active {p : ℕ} (R : Fin p → Reply D) :=
  Finset.univ.filter fun i ↦ (R i).found = true

private def tableComputation_aux_pack {p : ℕ} (keys : Fin p → Triple × D.I.L.G)
    (R : Fin p → Reply D) :=
  let F := tableComputation_aux_active D R
  let f := F.orderEmbOfFin rfl
  let key := fun i ↦ keys (f i)
  let res := fun i ↦ R (f i)
  let d := factor D.I.c
  Value.pair (.pair (.vec F.card fun i ↦ .pair (.integerVector (key i).1)
      (.groupIndex D.I.L.e (key i).2))
    (.pair (.rats fun i ↦ (d : ℚ) * (res i).cost) (.rats fun _ : Fin F.card ↦ (d : ℚ))))
    (.vec F.card fun i ↦ .pair (.integerVector (res i).y)
      (.vec D.k fun j ↦ .occurrence ((res i).idx j)))

private theorem tableComputation_aux_packed {p : ℕ} (keys : Fin p → Triple × D.I.L.G)
    (inj : Function.Injective keys)
    (full : ∀ q h, tableComputation_aux_key D.I D.S D.u q → ∃ i, keys i = (q,h))
    (R : Fin p → Reply D)
    (ok : ∀ i, tableComputation_aux_ok D (keys i).1 (keys i).2 (R i)) :
    AttainingTable D.I D.S D.u D.C (tableComputation_aux_pack D keys R) := by
  let F := tableComputation_aux_active D R
  let f := F.orderEmbOfFin rfl
  let key := fun i ↦ keys (f i)
  let res := fun i ↦ R (f i)
  let row := fun i ↦ (⟨(key i).1,(key i).2,(res i).cost⟩ : Entry D.I.L.G)
  have good (i) : AttainsRow D.I D.S D.u D.C (row i) (res i).y (res i).idx ∧
      ∀ a x, SubtreeEntry D.I D.S D.u (key i).1 (key i).2 a x → (res i).cost ≤ a := by
    have hf : f i ∈ F := F.orderEmbOfFin_mem _ _
    have e := (Finset.mem_filter.mp hf).2
    have h := ok (f i)
    rw [tableComputation_aux_ok,ite_eq_left e] at h
    exact h
  have reach {q h c x} (he : SubtreeEntry D.I D.S D.u q h c x) :
      ∃ i, key i = (q,h) := by
    have hk := tableComputation_aux_read D.I D.S D.u _ _ he.1.1 he.2.1
    obtain ⟨i,hi⟩ := full q h ⟨he.2.1.1,hk.1,hk.2 he.1.2.2.2⟩
    have found : (R i).found = true := by
      by_contra hn
      have h' := ok i
      rw [tableComputation_aux_ok,ite_eq_right hn,hi] at h'
      exact h' c x he
    have him : i ∈ Set.range f := by
      rw [show f = F.orderEmbOfFin rfl from rfl,Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,found⟩
    obtain ⟨a,rfl⟩ := him
    exact ⟨a,hi⟩
  have h0 : SubtreeEntry D.I D.S D.u 0 0 0 0 := by
    refine ⟨⟨zeros D.H.2.2.2.1,fun _ _ ↦ rfl,D.H.2.1.2.1.1.2,by simp⟩,
      ⟨fun _ ↦ rfl,fun _ _ _ ↦ rfl⟩,?_,?_⟩ <;> simp [evaluate]
  have nonempty : 0 < F.card := Nat.zero_lt_of_lt (reach h0).choose.isLt
  have valid (i) : (row i).q ∈ W := by
    obtain ⟨x,he,_⟩ := (good i).1
    exact (tableComputation_aux_read D.I D.S D.u _ _ he.1.1 he.2.1).1
  let T : Table D.I.L.G := ⟨F.card,row,nonempty,valid, inj.comp f.injective⟩
  have ht : SubtreeTable D.I D.S D.u T := by
    intro q h a
    constructor
    · rintro ⟨i,hi⟩
      change row i = _ at hi
      have h' := (good i).1
      rw [hi] at h'
      obtain ⟨x,he,_⟩ := h'
      refine ⟨⟨x,he⟩,?_⟩
      have le : ∀ c y, SubtreeEntry D.I D.S D.u (row i).q (row i).h c y →
          (row i).c ≤ c := (good i).2
      rwa [hi] at le
    rintro ⟨⟨x,hx⟩,le⟩
    obtain ⟨i,hi⟩ := reach hx
    obtain ⟨z,hz,_⟩ := (good i).1
    have he := (good i).2
    unfold row at hz
    rw [hi] at hz he
    exact ⟨i,show row i = _ by unfold row; rw [hi,le_antisymm (he _ _ hx) (le _ _ hz)]⟩
  have numer (i) : ∃ z : ℤ, (z : ℚ) = (factor D.I.c : ℚ) * (res i).cost := by
    obtain ⟨x,he,_⟩ := (good i).1
    let y := x ∘ Sum.inl
    refine ⟨clearVec D.I.c ⬝ᵥ y,?_⟩
    have cost : evaluate D.I.c.val y = (res i).cost := he.2.2.2
    have e := (Int.castRingHom ℚ).map_dotProduct (clearVec D.I.c) y
    change ((clearVec D.I.c ⬝ᵥ y : ℤ) : ℚ) = intVec ℚ (clearVec D.I.c) ⬝ᵥ _ at e
    rw [← cost,evaluate_eq_dot,e,cleared,smul_dotProduct,smul_eq_mul]
    rfl
  choose z hz using numer
  let w : Fractions T.size := ⟨z,fun _ ↦ factor D.I.c,fun _ ↦ positive D.I.c⟩
  refine ⟨T,w,fun i ↦ (res i).y,fun i ↦ (res i).idx,ht,tableComputation_aux_realized D.H ht,?_,
    fun i ↦ ⟨?_,(good i).1⟩⟩
  · unfold tableComputation_aux_pack tableWithChoices menu Value.fractions
    simp only [w,Value.integerVector,hz]
    rfl
  change (z i : ℚ) / (factor D.I.c : ℚ) = (res i).cost
  rw [hz,mul_div_cancel_left₀ _ (posQ D.I.c).ne']

end

section
open Certificates
local notation "NodeData" => tableComputation_aux_Input
local notation "Reply" => tableComputation_aux_Result

private abbrev tableComputation_aux_width (m : ℕ) := (m-1)+(m-1)+1
private abbrev tableComputation_aux_count (m : ℕ) :=
  tableComputation_aux_width m * tableComputation_aux_width m * m

local notation "side" => tableComputation_aux_width
local notation "countKeys" => tableComputation_aux_count

private def tableComputation_aux_triple (r a b : ℕ) : Triple :=
  let x := (a : ℤ) - r
  let y := (b : ℤ) - r
  ![x,y,-(x+y)]

private def tableComputation_aux_grid (D : NodeData) (j : Fin (countKeys D.I.L.m)) :
    Triple × D.I.L.G :=
  let v := finProdFinEquiv.symm j
  let i := finProdFinEquiv.symm v.1
  (tableComputation_aux_triple (D.I.L.m-1) i.1.val i.2.val,D.I.L.e v.2)

local notation "grid" => tableComputation_aux_grid

private theorem tableComputation_aux_unique (D : NodeData) : Function.Injective (grid D) := by
  intro j k e
  have h := congrArg Prod.fst e
  apply finProdFinEquiv.symm.injective
  refine Prod.ext (finProdFinEquiv.symm.injective (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    (D.I.L.e.injective (congrArg Prod.snd e))
  · exact Int.ofNat_inj.mp (sub_left_inj.mp (congrFun h 0))
  exact Int.ofNat_inj.mp (sub_left_inj.mp (congrFun h 1))

private theorem tableComputation_aux_full (D : NodeData) (q : Triple) (h : D.I.L.G)
    (hk : tableComputation_aux_key D.I D.S D.u q) : ∃ i, grid D i = (q,h) := by
  let r := D.I.L.m-1
  let loc (a) : Fin (side D.I.L.m) :=
    ⟨(q a + r).toNat,by have := hk.2.2 a; unfold tableComputation_aux_width r; omega⟩
  have e (a) : ((loc a).val : ℤ) - r = q a := by
    have := hk.2.2 a
    simp only [loc,r]
    omega
  refine ⟨finProdFinEquiv (finProdFinEquiv (loc 0,loc 1),D.I.L.e.symm h),?_⟩
  simp only [tableComputation_aux_grid,Equiv.symm_apply_apply,Equiv.apply_symm_apply,
    tableComputation_aux_triple,show D.I.L.m-1 = r from rfl,e]
  congr 1
  ext i
  have : q 0 + q 1 + q 2 = 0 := hk.2.1
  fin_cases i <;> simp
  omega

private def tableComputation_aux_reply (D : NodeData) (R : Reply D) :=
  Value.pair (.bit R.found) (.pair (.rat R.cost)
    (.pair (.integerVector R.y) (.vec D.k fun j ↦ .occurrence (R.idx j))))

private def tableComputation_aux_gridValue (D : NodeData) (i : Fin (countKeys D.I.L.m)) :=
  Value.pair (.integerVector (grid D i).1) (.groupIndex D.I.L.e (grid D i).2)

variable {Ω : Type 1} {E : Env Ω} {D : Ω → NodeData}

private theorem tableComputation_aux_unpack {n m : Ω → ℕ} {j : ∀ i, Fin (m i * n i)}
    (hm : SP E (fun i ↦ .idx (m i))) (hn : SP E (fun i ↦ .idx (n i)))
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (finProdFinEquiv.symm (j i)).1.val) := by
  let R := fun i (a : Fin (m i)) ↦ Height.pack a (finProdFinEquiv.symm (j i)).2 = j i
  have h (i) : ∃ a, R i a := ⟨_,finProdFinEquiv.apply_symm_apply _⟩
  have hv := hn.unpackVertex hm hj
  refine (hm.selectIndex (R := R) h (fun _ l ha ↦
    ((hn.pull l).packIndex ha (hv.pull l)).eqFin (hj.pull l))).congr fun i ↦ ?_
  have e : pick (h i) = (finProdFinEquiv.symm (j i)).1 :=
    congrArg Prod.fst ((Equiv.eq_symm_apply _).mpr (pick_spec (h i)))
  rw [e]

private theorem tableComputation_aux_three {x y z : Ω → ℚ}
    (hx : SP E (fun i ↦ .rat (x i))) (hy : SP E (fun i ↦ .rat (y i)))
    (hz : SP E (fun i ↦ .rat (z i))) :
    SP E (fun i ↦ .rats ![x i,y i,z i]) := by
  refine (Run.const E 3).vector fun F l hj ↦ ?_
  refine (((hj.eq (.zero F)).iteQ (hx.pull l)
    ((hj.eq (.one F)).iteQ (hy.pull l) (hz.pull l)))).congr ?_
  rintro ⟨i,j⟩
  fin_cases j <;> simp

private theorem tableComputation_aux_gridCode
    (a : SP E (fun i ↦ (D i).I.input)) :
    SP E (fun i ↦ .vec _ (tableComputation_aux_gridValue (D i))) := by
  have m := (Run.labellingGroup a.fst).snd.len
  have r := m.sub (.one E)
  have d := (r.add r).add (.one E)
  have d2 := d.mul d
  refine ((d2.mul m).vec fun F l hj ↦ ?_)
  have hg := (m.pull l).unpackVertex (d2.pull l) hj
  have h := tableComputation_aux_unpack (d2.pull l) (m.pull l) hj
  have x := (tableComputation_aux_unpack (d.pull l) (d.pull l) h).castQ.subQ (r.castQ.pull l)
  have y := ((d.pull l).unpackVertex (d.pull l) h).castQ.subQ (r.castQ.pull l)
  refine ((tableComputation_aux_three x y (x.addQ y).negQ).both hg).congr ?_
  intro i
  simp only [tableComputation_aux_gridValue,tableComputation_aux_grid,Value.groupIndex,
    Equiv.symm_apply_apply,tableComputation_aux_triple,Value.integerVector]
  congr 2
  ext j
  fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one,
    show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Int.cast_add,
    Int.cast_neg,Int.cast_sub,Int.cast_natCast]

private theorem tableComputation_aux_packCode {R : ∀ i, Fin (countKeys (D i).I.L.m) → Reply (D i)}
    (a : SP E (fun i ↦ (D i).I.input))
    (res : SP E (fun i ↦ .vec _ fun j ↦ tableComputation_aux_reply (D i) (R i j))) :
    SP E (fun i ↦ tableComputation_aux_pack (D i) (grid (D i)) (R i)) := by
  have keys := tableComputation_aux_gridCode a
  have mask : SP E (fun i ↦ .mask (tableComputation_aux_active (D i) (R i))) := by
    refine keys.len.mask fun _ l hj ↦ ?_
    exact ((res.pull l).get (i := fun i ↦ i.2) hj).fst.holds.iff fun _ ↦
      by simp [tableComputation_aux_active]
  have list := mask.orderedIndices (fun _ ↦ rfl)
  have denom := factors a.snd.snd.snd.snd.snd
  refine Run.both (P := fun _ _ ↦ True) (Run.both (P := fun _ _ ↦ True)
    (list.len.vec ?_) (Run.both (P := fun _ _ ↦ True) (list.len.vector ?_)
      (list.len.vector fun _ l _ ↦ denom.pull l))) (list.len.vec ?_)
  · intro _ l hj
    exact (keys.pull l).get ((list.pull l).get (i := fun i ↦ i.2) hj)
  · intro _ l hj
    exact (denom.pull l).mulQ ((res.pull l).get ((list.pull l).get (i := fun i ↦ i.2) hj)).snd.fst
  intro _ l hj
  exact ((res.pull l).get ((list.pull l).get (i := fun i ↦ i.2) hj)).snd.snd

end

section
open Certificates
local notation "NodeData" => tableComputation_aux_Input
local notation "Reply" => tableComputation_aux_Result
local notation "Bound" => TableProgram.Bound
local notation "Prog" => TableProgram.Prog
local notation "Scale" => TableProgram.Scale
local notation "grid" => tableComputation_aux_grid
local notation "countKeys" => tableComputation_aux_count

private structure tableComputation_aux_Group where
  G : Type
  add : AddCommGroup G
  fin : Fintype G

attribute [local instance] tableComputation_aux_Group.add tableComputation_aux_Group.fin

private structure tableComputation_aux_Case where
  F : tableComputation_aux_Group
  D : NodeData
  iso : D.I.L.G ≃+ F.G

private structure tableComputation_aux_Query extends tableComputation_aux_Case where
  q : Triple
  h : D.I.L.G

local notation "Query" => tableComputation_aux_Query

private def tableComputation_aux_src (D : NodeData) := childTableInput D.I D.S D.u D.C D.a

private def tableComputation_aux_request (a : Query) :=
  Value.pair (tableComputation_aux_src a.D)
    (.pair (.integerVector a.q) (.groupIndex a.D.I.L.e a.h))

private def tableComputation_aux_solved {Ω : Type 1} (B : Scale Ω) (s : Ω → Value)
    (A : Ω → Query) :=
  ∃ r : ∀ i, Reply (A i).D, Prog B s (fun i ↦ tableComputation_aux_reply (A i).D (r i)) ∧
    ∀ i, tableComputation_aux_ok (A i).D (A i).q (A i).h (r i)

private def tableComputation_aux_solver (K : tableComputation_aux_Group → ℕ) :=
  ∀ {Ω : Type 1} (B : Scale Ω) (s : Ω → Value) (A : Ω → Query),
    (∀ i, B.m i = (A i).D.I.L.m) → Bound B.m B.t (fun i ↦ K (A i).F) →
    Prog B s (fun i ↦ tableComputation_aux_request (A i)) →
    tableComputation_aux_solved B s A

private def tableComputation_aux_scale (K : tableComputation_aux_Group → ℕ) :
    Scale tableComputation_aux_Case where
  m i := i.D.I.L.m
  t i := K i.F + (tableComputation_aux_src i.D).words
  w i := K i.F + (tableComputation_aux_src i.D).words + (tableComputation_aux_src i.D).width
  le _ := Nat.le_add_right ..

private theorem tableComputation_aux_all {K : tableComputation_aux_Group → ℕ}
    (solve : tableComputation_aux_solver K) :
    ∃ y, Prog (tableComputation_aux_scale K) (fun i ↦ tableComputation_aux_src i.D) y ∧
      ∀ i, AttainingTable i.D.I i.D.S i.D.u i.D.C (y i) := by
  let B := tableComputation_aux_scale K
  let s := fun i : tableComputation_aux_Case ↦ tableComputation_aux_src i.D
  have a : Prog B s s := TableProgram.Prog.act
    (TableProgram.Bound.base.mono fun _ ↦ Nat.le_add_left ..)
    (TableProgram.Bound.base.mono fun _ ↦ Nat.le_add_left ..) (Act.arg _ rfl)
  let n := fun i : tableComputation_aux_Case ↦ countKeys i.D.I.L.m
  have g : Prog B s (fun i ↦ .vec (n i) (tableComputation_aux_gridValue i.D)) :=
    a.process (fun i ↦ i.D.H.1) fun _ h _ ↦ tableComputation_aux_gridCode h
  have num : Prog B s (fun i ↦ .idx (n i)) :=
    (a.pair g).after (Act.arg _ rfl).snd.len
  let A := fun i : Steps n ↦
    (⟨i.1,(grid i.1.D i.2).1,(grid i.1.D i.2).2⟩ : Query)
  let r := fun i : Steps n ↦ Value.pair (s i.1) (.idx i.2.val)
  let B' := B.pull (Sigma.fst : Steps n → tableComputation_aux_Case)
  have arg : Prog B' r r := by
    have t := a.words.pull (Sigma.fst : Steps n → tableComputation_aux_Case)
    have w := a.width.pull (Sigma.fst : Steps n → tableComputation_aux_Case)
    have len := num.idx.pull (Sigma.fst : Steps n → tableComputation_aux_Case)
    refine TableProgram.Prog.act (((t.add len).add (.const 2)).mono ?_) (w.mono ?_)
      (Act.arg _ rfl)
    · intro i
      simp only [r,Value.words]
      have := i.2.isLt
      omega
    intro i
    simp [r,Value.width]
  have req : Prog B' r (fun i ↦ tableComputation_aux_request (A i)) :=
    arg.fst.pair ((arg.fst.fst.pair arg.snd).process (fun i ↦ i.1.D.H.1) fun _ h j ↦
      (tableComputation_aux_gridCode h).get (i := fun i ↦ i.2) j)
  obtain ⟨R,hr,ok⟩ := solve B' r A (fun _ ↦ rfl)
    (TableProgram.Bound.base.mono fun _ ↦ Nat.le_add_right ..) req
  let out := fun (i : tableComputation_aux_Case) (j : Fin (n i)) ↦ R ⟨i,j⟩
  have rows := num.tab (f := fun i j ↦ tableComputation_aux_reply i.D (out i j)) hr
  refine ⟨fun i ↦ tableComputation_aux_pack i.D (grid i.D) (out i),
    (a.fst.pair rows).process (fun i ↦ i.D.H.1) (fun _ ai ri ↦ tableComputation_aux_packCode ai ri),
    fun i ↦ tableComputation_aux_packed i.D _ (tableComputation_aux_unique i.D)
      (tableComputation_aux_full i.D) _ (fun j ↦ ok ⟨i,j⟩)⟩

/-! ### Numbering the group in a graph call -/
section
variable {H G : Type} [AddCommGroup H] [AddCommGroup G] {m v e t : ℕ}
  (f : H ≃+ G) (g : Fin m ≃ H) (P : TableGraph H v e t)

private def tableComputation_aux_mapTable (T : Table H) : Table G where
  size := T.size
  row i := ⟨(T.row i).q,f (T.row i).h,(T.row i).c⟩
  nonempty := T.nonempty
  valid := T.valid
  distinct := by
    intro i j he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact T.distinct (Prod.ext a (f.injective b))

private theorem tableComputation_aux_offer (T : Table H) (q h c) :
    (tableComputation_aux_mapTable f T).offers q (f h) c ↔ T.offers q h c := by
  simp [Table.offers,tableComputation_aux_mapTable,Entry.mk.injEq,
    show ∀ a : Entry H, a = ⟨q,h,c⟩ ↔ a.q = q ∧ a.h = h ∧ a.c = c by
      rintro ⟨_,_,_⟩; simp]

private theorem tableComputation_aux_mapSplit (T : Table H) (hs : T.Splitting) :
    (tableComputation_aux_mapTable f T).Splitting := by
  intro q h c r k d
  obtain ⟨h,rfl⟩ := f.surjective h
  obtain ⟨k,rfl⟩ := f.surjective k
  rw [tableComputation_aux_offer,tableComputation_aux_offer]
  intro a b
  obtain ⟨D,hq,hh,hu,hp⟩ := hs a b
  refine ⟨⟨D.n,D.step,f ∘ D.label⟩,hq,?_,hu,?_⟩
  · change (∑ i, f (D.label i)) = f k - f h
    exact (map_sum f D.label Finset.univ).symm.trans ((congrArg f hh).trans (map_sub f k h))
  intro s h' z
  obtain ⟨p,ok,le⟩ := hp s h' z
  refine ⟨p,fun j ↦ ?_,le⟩
  change (tableComputation_aux_mapTable f T).offers _ (f h + ∑ i with z i = j, f (D.label i)) _
  rw [← map_sum,← map_add,tableComputation_aux_offer]
  exact ok j

private def tableComputation_aux_mapGraph : TableGraph G v e t where
  D := ⟨P.D.toArcEndpoints,f ∘ P.D.gain⟩
  price := P.price
  lo := P.lo
  hi := P.hi
  terminals := P.terminals
  table j := tableComputation_aux_mapTable f (P.table j)
  prices := P.prices
  displayed := P.displayed
  target := f P.target

private def tableComputation_aux_mapX (X : TableAssignment H e t) : TableAssignment G e t :=
  ⟨X.x,X.q,f ∘ X.h,X.c⟩

private theorem tableComputation_aux_onto (Y : TableAssignment G e t) :
    ∃ X, tableComputation_aux_mapX f X = Y :=
  ⟨⟨Y.x,Y.q,f.symm ∘ Y.h,Y.c⟩,by simp [tableComputation_aux_mapX,Function.comp_def]⟩

private theorem tableComputation_aux_labelled (b : Problem v) (φ : Vec ℤ v)
    (X : TableAssignment H e t) :
    Labelled (tableComputation_aux_mapGraph f P) b φ (tableComputation_aux_mapX f X) ↔
      Labelled P b φ X := by
  have he : totalLabel (tableComputation_aux_mapGraph f P) (tableComputation_aux_mapX f X) =
      f (totalLabel P X) := by
    simp [totalLabel,evaluate,tableComputation_aux_mapGraph,tableComputation_aux_mapX,
      map_sum,map_zsmul]
  unfold Labelled Ordinary
  rw [he,show (tableComputation_aux_mapGraph f P).target = f P.target from rfl,f.injective.eq_iff]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · cases b <;> rfl
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j ↦
    tableComputation_aux_offer f (P.table j) _ _ _))

private theorem tableComputation_aux_input_eq :
    (tableComputation_aux_mapGraph f P).input (g.trans f.toEquiv) = P.input g := by
  simp [TableGraph.input,Value.fixedTable,Value.labels,Value.groupIndex,
    tableComputation_aux_mapGraph,tableComputation_aux_mapTable,Function.comp_def]
  ext j
  simp [TableGraph.tableInput,menu,Value.groupIndex]

private theorem tableComputation_aux_output_eq {n} (z : Vec ℤ n) (X : TableAssignment H e t) :
    tableOutput (g.trans f.toEquiv) z (tableComputation_aux_mapX f X) = tableOutput g z X := by
  simp [tableOutput,Value.labels,Value.groupIndex,tableComputation_aux_mapX,Function.comp_def]

private theorem tableComputation_aux_flow_eq (b : Vec ℤ v) (out : Value) :
    FlowOptimum (g.trans f.toEquiv) (tableComputation_aux_mapGraph f P) b out →
      FlowOptimum g P b out := by
  rintro (⟨h,no⟩|⟨Y,eq,h,le⟩)
  · exact .inl ⟨h,fun X hX ↦ no (tableComputation_aux_mapX f X) ((tableComputation_aux_labelled f P (.inl b) 0 X).mpr hX)⟩
  obtain ⟨X,rfl⟩ := tableComputation_aux_onto f Y
  refine .inr ⟨X,?_,(tableComputation_aux_labelled f P _ _ X).mp h,fun Y hY ↦
    le (tableComputation_aux_mapX f Y) ((tableComputation_aux_labelled f P (.inl b) 0 Y).mpr hY)⟩
  exact eq.trans (congrArg withResult (tableComputation_aux_output_eq f g X.x X))

private theorem tableComputation_aux_pot_eq (a : Fin v) (out : Value) :
    PotentialOptimum (g.trans f.toEquiv) (tableComputation_aux_mapGraph f P) a (fun _ ↦ True) out →
      PotentialOptimum g P a (fun _ ↦ True) out := by
  rintro (⟨h,no⟩|⟨φ,Y,eq,h,le⟩)
  · exact .inl ⟨h,fun φ X hX ↦ no φ (tableComputation_aux_mapX f X) ⟨trivial,(tableComputation_aux_labelled f P (.inr a) φ X).mpr hX.2⟩⟩
  obtain ⟨X,rfl⟩ := tableComputation_aux_onto f Y
  refine .inr ⟨φ,X,?_,⟨trivial,(tableComputation_aux_labelled f P _ _ X).mp h.2⟩,fun ψ Y hY ↦
    le ψ (tableComputation_aux_mapX f Y) ⟨trivial,(tableComputation_aux_labelled f P (.inr a) ψ Y).mpr hY.2⟩⟩
  exact eq.trans (congrArg withResult (tableComputation_aux_output_eq f g
    ((List.ofFn φ).eraseIdx a.val).get X))

private theorem tableComputation_aux_size : P.dimensions ≤ (P.input g).words := by
  have hb : ∑ j, (P.table j).domain.card ≤ (Value.vec t (P.tableInput g)).words := by
    rw [Value.words]
    refine le_trans ?_ ((Nat.le_add_right _ t).trans (Nat.le_add_right _ 1))
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h : (P.table j).domain.card ≤ (P.table j).size :=
      Finset.card_image_le.trans (by simp)
    simp only [TableGraph.tableInput,menu,Value.words]
    omega
  unfold TableGraph.dimensions TableGraph.input
  simp only [Value.words] at hb ⊢
  omega

end

private def tableComputation_aux_graphCalls (K : tableComputation_aux_Group → ℕ) :=
  ∀ {Ω : Type 1} {B : Scale Ω} {s : Ω → Value} {A : Ω → Query} {v : Ω → ℕ}
    (P : ∀ i, TableGraph (A i).D.I.L.G (v i) ((A i).D.S.cols (A i).D.u) (A i).D.k),
    (∀ i, B.m i = (A i).D.I.L.m) → Bound B.m B.t (fun i ↦ K (A i).F) →
    (∀ i, (P i).Valid) →
    (∀ b : ∀ i, Vec ℤ (v i),
      Prog B s (fun i ↦ .pair ((P i).input (A i).D.I.L.e) (.integerVector (b i))) →
      ∃ z, Prog B s z ∧ ∀ i, FlowOptimum (A i).D.I.L.e (P i) (b i) (z i)) ∧
    (∀ a : ∀ i, Fin (v i), (∀ i, (P i).D.Connected) →
      Prog B s (fun i ↦ .pair ((P i).input (A i).D.I.L.e) (.idx (a i).val)) →
      ∃ z, Prog B s z ∧ ∀ i, PotentialOptimum (A i).D.I.L.e (P i) (a i) (fun _ ↦ True) (z i))

private theorem tableComputation_aux_transport {v e k m : ℕ}
    {H : Type} [AddCommGroup H] {F : tableComputation_aux_Group}
    (f : H ≃+ F.G) (g : Fin m ≃ H) (P : TableGraph H v e k)
    (V : P.Valid) (p : ICode) (d w : ℕ → ℕ) (C : ℕ)
    (input : Value) (ok : Value → Prop)
    (J : ∀ {n : ℕ}, (Fin n ≃ F.G) → TableGraph F.G v e k → Value → Prop)
    (a : ∀ g' : Fin (Fintype.card F.G) ≃ F.G, ∀ P' : TableGraph F.G v e k,
      P'.Valid → P'.D.toArcEndpoints = P.D.toArcEndpoints →
      Runs p (d (Fintype.card F.G)) (w (Fintype.card F.G)) P'.dimensions
        (.pair (P'.input g') input) (J g' P') C)
    (he : ∀ z, J (g.trans f.toEquiv) (tableComputation_aux_mapGraph f P) z → ok z) :
    Runs p (d m) (w m) P.dimensions (.pair (P.input g) input) ok C := by
  have m' : m = Fintype.card F.G :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (g.trans f.toEquiv))
  subst m
  have hv : (tableComputation_aux_mapGraph f P).Valid :=
    ⟨V.1,fun j ↦ tableComputation_aux_mapSplit f _ (V.2 j)⟩
  have r := a (g.trans f.toEquiv) (tableComputation_aux_mapGraph f P) hv rfl
  rw [tableComputation_aux_input_eq] at r
  obtain ⟨t,z,e,n,ht,hw,hz⟩ := r
  exact ⟨t,z,e,n,ht,hw,he z hz⟩

private theorem tableComputation_aux_calls : ∃ K, tableComputation_aux_graphCalls K := by
  obtain ⟨p,d,w,hd,hw,flow⟩ := optimizationOverFlows
  obtain ⟨q,_,d',w',hd',hw',pot⟩ := optimizationOverPotentials
  let k := fun F : tableComputation_aux_Group ↦ (flow F.G).choose
  let l := fun F : tableComputation_aux_Group ↦ (pot F.G).choose
  refine ⟨fun F ↦ k F + l F,?_⟩
  intro Ω B s A v P hm hc V
  constructor
  · intro b h
    have dim := h.fst.words.mono (fun i ↦ tableComputation_aux_size (A i).D.I.L.e (P i))
    refine h.call (q := p) hd hw (hc.mono (x := fun i ↦ k (A i).F)
      (fun _ ↦ Nat.le_add_right ..)) dim ?_
    intro i
    rw [hm]
    refine tableComputation_aux_transport (F := (A i).F) (A i).iso _ _ (V i) p d w
      (k (A i).F) _ _ (fun g P' ↦ FlowOptimum g P' (b i)) ?_
      (tableComputation_aux_flow_eq (A i).iso _ _ _)
    exact fun g P' h' _ ↦ (flow (A i).F.G).choose_spec g P' (b i) h'
  intro a hconn h
  have dim := h.fst.words.mono (fun i ↦ tableComputation_aux_size (A i).D.I.L.e (P i))
  refine h.call (q := q) hd' hw' (hc.mono (x := fun i ↦ l (A i).F)
    (fun _ ↦ Nat.le_add_left ..)) dim ?_
  intro i
  rw [hm]
  refine tableComputation_aux_transport (F := (A i).F) (A i).iso _ _ (V i) q d' w'
    (l (A i).F) _ _ (fun g P' ↦ PotentialOptimum g P' (a i) (fun _ ↦ True)) ?_
    (tableComputation_aux_pot_eq (A i).iso _ _ _)
  intro g P' h' hh
  have hco : P'.D.Connected := hh.symm ▸ hconn i
  exact ((pot (A i).F.G).choose_spec g P' (a i) h' hco).2

/-! ### Edge choices and prescribed traces -/

open StarRefinement

local notation "Choice" => tableComputation_aux_Choice
local notation "feasible" => tableComputation_aux_feasible
local notation "orig" => tableComputation_aux_orig
local notation "obj" => tableComputation_aux_cost

private def tableComputation_aux_shape (r : ℕ) (q : Triple) : Prop :=
  (r = 0 → q = 0) ∧ (r = 1 → q = ![q 0,-q 0,0])

private theorem tableComputation_aux_shape_trace {e} (s : Slot e) (x : Vec ℤ e) :
    tableComputation_aux_shape (arity s) (s.trace x) := by
  cases s <;> simp [tableComputation_aux_shape,arity,Slot.trace]

private def tableComputation_aux_admissible (a : Query) : Prop :=
  tableComputation_aux_key a.D.I a.D.S a.D.u a.q ∧
    ∀ j, a.D.S.tree.child j = a.D.u →
      tableComputation_aux_shape (arity (a.D.S.slot a.D.u j)) a.q

private theorem tableComputation_aux_reject {a : Query} (ha : ¬tableComputation_aux_admissible a) :
    tableComputation_aux_ok a.D a.q a.h (tableComputation_aux_none a.D) := by
  apply tableComputation_aux_absent
  intro hk X hf
  apply ha
  refine ⟨hk,fun j hj ↦ ?_⟩
  have e := hf.2.2.2.1 j
  have hn : a.D.S.tree.parent j ≠ a.D.u :=
    fun he ↦ a.D.S.tree.distinct j (hj.trans he.symm)
  rw [ite_eq_right hn,ite_eq_left hj] at e
  rw [← e.1,← hf.2.2.1]
  exact tableComputation_aux_shape_trace _ _

private structure tableComputation_aux_Trial extends toQuery : tableComputation_aux_Query where
  ok : tableComputation_aux_admissible toQuery

local notation "Trial" => tableComputation_aux_Trial

private structure tableComputation_aux_Menu (G : Type) where
  table : Table G
  price : Fractions table.size
  equal : ∀ i, price.val i = (table.row i).c

private def tableComputation_aux_pin {G : Type} [AddCommGroup G]
    (q : Triple) (hq : q ∈ W) : tableComputation_aux_Menu G :=
  ⟨⟨1,fun _ ↦ ⟨q,0,0⟩,by decide,fun _ ↦ hq,fun _ _ _ ↦ Subsingleton.elim ..⟩,
    ⟨0,1,fun _ ↦ Nat.one_pos⟩,by simp [Fractions.val]⟩

private theorem tableComputation_aux_pinSplit {G : Type} [AddCommGroup G] (q : Triple)
    (hq : q ∈ W) : (tableComputation_aux_pin (G := G) q hq).table.Splitting := by
  intro u g c w h d hu hw
  simp [tableComputation_aux_pin,Table.offers] at hu hw
  obtain ⟨rfl,rfl,rfl⟩ := hu
  obtain ⟨rfl,rfl,rfl⟩ := hw
  refine ⟨⟨0,0,0⟩,by simp,by simp,fun i ↦ Fin.elim0 i,fun s _ z ↦ ⟨0,?_,by simp⟩⟩
  simp [tableComputation_aux_pin,Table.offers]

variable (a : Trial)

private def tableComputation_aux_fixed (j : Fin a.D.k) : Triple :=
  if a.D.S.tree.child j = a.D.u then a.q else 0

private theorem tableComputation_aux_fixed_sum (j) : tableComputation_aux_fixed a j ∈ W := by
  unfold tableComputation_aux_fixed
  split
  · exact a.ok.1.2.1
  simp [W]

private def tableComputation_aux_menus (j : Fin a.D.k) : tableComputation_aux_Menu a.D.I.L.G :=
  if hj : a.D.S.tree.parent j = a.D.u then ⟨a.D.C j,a.D.a j,(a.D.valid j hj).2⟩
  else tableComputation_aux_pin _ (tableComputation_aux_fixed_sum a j)

local notation "menus" => tableComputation_aux_menus
local notation "fixedQ" => tableComputation_aux_fixed

private theorem tableComputation_aux_splitMenus (j) : (menus a j).table.Splitting := by
  unfold tableComputation_aux_menus
  split
  next hj => exact tableComputation_aux_splitting a.D.H (a.D.valid j hj).1
  exact tableComputation_aux_pinSplit _ _

private theorem tableComputation_aux_offers (j q h c) :
    (menus a j).table.offers q h c ↔
      if a.D.S.tree.parent j = a.D.u then (a.D.C j).offers q h c
      else q = fixedQ a j ∧ h = 0 ∧ c = 0 := by
  unfold tableComputation_aux_menus
  by_cases hj : a.D.S.tree.parent j = a.D.u
  · rw [dite_eq_left hj,ite_eq_left hj]
  rw [dite_eq_right hj,ite_eq_right hj]
  simp [tableComputation_aux_pin,Table.offers,eq_comm]

private theorem tableComputation_aux_traceBounds {j q h c} (ho : (menus a j).table.offers q h c) :
    q ∈ W ∧ tableComputation_aux_shape (arity (a.D.S.slot a.D.u j)) q ∧
      ∀ i, (q i).natAbs ≤ a.D.I.L.m-1 := by
  rw [tableComputation_aux_offers] at ho
  split at ho
  next hj =>
    obtain ⟨x,he⟩ := (((a.D.valid j hj).1 _ _ _).mp ho).1
    have hq := tableComputation_aux_read a.D.I a.D.S _ _ _ he.1.1 he.2.1
    refine ⟨hq.1,?_,hq.2 he.1.2.2.2⟩
    have hm := he.1.1 _ (tableComputation_aux_self _ _)
    obtain ⟨y,_,_,hy⟩ := hm
    have eq : q = (a.D.S.slot (a.D.S.tree.child j) j).trace y :=
      funext fun i ↦ (he.2.1.2 j rfl i).trans (hy j (.inr rfl) i).symm
    rw [eq,← hj,a.D.H.2.2.2.1.paired]
    exact tableComputation_aux_shape_trace _ _
  rw [ho.1]
  refine ⟨tableComputation_aux_fixed_sum _ _,?_⟩
  unfold tableComputation_aux_fixed
  split
  next hj => exact ⟨a.ok.2 j hj,a.ok.1.2.2⟩
  simp [tableComputation_aux_shape,show (![0,0,0] : Triple) = 0 by ext i; fin_cases i <;> rfl]

private abbrev tableComputation_aux_Local (X : Choice a.D) :=
  feasible a.D.I a.D.S a.D.u a.D.C a.q a.h X

private abbrev tableComputation_aux_value (X : Choice a.D) :=
  obj a.D.I a.D.S a.D.u X

private theorem tableComputation_aux_local_iff (X : Choice a.D) :
    tableComputation_aux_Local a X ↔
      Kernel (a.D.S.display a.D.u) X.x ∧
      Within a.D.I.sys.lower a.D.I.sys.upper (orig a.D.S a.D.u X.x) ∧
      (∀ j, (a.D.S.slot a.D.u j).trace X.x = X.q j) ∧
      (∀ j, (menus a j).table.offers (X.q j) (X.h j) (X.c j)) ∧
      evaluate a.D.I.L.γ (orig a.D.S a.D.u X.x) + ∑ j, X.h j = a.h := by
  simp only [tableComputation_aux_Local,tableComputation_aux_feasible,tableComputation_aux_offers,
    tableComputation_aux_fixed]

local notation "LocalOK" => tableComputation_aux_Local
local notation "score" => tableComputation_aux_value

private abbrev tableComputation_aux_e (a : Trial) := a.D.S.cols a.D.u
private abbrev tableComputation_aux_slot (a : Trial) := a.D.S.slot a.D.u
private abbrev tableComputation_aux_name (a : Trial) := a.D.S.name a.D.u
private abbrev tableComputation_aux_origVec (a : Trial) := orig a.D.S a.D.u
private abbrev tableComputation_aux_r (a : Trial) : ℤ := ↑(a.D.I.L.m-1)

local notation "arcs" => tableComputation_aux_e
local notation "slots" => tableComputation_aux_slot
local notation "names" => tableComputation_aux_name
local notation "vecOrig" => tableComputation_aux_origVec
local notation "rad" => tableComputation_aux_r

private def tableComputation_aux_load {G : Type} (c : Vec G a.D.I.n) (d : G) (i : Fin (arcs a)) :=
  ((names a i).map c).getD d

private def tableComputation_aux_prices : Fractions (arcs a) :=
  ⟨tableComputation_aux_load a a.D.I.c.num 0,tableComputation_aux_load a a.D.I.c.den 1,
    fun i ↦ by
      unfold tableComputation_aux_load
      cases names a i with
      | none => exact Nat.one_pos
      | some x => exact a.D.I.c.pos x⟩

private def tableComputation_aux_bound (endpt : Vec (Option ℤ) a.D.I.n) (r : ℤ) :=
  tableComputation_aux_load a (fun i ↦ (endpt i).getD 0) r

private def tableComputation_aux_term {e v : ℕ} (G : Graph v e) (o : Fin v) : Slot e → Fin 3 → Fin v
  | .empty => fun _ ↦ o
  | .single i => ![G.tail i,G.head i,G.head i]
  | .triple f => G.tail ∘ f

local notation "loadAt" => tableComputation_aux_load
local notation "boundAt" => tableComputation_aux_bound
local notation "termAt" => tableComputation_aux_term

private def tableComputation_aux_problem {v} (G : Graph v (arcs a)) (o : Fin v) (r : ℤ) :
    TableGraph a.D.I.L.G v (arcs a) a.D.k where
  D := ⟨G,loadAt a a.D.I.L.γ 0⟩
  price := tableComputation_aux_prices a
  lo := boundAt a a.D.I.sys.lower (-r)
  hi := boundAt a a.D.I.sys.upper r
  terminals j := termAt G o (slots a j)
  table j := (menus a j).table
  prices j := (menus a j).price
  displayed j := (menus a j).equal
  target := a.h

local notation "network" => tableComputation_aux_problem

private theorem tableComputation_aux_original {G : Type} [AddCommGroup G]
    (w : Vec G a.D.I.n) (y : Vec ℤ (arcs a)) :
    evaluate (loadAt a w 0) y = evaluate w (vecOrig a y) := by
  let F (i : Fin (arcs a)) (j : Fin a.D.I.n) : G := if names a i = some j then y i • w j else 0
  calc
    _ = ∑ i, ∑ j, F i j := by
      apply Finset.sum_congr rfl
      intro i _
      cases he : names a i with
      | none => simp [tableComputation_aux_load,F,he]
      | some j => simp [tableComputation_aux_load,F,he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [F,tableComputation_aux_name,a.D.H.2.2.2.1.inverse,tableComputation_aux_origVec,
        tableComputation_aux_orig]
      cases he : a.D.S.pos a.D.u j <;> simp

private theorem tableComputation_aux_bounds (r : ℤ) (y : Vec ℤ (arcs a)) :
    (boundAt a a.D.I.sys.lower (-r) ≤ y ∧ y ≤ boundAt a a.D.I.sys.upper r) ↔
      Within a.D.I.sys.lower a.D.I.sys.upper (vecOrig a y) ∧
      ∀ i, names a i = none → -r ≤ y i ∧ y i ≤ r := by
  have zero : Within a.D.I.sys.lower a.D.I.sys.upper 0 := a.D.H.2.1.2.1.1.2
  constructor
  · rintro ⟨hl,hu⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j l hj
      cases h : a.D.S.pos a.D.u j with
      | none =>
        simpa [tableComputation_aux_origVec,tableComputation_aux_orig,h] using zero.1 _ _ hj
      | some i =>
        have hi : names a i = some j := (a.D.H.2.2.2.1.inverse _ _ _).mpr h
        simpa [tableComputation_aux_origVec,tableComputation_aux_orig,h,
          tableComputation_aux_bound,tableComputation_aux_load,hi,hj] using hl i
    · intro j l hj
      cases h : a.D.S.pos a.D.u j with
      | none =>
        simpa [tableComputation_aux_origVec,tableComputation_aux_orig,h] using zero.2 _ _ hj
      | some i =>
        have hi : names a i = some j := (a.D.H.2.2.2.1.inverse _ _ _).mpr h
        simpa [tableComputation_aux_origVec,tableComputation_aux_orig,h,
          tableComputation_aux_bound,tableComputation_aux_load,hi,hj] using hu i
    intro i hi
    simpa [tableComputation_aux_bound,tableComputation_aux_load,hi] using And.intro (hl i) (hu i)
  rintro ⟨⟨hl,hu⟩,he⟩
  suffices h : ∀ i, boundAt a a.D.I.sys.lower (-r) i ≤ y i ∧
      y i ≤ boundAt a a.D.I.sys.upper r i from ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩
  intro i
  cases hi : names a i with
  | none => simpa [tableComputation_aux_bound,tableComputation_aux_load,hi] using he i hi
  | some j =>
    have hp := (a.D.H.2.2.2.1.inverse _ _ _).mp hi
    obtain ⟨l,u,h₁,h₂,_⟩ := a.D.H.2.1.2.2 j
    change a.D.I.sys.lower j = _ at h₁
    change a.D.I.sys.upper j = _ at h₂
    simpa [tableComputation_aux_bound,tableComputation_aux_load,hi,h₁,h₂,tableComputation_aux_origVec,
      tableComputation_aux_orig,hp] using And.intro (hl j _ h₁) (hu j _ h₂)

private def tableComputation_aux_base (X : Choice a.D) :=
  Within a.D.I.sys.lower a.D.I.sys.upper (vecOrig a X.x) ∧
  (∀ j, (menus a j).table.offers (X.q j) (X.h j) (X.c j)) ∧
  evaluate a.D.I.L.γ (vecOrig a X.x) + ∑ j, X.h j = a.h

local notation "BaseOK" => tableComputation_aux_base

private theorem tableComputation_aux_base_iff (X : Choice a.D) :
    LocalOK a X ↔ BaseOK a X ∧ Kernel (a.D.S.display a.D.u) X.x ∧
      (∀ j, (slots a j).trace X.x = X.q j) := by
  rw [tableComputation_aux_local_iff,tableComputation_aux_base]
  unfold tableComputation_aux_slot tableComputation_aux_origVec
  tauto

section
variable {v : ℕ} (G : Graph v (arcs a)) (o : Fin v) (r : ℤ)

private theorem tableComputation_aux_valid (h : G.Loopless) : (network a G o r).Valid :=
  ⟨h,tableComputation_aux_splitMenus a⟩

private theorem tableComputation_aux_cost_eq (X : Choice a.D) :
    (network a G o r).cost X = score a X := by
  have he : (tableComputation_aux_prices a).val = loadAt a a.D.I.c.val 0 := by
    ext i
    simp only [tableComputation_aux_prices,Fractions.val,tableComputation_aux_load]
    cases names a i <;> simp [Fractions.val]
  change evaluate (tableComputation_aux_prices a).val X.x + ∑ j, X.c j = _
  rw [he,tableComputation_aux_original]
  rfl

private theorem tableComputation_aux_linked (X : Choice a.D) (mode : Problem v) (φ : Vec ℤ v) :
    Labelled (network a G o r) mode φ X ↔
      BaseOK a X ∧ (∀ i, names a i = none → -r ≤ X.x i ∧ X.x i ≤ r) ∧
      Linked (network a G o r) φ X.x X.q mode := by
  unfold Labelled Ordinary TableGraph.Choices totalLabel tableComputation_aux_base
  simp only [tableComputation_aux_problem,tableComputation_aux_original]
  have he := tableComputation_aux_bounds a r X.x
  tauto

end

/-- Lift by setting the first virtual arc of a triple to zero. -/
private def tableComputation_aux_addend {e : ℕ} (s : Slot e) (q : Triple) : Vec ℤ e :=
  match s with
  | .empty => 0
  | .single i => Pi.single i (q 0)
  | .triple f => Pi.single (f 1) (q 1) - Pi.single (f 2) (q 0)

local notation "liftQ" => tableComputation_aux_addend

private theorem tableComputation_aux_outside {e : ℕ} (s : Slot e) (q : Triple)
    (i : Fin e) (hi : i ∉ s.uses) : liftQ s q i = 0 := by
  cases s with
  | empty => rfl
  | single j =>
    have : i ≠ j := hi
    simp [tableComputation_aux_addend,this]
  | triple f =>
    have h (t) : i ≠ f t := fun e ↦ hi ⟨_,e.symm⟩
    simp [tableComputation_aux_addend,h]

private theorem tableComputation_aux_at_slot {e : ℕ} (s : Slot e) (q : Triple)
    (hd : s.distinct) (hw : q ∈ W) (hq : tableComputation_aux_shape (arity s) q)
    (r : ℤ) (hr : ∀ i, -r ≤ q i ∧ q i ≤ r) (x : Vec ℤ e)
    (hx : ∀ i ∈ s.uses, x i = liftQ s q i) :
    s.trace x = q ∧ ∀ i ∈ s.uses, -r ≤ x i ∧ x i ≤ r := by
  cases s with
  | empty => exact ⟨(hq.1 rfl).symm,by simp [Slot.uses]⟩
  | single j =>
    have he : x j = q 0 := by simpa [tableComputation_aux_addend] using hx j (by simp [Slot.uses])
    constructor
    · simpa [Slot.trace,he] using (hq.2 rfl).symm
    intro i hi
    rw [show i = j from hi,he]
    exact hr 0
  | triple f =>
    have hd' : Function.Injective f := hd
    have h (t) := hx (f t) ⟨t,rfl⟩
    have h0 : x (f 0) = 0 := by
      simpa [tableComputation_aux_addend,Pi.single_apply,hd'.eq_iff] using h 0
    have h1 : x (f 1) = q 1 := by
      simpa [tableComputation_aux_addend,Pi.single_apply,hd'.eq_iff] using h 1
    have h2 : x (f 2) = -q 0 := by
      simpa [tableComputation_aux_addend,Pi.single_apply,hd'.eq_iff] using h 2
    have : q 0 + q 1 + q 2 = 0 := hw
    constructor
    · ext i
      change x (f i) - x (f (i-1)) = _
      fin_cases i
      · change x (f 0) - x (f 2) = q 0
        omega
      · change x (f 1) - x (f 0) = q 1
        omega
      change x (f 2) - x (f 1) = q 2
      omega
    rintro _ ⟨i,rfl⟩
    have := hr 0
    have := hr 1
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,
      h0,h1,h2] <;> omega

private def tableComputation_aux_clip (x : Vec ℤ (arcs a)) (i : Fin (arcs a)) :=
  if (names a i).isSome then x i else 0

private def tableComputation_aux_restore (X : Choice a.D) : Choice a.D :=
  {X with x := tableComputation_aux_clip a X.x + ∑ j, liftQ (slots a j) (X.q j)}

local notation "clipX" => tableComputation_aux_clip
local notation "restore" => tableComputation_aux_restore

private theorem tableComputation_aux_phys (X : Choice a.D) (i) (hi : (names a i).isSome) :
    (restore a X).x i = X.x i := by
  have h (j) := tableComputation_aux_outside (slots a j) (X.q j) i
    ((a.D.H.2.2.2.1.partition _ _).mp hi j)
  simp [tableComputation_aux_restore,tableComputation_aux_clip,Finset.sum_apply,h,hi]

private theorem tableComputation_aux_marker (X : Choice a.D) (j) (i) (hi : i ∈ (slots a j).uses) :
    (restore a X).x i = liftQ (slots a j) (X.q j) i := by
  have hn : ¬ (names a i).isSome :=
    fun e ↦ (a.D.H.2.2.2.1.partition _ _).mp e j hi
  simp only [tableComputation_aux_restore,Pi.add_apply,tableComputation_aux_clip,ite_eq_right hn,
    zero_add,Finset.sum_apply]
  apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
  exact fun l _ ne ↦ tableComputation_aux_outside _ _ _ (a.D.H.2.2.2.1.apart _ j l ne.symm i hi)

private theorem tableComputation_aux_restoreOk {X : Choice a.D} (h : BaseOK a X) :
    (∀ j, (slots a j).trace (restore a X).x = X.q j) ∧
    ∀ i, names a i = none → -rad a ≤ (restore a X).x i ∧ (restore a X).x i ≤ rad a := by
  have hslot (j) := tableComputation_aux_traceBounds a (h.2.1 j)
  have ok (j) := tableComputation_aux_at_slot (slots a j) (X.q j)
    (a.D.H.2.2.2.1.distinct _ _) (hslot j).1 (hslot j).2.1 (rad a)
    (fun i ↦ by have := (hslot j).2.2 i; unfold tableComputation_aux_r; omega)
    (restore a X).x (tableComputation_aux_marker a X j)
  refine ⟨fun j ↦ (ok j).1,fun i hi ↦ ?_⟩
  have hn : ¬ (names a i).isSome := by simp [hi]
  obtain ⟨j,hj⟩ := not_forall.mp (mt (a.D.H.2.2.2.1.partition _ _).mpr hn)
  exact (ok j).2 _ (not_not.mp hj)

private theorem tableComputation_aux_same {x y : Vec ℤ (arcs a)}
    (h : ∀ i, (names a i).isSome → y i = x i) :
    vecOrig a y = vecOrig a x := by
  ext i
  simp only [tableComputation_aux_origVec,tableComputation_aux_orig]
  cases e : a.D.S.pos a.D.u i with
  | none => rfl
  | some j =>
    exact h j (Option.isSome_iff_exists.mpr ⟨i,(a.D.H.2.2.2.1.inverse _ _ _).mpr e⟩)

private theorem tableComputation_aux_preserve (X : Choice a.D) {x : Vec ℤ (arcs a)}
    (h : ∀ i, (names a i).isSome → x i = X.x i) :
    (BaseOK a {X with x} ↔ BaseOK a X) ∧ score a {X with x} = score a X := by
  have he := tableComputation_aux_same a h
  simp only [tableComputation_aux_base,tableComputation_aux_value,tableComputation_aux_cost,
    tableComputation_aux_origVec] at *
  simp only [he,and_self,iff_self]

private theorem tableComputation_aux_move {X : Choice a.D} (hx : LocalOK a X) :
    LocalOK a (restore a X) ∧ score a (restore a X) = score a X := by
  have V := a.D.H.2.2.2.1
  obtain ⟨hb,hk,ht⟩ := (tableComputation_aux_base_iff a X).mp hx
  have hp := tableComputation_aux_preserve a X (tableComputation_aux_phys a X)
  have hm := (tableComputation_aux_restoreOk a hb).1
  refine ⟨(tableComputation_aux_base_iff a _).mpr ⟨hp.1.mpr hb,?_,hm⟩,hp.2⟩
  let y := (restore a X).x
  let z (j) (i) := if i ∈ (slots a j).uses then y i - X.x i else 0
  have hz (j) : Kernel (a.D.S.display a.D.u) (z j) := by
    have he := (hm j).trans (ht j).symm
    by_cases hs : (slots a j).short
    · have zero : z j = 0 := by
        unfold z
        cases e : slots a j with
        | empty => ext; simp [Slot.uses]
        | single i =>
          rw [e] at he
          have eq : y i = X.x i := congrFun he 0
          ext l
          by_cases h : l = i
          · subst l; simp [eq]
          simp [Slot.uses,h]
        | triple f => simp [e,Slot.short] at hs
      obtain ⟨_,M,_,hM⟩ := Traces.display _ _ (V.shape a.D.u)
      exact (hM ℤ _).mp (by rw [zero,mulVec_zero])
    apply ((V.line _ _ hs).1 _ (fun i hi ↦ ite_eq_right hi)).mpr
    change ∀ i ∈ (slots a j).uses, ∀ l ∈ (slots a j).uses, z j i = z j l
    cases e : slots a j with
    | empty | single => simp [e,Slot.short] at hs
    | triple f =>
      rw [e] at he
      have diff (i : Fin 3) : y (f i) - y (f (i-1)) = X.x (f i) - X.x (f (i-1)) := congrFun he i
      have h1 : y (f 1) - y (f 0) = X.x (f 1) - X.x (f 0) := diff 1
      have h2 : y (f 2) - y (f 1) = X.x (f 2) - X.x (f 1) := diff 2
      rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩
      have eq (i) : z j (f i) = y (f 0) - X.x (f 0) := by
        unfold z
        rw [e,ite_eq_left (show f i ∈ (Slot.triple f).uses from ⟨_,rfl⟩)]
        fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,
          show (⟨2,by decide⟩ : Fin 3) = 2 from rfl] <;> omega
      rw [eq,eq]
  have eq : y = X.x + ∑ j, z j := by
    ext i
    rw [Pi.add_apply,Finset.sum_apply]
    by_cases hi : (names a i).isSome
    · have e (j) : z j i = 0 := ite_eq_right ((V.partition _ _).mp hi j)
      simp only [e,Finset.sum_const_zero,add_zero]
      exact tableComputation_aux_phys a X i hi
    obtain ⟨j,hj⟩ := not_forall.mp (mt (V.partition _ _).mpr hi)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · unfold z
      rw [ite_eq_left (not_not.mp hj)]
      abel
    exact fun l _ ne ↦ ite_eq_right (V.apart _ j l ne.symm i (not_not.mp hj))
  obtain ⟨_,M,_,hM⟩ := Traces.display _ _ (V.shape a.D.u)
  apply (hM ℤ y).mp
  rw [eq,mulVec_add,mulVec_sum,(hM ℤ _).mpr hk]
  rw [zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ (hM ℤ _).mpr (hz j)

section
variable {e v : ℕ} (D : Graph v e)

private def tableComputation_aux_names : Fin (e+e) → Fin v := Fin.append D.tail D.head

private def tableComputation_aux_Seen (x : Fin v) := ∃ i, tableComputation_aux_names D i = x

private theorem tableComputation_aux_seen_tail (i) : tableComputation_aux_Seen D (D.tail i) :=
  ⟨i.castAdd _,by simp [tableComputation_aux_names]⟩

private theorem tableComputation_aux_seen_head (i) : tableComputation_aux_Seen D (D.head i) :=
  ⟨Fin.natAdd e i,Fin.append_right _ _ _⟩

open scoped Classical in
private def tableComputation_aux_number (x : Fin v) : Fin (e+e+1) :=
  if h : tableComputation_aux_Seen D x then (pick h).castSucc else Fin.last _

private def tableComputation_aux_dense : Graph (e+e+1) e :=
  ⟨tableComputation_aux_number D ∘ D.tail, tableComputation_aux_number D ∘ D.head⟩

private theorem tableComputation_aux_number_of_seen {x} (hx : tableComputation_aux_Seen D x) : tableComputation_aux_number D x = (pick hx).castSucc := by
  simp [tableComputation_aux_number,hx]

private theorem tableComputation_aux_number_iff {x y} (hx : tableComputation_aux_Seen D x) (hy : tableComputation_aux_Seen D y) :
    tableComputation_aux_number D x = tableComputation_aux_number D y ↔ x = y := by
  refine ⟨fun h ↦ ?_,fun h ↦ congrArg _ h⟩
  rw [tableComputation_aux_number_of_seen D hx,tableComputation_aux_number_of_seen D hy] at h
  have he : pick hx = pick hy := Fin.castSucc_injective _ h
  exact (pick_spec hx).symm.trans ((congrArg (tableComputation_aux_names D) he).trans (pick_spec hy))

private theorem tableComputation_aux_dense_loopless (h : D.Loopless) : (tableComputation_aux_dense D).Loopless :=
  fun i hi ↦ h i ((tableComputation_aux_number_iff D (tableComputation_aux_seen_tail D i) (tableComputation_aux_seen_head D i)).mp hi)

end

local notation "denseG" => tableComputation_aux_dense

section
variable {v e : ℕ} (D : Graph v e)

private theorem tableComputation_aux_send_at (p : Fin e → Fin v)
    (hp : ∀ i, tableComputation_aux_Seen D (p i)) {x} (hx : tableComputation_aux_Seen D x)
    (y : Vec ℤ e) :
    contribution (tableComputation_aux_number D ∘ p) y (tableComputation_aux_number D x) =
      contribution p y x := by
  simp only [contribution,Function.comp_apply,tableComputation_aux_number_iff D (hp _) hx]

private theorem tableComputation_aux_outflow (y : Vec ℤ e) :
    D.outflow y = -(D.incidence *ᵥ y) := by
  ext i
  simp [ArcEndpoints.outflow,contribution,Digraph.incidence,mulVec,dotProduct,
    sub_mul,ite_mul,Finset.sum_sub_distrib]

private theorem tableComputation_aux_dense_eq (y : Vec ℤ e) :
    Kernel (.graphic v D) y ↔ (denseG D).outflow y = 0 := by
  have eq : Kernel (.graphic v D) y ↔ D.outflow y = 0 := by
    simp [Kernel,tableComputation_aux_outflow]
  rw [eq]
  simp only [tableComputation_aux_dense,ArcEndpoints.outflow]
  constructor
  · intro h
    funext x
    by_cases hx : ∃ b, tableComputation_aux_Seen D b ∧ tableComputation_aux_number D b = x
    · obtain ⟨b,hb,rfl⟩ := hx
      rw [Pi.sub_apply,tableComputation_aux_send_at D D.tail (tableComputation_aux_seen_tail D) hb,
        tableComputation_aux_send_at D D.head (tableComputation_aux_seen_head D) hb]
      exact congrFun h b
    push Not at hx
    simp [contribution,hx _ (tableComputation_aux_seen_tail D _),hx _ (tableComputation_aux_seen_head D _)]
  intro h
  funext x
  by_cases hx : tableComputation_aux_Seen D x
  · have hz := congrFun h (tableComputation_aux_number D x)
    rw [Pi.sub_apply,tableComputation_aux_send_at D D.tail (tableComputation_aux_seen_tail D) hx,
      tableComputation_aux_send_at D D.head (tableComputation_aux_seen_head D) hx] at hz
    exact hz
  have ht (i) : D.tail i ≠ x := fun he ↦ hx (he ▸ tableComputation_aux_seen_tail D i)
  have hh (i) : D.head i ≠ x := fun he ↦ hx (he ▸ tableComputation_aux_seen_head D i)
  simp [contribution,ht,hh]

private theorem tableComputation_aux_sendOne (f : Fin e → Fin v) (i : Fin e) (t : ℤ) (x) :
    contribution f (Pi.single i t) x = if f i = x then t else 0 := by
  unfold contribution
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  exact fun j _ h ↦ by simp [h]

private theorem tableComputation_aux_transfer (o : Fin v) (s : Slot e)
    (he : ∀ f, s = .triple f → ∀ i, D.head (f i) = D.tail (f (i+1)))
    {q} (hw : q ∈ W) (hq : tableComputation_aux_shape (arity s) q) :
    D.outflow (liftQ s q) = contribution (termAt D o s) q := by
  ext x
  cases s with
  | empty => simp [hq.1 rfl,tableComputation_aux_addend,ArcEndpoints.outflow,contribution]
  | single i =>
    have eq := hq.2 rfl
    have h1 : q 1 = -q 0 := congrFun eq 1
    have h2 : q 2 = 0 := congrFun eq 2
    simp only [tableComputation_aux_addend,ArcEndpoints.outflow,Pi.sub_apply,
      tableComputation_aux_sendOne]
    simp [contribution,tableComputation_aux_term,Fin.sum_univ_succ,h1,h2,sub_eq_add_neg]
    congr 1
    split_ifs <;> simp
  | triple f =>
    have h1 : D.head (f 1) = D.tail (f 2) := he f rfl 1
    have h2 : D.head (f 2) = D.tail (f 0) := he f rfl 2
    have eq : q 0 + q 1 + q 2 = 0 := hw
    have sub (y z : Vec ℤ e) : D.outflow (y-z) = D.outflow y - D.outflow z := by
      rw [tableComputation_aux_outflow,mulVec_sub,tableComputation_aux_outflow,
        tableComputation_aux_outflow]
      abel
    rw [tableComputation_aux_addend,sub,Pi.sub_apply]
    simp only [ArcEndpoints.outflow,Pi.sub_apply,tableComputation_aux_sendOne,h1,h2]
    simp [contribution,tableComputation_aux_term,Fin.sum_univ_succ]
    split_ifs <;> omega

end

section
variable {v : ℕ} {D : Graph v (arcs a)}
  (hd : a.D.S.display a.D.u = .graphic v D)

private abbrev tableComputation_aux_flowProblem (D : Graph v (arcs a)) :=
  network a (denseG D) (Fin.last _) 0

local notation "flowNet" => tableComputation_aux_flowProblem

include hd

private theorem tableComputation_aux_balance (X : Choice a.D) (hb : BaseOK a X) :
    Kernel (a.D.S.display a.D.u) (restore a X).x ↔
      FlowBalance (flowNet a D) 0 (clipX a X.x) X.q := by
  have hs := a.D.H.2.2.2.1.shape a.D.u
  rw [hd] at hs
  have eq (j) : (denseG D).outflow (liftQ (slots a j) (X.q j)) =
      contribution ((flowNet a D).terminals j) (X.q j) := by
    have h := tableComputation_aux_traceBounds a (hb.2.1 j)
    exact tableComputation_aux_transfer _ (Fin.last _) (slots a j)
      (fun f hf i ↦ congrArg (tableComputation_aux_number D) ((hs.2 j f hf).2 i)) h.1 h.2.1
  rw [hd,tableComputation_aux_dense_eq]
  change (denseG D).outflow (clipX a X.x + _) = 0 ↔ (denseG D).outflow _ + _ = 0
  simp only [← eq,tableComputation_aux_outflow,mulVec_add,mulVec_sum,neg_add,Finset.sum_neg_distrib]

private theorem tableComputation_aux_flow_convert (X : Choice a.D) :
    Labelled (flowNet a D) (.inl 0) 0 X →
      LocalOK a (restore a X) ∧ score a (restore a X) = (flowNet a D).cost X := by
  rw [tableComputation_aux_linked,tableComputation_aux_cost_eq]
  rintro ⟨hb,hz,_,hf⟩
  have he : clipX a X.x = X.x := by
    ext i
    cases e : names a i with
    | none =>
      have := hz i e
      simp [tableComputation_aux_clip,e]
      omega
    | some => simp [tableComputation_aux_clip,e]
  have hp := tableComputation_aux_preserve a X (tableComputation_aux_phys a X)
  refine ⟨(tableComputation_aux_base_iff a _).mpr ⟨hp.1.mpr hb,?_,
    (tableComputation_aux_restoreOk a hb).1⟩,hp.2⟩
  rw [tableComputation_aux_balance a hd X hb,he]
  exact hf

private theorem tableComputation_aux_flow_back (X : Choice a.D) (hx : LocalOK a X) :
    ∃ Y, Labelled (flowNet a D) (.inl 0) 0 Y ∧ (flowNet a D).cost Y = score a X := by
  have he (i) (hi : (names a i).isSome) : clipX a X.x i = X.x i := ite_eq_left hi
  have hp := tableComputation_aux_preserve a X he
  have hb := ((tableComputation_aux_base_iff a _).mp hx).1
  refine ⟨{X with x := clipX a X.x},?_,(tableComputation_aux_cost_eq ..).trans hp.2⟩
  rw [tableComputation_aux_linked]
  refine ⟨hp.1.mpr hb,fun i hi ↦ by simp [tableComputation_aux_clip,hi],rfl,?_⟩
  exact (tableComputation_aux_balance a hd X hb).mp
    (((tableComputation_aux_base_iff a _).mp (tableComputation_aux_move a hx).1).2.1)

end

section
open Finset

private theorem tableComputation_aux_vert {v e : ℕ} (D : Graph v e) (h : ArcEndpoints.Connected D) :
    0 < v ∧ v ≤ e + e + 1 := by
  obtain ⟨o⟩ := h.nonempty
  have hv := Nat.zero_lt_of_lt o.isLt
  refine ⟨hv,?_⟩
  let U := univ.image D.tail ∪ univ.image D.head
  have all : univ ⊆ insert o U := by
    intro i _
    by_cases he : i = o
    · simp [he]
    have : Nontrivial (Fin v) := ⟨i,o,he⟩
    obtain ⟨j,hj⟩ := h.preconnected.exists_adj_of_nontrivial i
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hj).2 with ⟨l,hl,_⟩ | ⟨l,_,hl⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨l,mem_univ _,hl⟩))
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨l,mem_univ _,hl⟩))
  rw [← Fintype.card_fin v,← card_univ]
  refine (card_le_card all).trans ((card_insert_le ..).trans (Nat.add_le_add_right ?_ 1))
  exact (card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))

variable {v : ℕ} {D : Graph v (arcs a)} (o : Fin v)
  (hd : a.D.S.display a.D.u = .cographic v D)

private abbrev tableComputation_aux_potProblem (D : Graph v (arcs a)) (o : Fin v) :=
  network a D o (rad a)

local notation "potNet" => tableComputation_aux_potProblem

include hd

private theorem tableComputation_aux_terminal (φ : Vec ℤ v) (x : Vec ℤ (arcs a))
    (hx : ∀ i, x i = φ (D.head i) - φ (D.tail i)) (j) :
    (slots a j).trace x = Q (potNet a D o) φ j := by
  have hs := a.D.H.2.2.2.1.shape a.D.u
  rw [hd] at hs
  change (slots a j).trace x = fun i ↦
    φ (termAt D o (slots a j) (i-1)) - φ (termAt D o (slots a j) i)
  cases e : slots a j with
  | empty => simp [Slot.trace,tableComputation_aux_term,Pi.zero_def]
  | single l =>
    ext i
    fin_cases i <;> simp [Slot.trace,tableComputation_aux_term,hx,
      show (0 : Fin 3)-1 = 2 from rfl,
      show (2 : Fin 3)-1 = 1 from rfl]
  | triple f =>
    obtain ⟨_,c,_,he,_⟩ := hs.2.2 j f e
    have h (i) := (he (f i) ⟨_,rfl⟩).1
    ext i
    simp only [Slot.trace,tableComputation_aux_term,Function.comp_apply,hx,h]
    abel

private theorem tableComputation_aux_pot_convert (X : Choice a.D) (φ : Vec ℤ v) :
    Labelled (potNet a D o) (.inr o) φ X → LocalOK a X := by
  rw [tableComputation_aux_linked,tableComputation_aux_base_iff,hd]
  rintro ⟨hb,_,_,hx,hq⟩
  have he (i) : X.x i = φ (D.head i) - φ (D.tail i) := congrFun hx i
  exact ⟨hb,⟨φ,he⟩,fun j ↦ (tableComputation_aux_terminal a o hd φ X.x he j).trans
    (congrFun hq.symm j)⟩

private theorem tableComputation_aux_pot_back (X : Choice a.D) (hx : LocalOK a X) :
    ∃ φ Y, Labelled (potNet a D o) (.inr o) φ Y ∧ (potNet a D o).cost Y = score a X := by
  obtain ⟨hr,he⟩ := tableComputation_aux_move a hx
  obtain ⟨hb,hk,ht⟩ := (tableComputation_aux_base_iff a _).mp hr
  rw [hd] at hk
  obtain ⟨ψ,hψ⟩ := hk
  let φ i := ψ i - ψ o
  have hp (i) : (restore a X).x i = φ (D.head i) - φ (D.tail i) := by
    rw [hψ]
    unfold φ
    abel
  refine ⟨φ,restore a X,?_,(tableComputation_aux_cost_eq ..).trans he⟩
  rw [tableComputation_aux_linked]
  refine ⟨hb,(tableComputation_aux_restoreOk a ((tableComputation_aux_base_iff a X).mp hx).1).2,
    sub_self _,funext hp,?_⟩
  exact funext fun j ↦ (ht j).symm.trans (tableComputation_aux_terminal a o hd _ _ hp j)

end

private abbrev tableComputation_aux_raw (a : Trial) :=
  tableComputation_aux_request a.1

private abbrev tableComputation_aux_tape (a : Trial) (j : Fin a.D.k) :=
  menu a.D.I.L.e (menus a j).table (menus a j).price

local notation "raw" => tableComputation_aux_raw
local notation "tape" => tableComputation_aux_tape

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {m : Ω → ℕ} {e v : Ω → ℕ}

private theorem tableComputation_aux_nodeCode (h : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ .pair (.signedDisplay ((A i).D.S.display (A i).D.u))
      (.pair (.vec (arcs (A i)) fun j ↦ .occurrence (names (A i) j))
        (.pair (.vec (A i).D.I.n fun j ↦ .occurrence ((A i).D.S.pos (A i).D.u j))
          (.vec (A i).D.k fun j ↦ .bagSlot (slots (A i) j))))) :=
  h.fst.snd.fst.snd.get (i := fun i ↦ (A i).D.u) h.fst.snd.snd.fst

private theorem tableComputation_aux_loadCode {G : Ω → Type} {enc : ∀ i, G i → Value}
    {w : ∀ i, Vec (G i) (m i)} {d : ∀ i, G i} {o : ∀ i, Option (Fin (m i))}
    (h : SP E (fun i ↦ .vec _ fun j ↦ enc i (w i j)))
    (p : SP E (fun i ↦ .occurrence (o i))) (z : SP E (fun i ↦ enc i (d i))) :
    SP E (fun i ↦ enc i (((o i).map (w i)).getD (d i))) := by
  apply p.fst.holds.branchOn
  · intro F l
    let j := fun i : {i // (o i).isSome = true} ↦ (o i.val).get i.2
    have hj : SP F (fun i ↦ .idx (j i).val) := (p.snd.pull l).congr fun i ↦ by
      rw [← Option.some_get i.2]
      rfl
    refine ((h.pull l).get (i := j) hj).congr fun i ↦ ?_
    rw [show o i.val = some (j i) from (Option.some_get i.2).symm]
    rfl
  intro _ l
  refine (z.pull l).congr fun i ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp i.2]
  rfl

private theorem tableComputation_aux_localCode {G : Ω → Type} {enc : ∀ i, G i → Value}
    {w : ∀ i, Vec (G i) (A i).D.I.n} {d : ∀ i, G i}
    (q : SP E (fun i ↦ raw (A i)))
    (h : SP E (fun i ↦ .vec _ fun j ↦ enc i (w i j)))
    (z : SP E (fun i ↦ enc i (d i))) :
    SP E (fun i ↦ .vec _ fun j ↦ enc i (loadAt (A i) (w i) (d i) j)) := by
  have n := (tableComputation_aux_nodeCode q).snd.fst
  refine n.len.vec fun _ l hj ↦ ?_
  exact tableComputation_aux_loadCode (enc := fun i ↦ enc i.1) (w := fun i ↦ w i.1)
    (d := fun i ↦ d i.1) (h.pull l) ((n.pull l).get (i := fun i ↦ i.2) hj) (z.pull l)

private theorem tableComputation_aux_priceCode (q : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ .fractions (tableComputation_aux_prices (A i))) := by
  have c := q.fst.fst.snd.snd.snd.snd.snd
  exact (tableComputation_aux_localCode (enc := fun _ (z : ℤ) ↦ .rat z)
    (w := fun i ↦ (A i).D.I.c.num) (d := fun _ ↦ 0) q c.fst
    ((Run.zeroQ E).congr fun _ ↦ by simp)).both
    (tableComputation_aux_localCode (enc := fun _ (z : ℕ) ↦ .rat z)
      (w := fun i ↦ (A i).D.I.c.den) (d := fun _ ↦ 1) q c.snd
      ((Run.oneQ E).congr fun _ ↦ by simp))

private theorem tableComputation_aux_endCode {b : ∀ i, Vec (Option ℤ) (A i).D.I.n}
    {r : Ω → ℤ} (q : SP E (fun i ↦ raw (A i))) (h : SP E (fun i ↦ .ends (b i)))
    (hr : SP E (fun i ↦ .rat (r i))) :
    SP E (fun i ↦ .integerVector (boundAt (A i) (b i) (r i))) :=
  tableComputation_aux_localCode (enc := fun _ (z : ℤ) ↦ .rat z)
    (w := fun i j ↦ (b i j).getD 0) (d := r) q (h.len.vec fun _ l hj ↦
      ((h.pull l).get (i := fun i ↦ i.2) hj).snd) hr

private theorem tableComputation_aux_menusCode (q : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ .vec _ (tape (A i))) := by
  have edges := q.fst.snd.fst.fst.snd
  have node := q.fst.snd.snd.fst
  have group := Run.labellingGroup q.fst.fst.fst
  refine edges.len.vec fun F l hj ↦ ?_
  have edge := (edges.pull l).get (i := fun i ↦ i.2) hj
  have p := edge.fst.eqFin (i := fun i : Steps (fun u ↦ (A u).D.k) ↦ (A i.1).D.S.tree.parent i.2)
    (j := fun i ↦ (A i.1).D.u) (node.pull l)
  have c := edge.snd.eqFin (i := fun i : Steps (fun u ↦ (A u).D.k) ↦ (A i.1).D.S.tree.child i.2)
    (j := fun i ↦ (A i.1).D.u) (node.pull l)
  have tr : SP F (fun i ↦ .integerVector (fixedQ (A i.1) i.2)) :=
    (c.ite (q.snd.fst.pull l) (Run.const F 3).zeroHeights).congr fun i ↦ by
      unfold tableComputation_aux_fixed
      split <;> rfl
  apply p.branchOn
  · intro _ w
    refine (((q.fst.snd.snd.snd.pull l).get (i := fun i ↦ i.2) hj).pull w).congr fun i ↦ ?_
    rw [ite_eq_left i.2,tableComputation_aux_tape,tableComputation_aux_menus,dite_eq_left i.2]
  intro H w
  have key := (tr.pull w).both (group.fst.pull (w.trans l))
  have rows := (Run.one H).vec (x := fun i _ ↦ Value.pair (.integerVector (fixedQ (A i.1.1) i.1.2))
    (.groupIndex (A i.1.1).D.I.L.e 0)) fun _ v _ ↦ key.pull v
  have num := (Run.one H).vector (x := fun _ _ ↦ 0) fun L _ _ ↦ Run.zeroQ L
  have den := (Run.one H).vector (x := fun _ _ ↦ 1) fun L _ _ ↦ Run.oneQ L
  refine (rows.both (num.both den)).congr fun i ↦ ?_
  rw [tableComputation_aux_tape,tableComputation_aux_menus,dite_eq_right i.2]
  simp [menu,tableComputation_aux_pin,Value.fractions,Value.integerVector]

private theorem tableComputation_aux_gainCode (q : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ .labels (A i).D.I.L.e (loadAt (A i) (A i).D.I.L.γ 0)) :=
  tableComputation_aux_localCode (enc := fun i ↦ Value.groupIndex (A i).D.I.L.e)
    (w := fun i ↦ (A i).D.I.L.γ) (d := fun _ ↦ 0) q q.fst.fst.fst.snd.fst
    (Run.labellingGroup q.fst.fst.fst).fst

end

section
variable {Ω : Type 1} {E : Env Ω} {e v : Ω → ℕ}

private def tableComputation_aux_payload {e} : Slot e → Value
  | .empty => .bit false
  | .single i => .idx i.val
  | .triple f => .vec 3 fun i ↦ .idx (f i).val

private theorem tableComputation_aux_tagCode {s : ∀ i, Slot (e i)}
    (h : SP E (fun i ↦ .bagSlot (s i))) :
    SP E (fun i ↦ .pair (.idx (arity (s i))) (tableComputation_aux_payload (s i))) :=
  h.congr fun i ↦ by cases s i <;> rfl

private theorem tableComputation_aux_onSlot {s : ∀ i, Slot (e i)} {F : ∀ i, Slot (e i) → Value}
    (h : SP E (fun i ↦ .bagSlot (s i)))
    (emp : SP E (fun i ↦ F i .empty))
    (one : ∀ {Δ : Type 1} {π : Δ → Ω} {D : Env Δ}, Lift D E π → ∀ t : ∀ i, Fin (e (π i)),
      SP D (fun i ↦ .idx (t i).val) → SP D (fun i ↦ F (π i) (.single (t i))))
    (three : ∀ {Δ : Type 1} {π : Δ → Ω} {D : Env Δ}, Lift D E π →
      ∀ f : ∀ i, Fin 3 → Fin (e (π i)), SP D (fun i ↦ .vec 3 fun j ↦ .idx (f i j).val) →
      SP D (fun i ↦ F (π i) (.triple (f i)))) :
    SP E (fun i ↦ F i (s i)) := by
  have t := tableComputation_aux_tagCode h
  apply (t.fst.eq (.zero E)).branchOn
  · intro _ l
    refine (emp.pull l).congr fun i ↦ ?_
    have he : arity (s i.val) = 0 := i.2
    revert he
    cases s i.val <;> simp [arity]
  intro B l
  apply ((t.fst.pull l).eq (.one B)).branchOn
  · intro C k
    have ex (i : {i : {j // ¬arity (s j) = 0} // arity (s i.1) = 1}) :
        ∃ j, s i.1.1 = .single j := by
      have he := i.2
      revert he
      cases s i.1.1 <;> simp [arity]
    choose j hj using ex
    refine (one (k.trans l) j ((t.snd.pull (k.trans l)).congr fun i ↦ ?_)).congr fun i ↦ ?_
    · rw [hj]; rfl
    rw [hj]
  intro C k
  have ex (i : {i : {j // ¬arity (s j) = 0} // ¬ arity (s i.1) = 1}) :
      ∃ f, s i.1.1 = .triple f := by
    have h1 := i.2
    have h0 := i.1.2
    revert h1 h0
    cases s i.1.1 <;> simp [arity]
  choose j hj using ex
  refine (three (k.trans l) j ((t.snd.pull (k.trans l)).congr fun i ↦ ?_)).congr fun i ↦ ?_
  · rw [hj]; rfl
  rw [hj]

private def tableComputation_aux_ends {v e : ℕ} (D : Graph v e) :=
  Value.pair (.vec e fun i ↦ .idx (D.tail i).val) (.vec e fun i ↦ .idx (D.head i).val)

private theorem tableComputation_aux_termCode {s : ∀ i, Slot (e i)}
    {D : ∀ i, Graph (v i) (e i)} {o : ∀ i, Fin (v i)}
    (g : SP E (fun i ↦ tableComputation_aux_ends (D i)))
    (a : SP E (fun i ↦ .idx (o i).val))
    (h : SP E (fun i ↦ .bagSlot (s i))) :
    SP E (fun i ↦ .vec 3 fun j ↦ .idx (termAt (D i) (o i) (s i) j).val) := by
  refine tableComputation_aux_onSlot
    (F := fun i s ↦ .vec 3 fun j ↦ .idx (termAt (D i) (o i) s j).val) h
    ((Run.const E 3).vec fun _ l _ ↦ a.pull l) ?_ ?_
  · intro Δ π B l t ht
    have u := (g.fst.pull l).get (i := t) ht
    have w := (g.snd.pull l).get (i := t) ht
    refine (Run.const B 3).vec fun M k hj ↦ ?_
    refine ((hj.eq (.zero M)).ite (u.pull k) (w.pull k)).congr ?_
    rintro ⟨i,j⟩
    fin_cases j <;> simp [tableComputation_aux_term]
  intro Δ π B l f hf
  exact (Run.const B 3).vec fun _ k hj ↦
    (g.fst.pull (k.trans l)).get ((hf.pull k).get (i := fun i ↦ i.2) hj)

end

section
variable {Ω : Type 1} {E : Env Ω} {e v : Ω → ℕ} {D : ∀ u, Graph (v u) (e u)}
    (h : SP E (fun u ↦ .signedGraph (D u)))

include h

private theorem tableComputation_aux_flowNames : SP E (fun u ↦ .slotIDs fun i ↦ (tableComputation_aux_names (D u) i).val) := by
  refine (Run.appendArray h.snd.fst h.snd.snd).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp only [tableComputation_aux_names,Fin.append_left,Fin.append_right]

private theorem tableComputation_aux_flowVertex {x : ∀ u, Fin (v u)}
    (hx : SP E (fun u ↦ .rat (x u).val)) (hv : ∀ u, tableComputation_aux_Seen (D u) (x u)) :
    SP E (fun u ↦ .idx (tableComputation_aux_number (D u) (x u)).val) := by
  let R (u) (i : Fin (e u + e u)) := tableComputation_aux_names (D u) i = x u
  let _ : ∀ u, DecidablePred (R u) := fun _ _ ↦ by unfold R; infer_instance
  have ha := tableComputation_aux_flowNames h
  refine (ha.len.selectIndex (R := R) hv ?_).congr fun i ↦ ?_
  · intro F l hi
    exact (((ha.pull l).entry hi).eqQ (hx.pull l)).iff fun _ ↦ by simp [R,Fin.val_inj]
  · rw [tableComputation_aux_number_of_seen (D i) (hv i)]
    rfl

private theorem tableComputation_aux_flowEnds : SP E (fun u ↦
    .pair (.vec (e u) fun i ↦ .idx ((tableComputation_aux_dense (D u)).tail i))
      (.vec (e u) fun i ↦ .idx ((tableComputation_aux_dense (D u)).head i))) := by
  have he := h.snd.fst.len
  refine (he.vec fun _ l hi ↦ ?_).both (he.vec fun _ l hi ↦ ?_)
  · exact tableComputation_aux_flowVertex (h.pull l) ((h.snd.fst.pull l).entry hi) fun _ ↦ tableComputation_aux_seen_tail _ _
  · exact tableComputation_aux_flowVertex (h.pull l) ((h.snd.snd.pull l).entry hi) fun _ ↦ tableComputation_aux_seen_head _ _

end

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {v e : Ω → ℕ}

private theorem tableComputation_aux_boundedIndex {j : ∀ i, Fin (v i)}
    (n : SP E (fun i ↦ .idx (v i))) (h : SP E (fun i ↦ .rat (j i).val)) :
    SP E (fun i ↦ .idx (j i).val) := by
  let R := fun i (l : Fin (v i)) ↦ l = j i
  have ex (i) : ∃ l, R i l := ⟨_,rfl⟩
  refine (n.selectIndex (R := R) ex (fun _ k hl ↦
    (hl.castQ.eqQ (h.pull k)).iff fun _ ↦ by simp [R,Fin.val_inj])).congr fun i ↦ ?_
  rw [show pick (ex i) = j i from pick_spec (ex i)]

private theorem tableComputation_aux_potEnds {D : ∀ i, Graph (v i) (e i)}
    (g : SP E (fun i ↦ .signedGraph (D i)))
    (hc : ∀ i, ArcEndpoints.Connected (D i)) :
    SP E (fun i ↦ .idx (v i)) ∧ SP E (fun i ↦ tableComputation_aux_ends (D i)) := by
  have n := g.snd.fst.len
  let j := fun i ↦ (⟨v i,Nat.lt_succ_of_le (tableComputation_aux_vert (D i) (hc i)).2⟩ :
    Fin (e i+e i+1+1))
  have nv : SP E (fun i ↦ .idx (v i)) :=
    tableComputation_aux_boundedIndex (j := j) (((n.add n).add (.one E)).add (.one E)) g.fst
  exact ⟨nv,(n.vec fun _ l hi ↦ tableComputation_aux_boundedIndex
      (j := fun i : Steps e ↦ (D i.1).tail i.2) (nv.pull l) ((g.snd.fst.pull l).entry hi)).both
    (n.vec fun _ l hi ↦ tableComputation_aux_boundedIndex (j := fun i : Steps e ↦ (D i.1).head i.2)
      (nv.pull l) ((g.snd.snd.pull l).entry hi))⟩

private theorem tableComputation_aux_netCode {D : ∀ i, Graph (v i) (arcs (A i))}
    {o : ∀ i, Fin (v i)} {r : Ω → ℤ}
    (q : SP E (fun i ↦ raw (A i))) (n : SP E (fun i ↦ .idx (v i)))
    (g : SP E (fun i ↦ tableComputation_aux_ends (D i)))
    (ho : SP E (fun i ↦ .idx (o i).val)) (hr : SP E (fun i ↦ .rat (r i))) :
    SP E (fun i ↦ (network (A i) (D i) (o i) (r i)).input (A i).D.I.L.e) := by
  have ar := g.fst.len
  have data := q.fst.fst.snd.snd.snd
  have t := tableComputation_aux_menusCode q
  have s := (tableComputation_aux_nodeCode q).snd.snd.snd
  have hl := tableComputation_aux_endCode (b := fun i ↦ (A i).D.I.sys.lower)
    (r := fun i ↦ -r i) q data.fst (hr.negQ.congr fun _ ↦ by simp)
  have hu := tableComputation_aux_endCode q data.snd.fst hr
  have labels := q.fst.fst.fst.fst.both ((tableComputation_aux_gainCode q).both q.snd.snd)
  refine n.both (labels.both (Run.both (P := fun _ _ ↦ True)
    (Run.both (P := fun _ _ ↦ True) (ar.vec ?_) ((hl.both hu).both
      (tableComputation_aux_priceCode q))) (t.len.vec ?_)))
  · intro _ l hi
    exact ((g.fst.pull l).get (i := fun i ↦ i.2) hi).both
      ((g.snd.pull l).get (i := fun i ↦ i.2) hi)
  intro _ l hj
  exact (tableComputation_aux_termCode (g.pull l) (ho.pull l)
    ((s.pull l).get (i := fun i ↦ i.2) hj)).both ((t.pull l).get (i := fun i ↦ i.2) hj)

end

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {e v : Ω → ℕ} {X : ∀ i, Choice (A i).D}

private theorem tableComputation_aux_singleCode {j l : ∀ i, Fin (e i)} {z : Ω → ℤ}
    (hj : SP E (fun i ↦ .idx (j i).val)) (hl : SP E (fun i ↦ .idx (l i).val))
    (hz : SP E (fun i ↦ .rat (z i))) :
    SP E (fun i ↦ .rat (((Pi.single (j i) (z i) : Vec ℤ (e i)) (l i) : ℤ) : ℚ)) :=
  ((hl.eqFin hj).ite hz (.zeroQ E)).congr fun i ↦ by
    simp only [Pi.single_apply]
    split <;> simp

private theorem tableComputation_aux_liftCode {j : ∀ i, Fin (e i)} {s : ∀ i, Slot (e i)}
    {q : Ω → Triple} (hj : SP E (fun i ↦ .idx (j i).val))
    (hs : SP E (fun i ↦ .bagSlot (s i))) (hq : SP E (fun i ↦ .integerVector (q i))) :
    SP E (fun i ↦ .rat (liftQ (s i) (q i) (j i))) := by
  have hz := hq.entry (j := fun _ ↦ 0) (.zero E)
  have hu := hq.entry (j := fun _ ↦ 1) (.one E)
  refine tableComputation_aux_onSlot (F := fun i s ↦ .rat (liftQ s (q i) (j i))) hs
    ((Run.zeroQ E).congr fun _ ↦ by simp [tableComputation_aux_addend]) ?_ ?_
  · intro Δ π B l t ht
    exact tableComputation_aux_singleCode (z := fun i ↦ q (π i) 0) ht (hj.pull l) (hz.pull l)
  intro Δ π B l f hf
  have one := tableComputation_aux_singleCode (z := fun i ↦ q (π i) 1)
    (hf.get (i := fun _ ↦ 1) (.one B)) (hj.pull l) (hu.pull l)
  have two := tableComputation_aux_singleCode (z := fun i ↦ q (π i) 0)
    (hf.get (i := fun _ ↦ 2) (.const B 2)) (hj.pull l) (hz.pull l)
  exact (one.subQ two).congr fun _ ↦ by simp [tableComputation_aux_addend]

private theorem tableComputation_aux_flowRead (q : SP E (fun i ↦ raw (A i)))
    (h : SP E (fun i ↦ flowOutput (A i).D.I.L.e (X i))) :
    SP E (fun i ↦ flowOutput (A i).D.I.L.e (restore (A i) (X i))) := by
  have node := (tableComputation_aux_nodeCode q).snd
  refine Run.both (P := fun _ _ ↦ True) (node.fst.len.vector ?_) h.snd
  intro B l hi
  have hx := (h.fst.pull l).entry hi
  have hc := ((node.fst.pull l).get (i := fun i ↦ i.2) hi).fst.holds.iteQ hx (.zeroQ B)
  have hr := (node.snd.snd.len.pull l).sumQ
    (x := fun i j ↦ (liftQ (slots (A i.1) j) ((X i.1).q j) i.2 : ℚ))
    (fun _ w hj ↦ tableComputation_aux_liftCode (hj := hi.pull w)
      ((node.snd.snd.pull (w.trans l)).get (i := fun i ↦ i.2) hj)
      ((h.snd.fst.pull (w.trans l)).get (i := fun i ↦ i.2) hj))
  refine (hc.addQ hr).congr fun i ↦ ?_
  simp only [tableComputation_aux_restore,Pi.add_apply,Finset.sum_apply,
    tableComputation_aux_clip,Int.cast_add,Int.cast_sum]
  split <;> simp

private theorem tableComputation_aux_potRead {D : ∀ i, Graph (v i) (arcs (A i))}
    {o : ∀ i, Fin (v i)} {φ : ∀ i, Vec ℤ (v i)}
    (n : SP E (fun i ↦ .idx (v i))) (ho : SP E (fun i ↦ .idx (o i).val))
    (g : SP E (fun i ↦ tableComputation_aux_ends (D i)))
    (h : SP E (fun i ↦ potentialOutput (A i).D.I.L.e (o i) (φ i) (X i)))
    (hv : ∀ i, PotentialEquations (network (A i) (D i) (o i) (rad (A i))) (o i) (φ i)
      (X i).x (X i).q) :
    SP E (fun i ↦ flowOutput (A i).D.I.L.e (X i)) := by
  have hp := restoreAnchor (x := φ) n ho h.fst (fun i ↦ (hv i).1)
  refine Run.both (P := fun _ _ ↦ True) (g.fst.len.vector ?_) h.snd
  intro _ l hj
  have t := (g.fst.pull l).get (i := fun i ↦ i.2) hj
  have b := (g.snd.pull l).get (i := fun i ↦ i.2) hj
  refine (((hp.pull l).entry b).subQ ((hp.pull l).entry t)).congr fun i ↦ ?_
  rw [(hv i.1).2.1]
  simp [tableComputation_aux_problem]

end

private def tableComputation_aux_index (j) (r : Fin (menus a j).table.size) :
    Option (Fin (a.D.C j).size) :=
  if hj : a.D.S.tree.parent j = a.D.u then
    some (Fin.cast (by simp [tableComputation_aux_menus,hj]) r) else none

private theorem tableComputation_aux_index_eq (j) (r : Fin (menus a j).table.size)
    (hj : a.D.S.tree.parent j = a.D.u) :
    ∃ i, tableComputation_aux_index a j r = some i ∧
      (a.D.C j).row i = (menus a j).table.row r := by
  unfold tableComputation_aux_index
  rw [dite_eq_left hj]
  refine ⟨_,rfl,?_⟩
  let y : tableComputation_aux_Menu a.D.I.L.G := ⟨a.D.C j,a.D.a j,(a.D.valid j hj).2⟩
  have hh (T : tableComputation_aux_Menu a.D.I.L.G) (e : T = y)
      (u : Fin T.table.size) (h : T.table.size = (a.D.C j).size) :
      (a.D.C j).row (Fin.cast h u) = T.table.row u := by
    subst T
    rfl
  exact hh _ (show menus a j = y from dite_eq_left hj) r _

private def tableComputation_aux_opt (X : Choice a.D) :=
  LocalOK a X ∧ ∀ Y, LocalOK a Y → score a X ≤ score a Y

local notation "Opt" => tableComputation_aux_opt

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {X : ∀ i, Choice (A i).D}
  {j : ∀ i, Fin (A i).D.k}
  {r : ∀ i, Fin (menus (A i) (j i)).table.size}

private theorem tableComputation_aux_searchRow
    (p : SP E (fun i ↦ tape (A i) (j i)))
    (t : SP E (fun i ↦ .integerVector ((X i).q (j i))))
    (g : SP E (fun i ↦ .groupIndex (A i).D.I.L.e ((X i).h (j i))))
    (h : ∀ i, (menus (A i) (j i)).table.row (r i) =
      ⟨(X i).q (j i),(X i).h (j i),(X i).c (j i)⟩) :
    SP E (fun i ↦ .idx (r i).val) := by
  let R := fun i l ↦ ((menus (A i) (j i)).table.row l).q = (X i).q (j i) ∧
    ((menus (A i) (j i)).table.row l).h = (X i).h (j i)
  have ex (i) : ∃ l, R i l := ⟨r i,by simp [R,h]⟩
  refine (p.fst.len.selectIndex (R := R) ex ?_).congr fun i ↦ ?_
  · intro _ l hk
    have key := (p.fst.pull l).get (i := fun u ↦ u.2) hk
    exact (key.fst.heightsEq (t.pull l)).conj (key.snd.elementEq (g.pull l))
  have e : pick (ex i) = r i := by
    apply (menus (A i) (j i)).table.distinct
    simp only [h]
    exact Prod.ext (pick_spec (ex i)).1 (pick_spec (ex i)).2
  rw [e]

private theorem tableComputation_aux_indexCode
    (test : SP E (fun i ↦ .bit (decide ((A i).D.S.tree.parent (j i) = (A i).D.u))))
    (h : SP E (fun i ↦ .idx (r i).val)) :
    SP E (fun i ↦ .occurrence (tableComputation_aux_index (A i) (j i) (r i))) := by
  refine (test.ite ((Run.yes E).both h) ((Run.no E).both (.zero E))).congr fun i ↦ ?_
  unfold tableComputation_aux_index
  split <;> rfl

private theorem tableComputation_aux_noneCode (h : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ tableComputation_aux_reply (A i).D (tableComputation_aux_none (A i).D)) := by
  have p := (tableComputation_aux_nodeCode h).snd
  exact (Run.no E).both ((Run.zeroQ E).both (p.fst.len.zeroHeights.both
    (p.snd.snd.len.vec fun D _ _ ↦ (Run.no D).both (.zero D))))

private theorem tableComputation_aux_resultCode
    (q : SP E (fun i ↦ raw (A i)))
    (h : SP E (fun i ↦ flowOutput (A i).D.I.L.e (X i))) (ho : ∀ i, Opt (A i) (X i)) :
    ∃ R : ∀ i, Reply (A i).D,
      SP E (fun i ↦ tableComputation_aux_reply (A i).D (R i)) ∧
        ∀ i, tableComputation_aux_ok (A i).D (A i).q (A i).h (R i) := by
  have he (i j) := ((tableComputation_aux_base_iff _ _).mp (ho i).1).1.2.1 j
  unfold Table.offers at he
  choose r hr using he
  let idx := fun i j ↦ tableComputation_aux_index (A i) j (r i j)
  refine ⟨fun i ↦ ⟨true,score (A i) (X i),(X i).x,idx i⟩,?_,?_⟩
  · have p := tableComputation_aux_menusCode q
    have sel : SP E (fun i ↦ .vec (A i).D.k fun j ↦ .idx (r i j).val) := by
      refine p.len.vec fun B l hj ↦ ?_
      exact tableComputation_aux_searchRow (Ω := Steps (fun i ↦ (A i).D.k)) (A := fun i ↦ A i.1) (j := fun i ↦ i.2)
        (X := fun i ↦ X i.1) ((p.pull l).get (i := fun i ↦ i.2) hj)
        ((h.snd.fst.pull l).get (i := fun i ↦ i.2) hj) ((h.snd.snd.pull l).get (i := fun i ↦ i.2) hj)
        (fun i ↦ hr i.1 i.2)
    have cost : SP E (fun i ↦ .rat (∑ j, (X i).c j)) := by
      refine p.len.sumQ fun B l hj ↦ ?_
      have val := ((p.pull l).get (i := fun i ↦ i.2) hj).snd.fractionValues
      exact (val.entry (j := fun i ↦ r i.1 i.2)
        ((sel.pull l).get (i := fun i ↦ i.2) hj)).congr fun i ↦ by
          rw [(menus _ _).equal,hr]
    have localCost : SP E (fun i ↦ .rat (evaluate (A i).D.I.c.val
        (vecOrig (A i) (X i).x))) := by
      refine ((tableComputation_aux_priceCode q).fractionValues.dot h.fst).congr fun i ↦ ?_
      have e := tableComputation_aux_cost_eq (A i)
        (⟨fun _ ↦ 0, fun _ ↦ 0⟩ : Graph 1 (arcs (A i))) 0 0 (X i)
      exact congrArg Value.rat ((evaluate_eq_dot _ _).symm.trans (add_right_cancel e))
    refine (Run.yes E).both ((localCost.addQ cost).both (h.fst.both (p.len.vec ?_)))
    intro B l hj
    have edge := (q.fst.snd.fst.fst.snd.pull l).get (i := fun i ↦ i.2) hj
    exact tableComputation_aux_indexCode (Ω := Steps (fun i ↦ (A i).D.k)) (A := fun i ↦ A i.1) (j := fun i ↦ i.2)
      (r := fun i ↦ r i.1 i.2) (edge.fst.eqFin (q.fst.snd.snd.fst.pull l))
        ((sel.pull l).get (i := fun i ↦ i.2) hj)
  intro i
  refine tableComputation_aux_present _ _ _ (A i).ok.1 _ (ho i).1 (ho i).2 (idx i) ?_
  intro j hj
  obtain ⟨z,hz,eq⟩ := tableComputation_aux_index_eq _ _ (r i j) hj
  exact ⟨z,hz,eq.trans (hr i j)⟩

end

local notation "Solved" => tableComputation_aux_solved
local notation "flowNet" => tableComputation_aux_flowProblem
local notation "potNet" => tableComputation_aux_potProblem
private def tableComputation_aux_tail : Value → Value
  | .pair _ y => y
  | _ => .bit false

section
variable {Ω : Type 1} {B : Scale Ω} {s z : Ω → Value} {A : Ω → Trial}

private theorem tableComputation_aux_finish
    (p : Prog B s (fun i ↦ raw (A i))) (t : Prog B s z)
    (tag : ∀ i, z i = .pair (.bit (decide (z i ≠ noResult))) (tableComputation_aux_tail (z i)))
    (no : ∀ i, z i = noResult → ∀ Y, ¬ LocalOK (A i) Y)
    (X : ∀ i : {j // z j ≠ noResult}, Choice (A i.val).D)
    (opt : ∀ i, Opt (A i.val) (X i))
    (read : ∀ D : Env {j // z j ≠ noResult}, SP D (fun i ↦ raw (A i.val)) →
      SP D (fun i ↦ tableComputation_aux_tail (z i.val)) →
        SP D (fun i ↦ flowOutput (A i.val).D.I.L.e (X i))) :
    Solved B s (fun i ↦ (A i).1) := by
  let y := fun i ↦ Value.pair (raw (A i)) (z i)
  let E := make (fun i ↦ (y i).words) y Small.base
  have e : Act E y := Act.arg _ rfl
  have h : SP E y := Run.arg _
  have h' := h.snd.congr tag
  let C := fun i ↦ z i ≠ noResult
  let f := E.on_lift C
  obtain ⟨R,hr,ok⟩ := tableComputation_aux_resultCode (Ω := Subtype C) (A := fun i ↦ A i.val)
    (X := X) (h.fst.pull f) (read _ (h.fst.pull f) (h'.snd.pull f)) opt
  let r := fun i ↦ if hi : z i ≠ noResult then R ⟨i,hi⟩ else tableComputation_aux_none (A i).D
  refine ⟨r,(p.pair t).after (Act.begin (fun _ ↦ rfl) e e.fst.fst.fst.snd.snd.snd.snd.snd
    (fun i ↦ (A i).D.H.1) ?_),?_⟩
  · apply h'.fst.branch
    · exact hr.congr fun i ↦ by unfold r; rw [dite_eq_left (show z i.val ≠ noResult from i.2)]
    exact (tableComputation_aux_noneCode (h.fst.pull (E.on_lift fun i ↦ ¬ C i))).congr
      fun i ↦ by unfold r; rw [dite_eq_right (show ¬ z i.val ≠ noResult from i.2)]
  intro i
  unfold r
  split
  next hi => exact ok ⟨i,hi⟩
  next hi => exact tableComputation_aux_absent _ _ _ fun _ ↦ no i (not_not.mp hi)

variable {K : tableComputation_aux_Group → ℕ} (calls : tableComputation_aux_graphCalls K)
  (p : Prog B s (fun i ↦ raw (A i))) (hm : ∀ i, B.m i = (A i).D.I.L.m)
  (hc : Bound B.m B.t (fun i ↦ K (A i).F)) {v : Ω → ℕ}
  (D : ∀ i, Graph (v i) (arcs (A i)))

include calls p hm hc

private theorem tableComputation_aux_graphic
    (hd : ∀ i, (A i).D.S.display (A i).D.u = .graphic _ (D i)) :
    Solved B s (fun i ↦ (A i).1) := by
  let P := fun i ↦ flowNet (A i) (D i)
  have hv (i) : (P i).Valid := by
    have h := (A i).D.H.2.2.2.1.shape (A i).D.u
    rw [hd i] at h
    exact tableComputation_aux_valid _ _ _ _ (tableComputation_aux_dense_loopless _ h.1)
  have query : Prog B s (fun i ↦ .pair ((P i).input (A i).D.I.L.e)
      (.integerVector (0 : Vec ℤ (arcs (A i)+arcs (A i)+1)))) := by
    refine (p.fst.fst.pair p).process (fun i ↦ (A i).D.H.1) fun E _ h ↦ ?_
    have g : SP E (fun i ↦ .signedGraph (D i)) := by
      have ge : SP E (fun i ↦ .pair (.idx 0) (.signedGraph (D i))) :=
        (tableComputation_aux_nodeCode h).fst.congr fun i ↦ by rw [hd]; rfl
      exact ge.snd
    have n := g.snd.fst.len.add g.snd.fst.len
    have len := n.add (Run.one E)
    exact (tableComputation_aux_netCode (D := fun i ↦ denseG (D i))
      (o := fun _ ↦ Fin.last _) (r := fun _ ↦ 0) h len (tableComputation_aux_flowEnds g)
      n ((Run.zeroQ E).congr fun _ ↦ by simp)).both len.zeroHeights
  obtain ⟨out,run,good⟩ := (calls (A := fun i ↦ (A i).1) P hm hc hv).1 (fun _ ↦ 0) query
  have tag (i) : out i = .pair (.bit (decide (out i ≠ noResult))) (tableComputation_aux_tail (out i)) := by
    rcases good i with ⟨e,_⟩ | ⟨_,e,_⟩ <;> simp [e,noResult,withResult,tableComputation_aux_tail]
  have no (i) (h : out i = noResult) (X) (hx : LocalOK (A i) X) : False := by
    obtain ⟨Y,hy,_⟩ := tableComputation_aux_flow_back _ (hd i) X hx
    rcases good i with ⟨_,hn⟩ | ⟨_,e,_⟩
    · exact hn Y hy
    simp [h,noResult,withResult] at e
  have yes (i : {i // out i ≠ noResult}) :
      ∃ X, out i.1 = withResult (flowOutput (A i.1).D.I.L.e X) ∧
        Opt (A i.1) (restore (A i.1) X) := by
    rcases good i.1 with ⟨h,_⟩ | ⟨X,e,h,le⟩
    · exact (i.2 h).elim
    obtain ⟨ok,cost⟩ := tableComputation_aux_flow_convert _ (hd i.1) X h
    refine ⟨X,e,ok,fun Y hy ↦ ?_⟩
    obtain ⟨Z,hz,eq⟩ := tableComputation_aux_flow_back _ (hd i.1) Y hy
    exact cost.le.trans ((le Z hz).trans_eq eq)
  choose X hx using yes
  refine tableComputation_aux_finish p run tag no (fun i ↦ restore (A i.val) (X i))
    (fun i ↦ (hx i).2) ?_
  intro _ q w
  exact tableComputation_aux_flowRead q (w.congr fun i ↦ by rw [(hx i).1]; rfl)

private theorem tableComputation_aux_cographic
    (hd : ∀ i, (A i).D.S.display (A i).D.u = .cographic _ (D i)) :
    Solved B s (fun i ↦ (A i).1) := by
  have shape (i) : StrictShape (slots (A i)) (.cographic _ (D i)) :=
    hd i ▸ (A i).D.H.2.2.2.1.shape (A i).D.u
  have conn (i) : ArcEndpoints.Connected (D i) := (shape i).1
  let o := fun i ↦ (⟨0,(tableComputation_aux_vert (D i) (conn i)).1⟩ : Fin (v i))
  let P := fun i ↦ potNet (A i) (D i) (o i)
  have hv (i) : (P i).Valid := tableComputation_aux_valid _ _ _ _ (shape i).2.1
  have graph {Δ : Type 1} {π : Δ → Ω} {E : Env Δ} (h : SP E (fun i ↦ raw (A (π i)))) :
      SP E (fun i ↦ .idx (v (π i))) ∧ SP E (fun i ↦ tableComputation_aux_ends (D (π i))) := by
    have ge : SP E (fun i ↦ .pair (.idx 1) (.signedGraph (D (π i)))) :=
      (tableComputation_aux_nodeCode h).fst.congr fun i ↦ by rw [hd]; rfl
    exact tableComputation_aux_potEnds ge.snd fun i ↦ conn (π i)
  have query : Prog B s (fun i ↦ .pair ((P i).input (A i).D.I.L.e) (.idx (o i).val)) := by
    refine (p.fst.fst.pair p).process (fun i ↦ (A i).D.H.1) fun E _ h ↦ ?_
    obtain ⟨n,g⟩ := graph (π := id) h
    have r := ((Run.labellingGroup h.fst.fst.fst).snd.len.sub (Run.one E)).castQ
    exact (tableComputation_aux_netCode (D := D) (o := o) (r := fun i ↦ rad (A i)) h n g
      (Run.zero E) (r.congr fun _ ↦ by simp [tableComputation_aux_r])).both (Run.zero E)
  obtain ⟨out,run,good⟩ := (calls (A := fun i ↦ (A i).1) P hm hc hv).2 o conn query
  have tag (i) : out i = .pair (.bit (decide (out i ≠ noResult))) (tableComputation_aux_tail (out i)) := by
    rcases good i with ⟨e,_⟩ | ⟨_,_,e,_⟩ <;> simp [e,noResult,withResult,tableComputation_aux_tail]
  have no (i) (h : out i = noResult) (X) (hx : LocalOK (A i) X) : False := by
    obtain ⟨φ,Y,hy,_⟩ := tableComputation_aux_pot_back _ (o i) (hd i) X hx
    rcases good i with ⟨_,hn⟩ | ⟨_,_,e,_⟩
    · exact hn φ Y ⟨trivial,hy⟩
    simp [h,noResult,withResult] at e
  have yes (i : {i // out i ≠ noResult}) :
      ∃ φ X, out i.1 = withResult (potentialOutput (A i.1).D.I.L.e (o i.1) φ X) ∧
        PotentialEquations (P i.1) (o i.1) φ X.x X.q ∧ Opt (A i.1) X := by
    rcases good i.1 with ⟨h,_⟩ | ⟨φ,X,e,⟨_,h⟩,le⟩
    · exact (i.2 h).elim
    refine ⟨φ,X,e,h.1.1,tableComputation_aux_pot_convert _ _ (hd i.1) X φ h,fun Y hy ↦ ?_⟩
    obtain ⟨ψ,Z,hz,eq⟩ := tableComputation_aux_pot_back _ (o i.1) (hd i.1) Y hy
    exact (tableComputation_aux_cost_eq ..).symm.le.trans ((le ψ Z ⟨trivial,hz⟩).trans_eq eq)
  choose φ X hx using yes
  refine tableComputation_aux_finish p run tag no X (fun i ↦ (hx i).2.2) ?_
  intro E q w
  obtain ⟨n,g⟩ := graph (π := Subtype.val) q
  exact tableComputation_aux_potRead (A := fun i ↦ A i.1) (φ := φ) (o := fun i ↦ o i.1)
    n (.zero E) g (w.congr fun i ↦ by rw [(hx i).1]; rfl) fun i ↦ (hx i).2.1

end

/-! ### Bounded rank

The first scan treats the original columns with a zero interval at
every marker. The second scan adds one table at a time. A state stores
the original vector and the selected rows, with zero entries at the
remaining positions. Compare the full matrix readings. A row basis of
size at most five suffices to bound their number. -/

open IP.Representatives

private def tableComputation_aux_window : Window (arcs a) :=
  ⟨boundAt a a.D.I.sys.lower 0,boundAt a a.D.I.sys.upper 0⟩

private abbrev tableComputation_aux_labels : Labelling.{0} (arcs a) :=
  ⟨a.D.I.L.m,a.D.I.L.G,a.D.I.L.add,a.D.I.L.e,loadAt a a.D.I.L.γ 0,a.D.I.L.r⟩

private abbrev tableComputation_aux_widthBound := (a.D.I.L.m-1) + (a.D.I.L.m-1)

local notation "box" => tableComputation_aux_window
local notation "lab" => tableComputation_aux_labels
local notation "spanBox" => tableComputation_aux_widthBound

private theorem tableComputation_aux_windowBounds (i : Fin (arcs a)) :
    -rad a ≤ (box a).lo i ∧ (box a).hi i ≤ rad a := by
  have he : Fintype.card a.D.I.L.G = a.D.I.L.m :=
    (Fintype.card_congr a.D.I.L.e).symm.trans (Fintype.card_fin _)
  simp only [tableComputation_aux_window,tableComputation_aux_bound,tableComputation_aux_load]
  cases names a i with
  | none => simp [tableComputation_aux_r]
  | some j =>
    obtain ⟨l,u,h₁,h₂,hl,_,_,hu⟩ := a.D.H.2.1.2.2 j
    change a.D.I.sys.lower j = _ at h₁
    change a.D.I.sys.upper j = _ at h₂
    simp only [IP.Instance.radius,he] at hl hu
    simpa [h₁,h₂] using And.intro hl hu

private theorem tableComputation_aux_short : (box a).Short (spanBox a) := by
  intro i
  have h := tableComputation_aux_windowBounds a i
  unfold tableComputation_aux_widthBound
  unfold tableComputation_aux_r at h
  omega

private theorem tableComputation_aux_box_iff (x) :
    (box a).Contains x ↔ Within a.D.I.sys.lower a.D.I.sys.upper (vecOrig a x) ∧
      ∀ i, names a i = none → x i = 0 := by
  have he := tableComputation_aux_bounds a 0 x
  rw [neg_zero] at he
  rw [Window.Contains,forall_and]
  refine he.trans (and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
  omega

private abbrev tableComputation_aux_State :=
  Vec ℤ (arcs a) × (Fin a.D.k → Entry a.D.I.L.G)

local notation "StateAt" => tableComputation_aux_State

private def tableComputation_aux_emptyRow (G : Type) [AddCommGroup G] : Entry G := ⟨0,0,0⟩

private def tableComputation_aux_init (x : Vec ℤ (arcs a)) : StateAt a :=
  (x,fun _ ↦ tableComputation_aux_emptyRow _)

private def tableComputation_aux_assign (x : StateAt a) : Choice a.D :=
  ⟨x.1,fun i ↦ (x.2 i).q,fun i ↦ (x.2 i).h,fun i ↦ (x.2 i).c⟩

private def tableComputation_aux_partial (s : List (Fin a.D.k)) (x : StateAt a) : Prop :=
  (box a).Contains x.1 ∧ ∀ j, if j ∈ s then ∃ r, (menus a j).table.row r = x.2 j
    else x.2 j = tableComputation_aux_emptyRow _

private def tableComputation_aux_set (x : StateAt a) (j : Fin a.D.k) (w : Entry a.D.I.L.G) :
    StateAt a := (x.1,fun l ↦ if l = j then w else x.2 l)

private def tableComputation_aux_vector (x : StateAt a) : Vec ℤ (arcs a) :=
  x.1 + ∑ j, liftQ (slots a j) (x.2 j).q

private def tableComputation_aux_reading {p : ℕ} (M : Mat ℤ p (arcs a)) (x : StateAt a) :=
  (M *ᵥ tableComputation_aux_vector a x,
    evaluate (lab a).γ x.1 + ∑ j, (x.2 j).h)

private def tableComputation_aux_price (x : StateAt a) :=
  evaluate (tableComputation_aux_prices a).val x.1 + ∑ j, (x.2 j).c

local notation "startX" => tableComputation_aux_init
local notation "asX" => tableComputation_aux_assign
local notation "Partial" => tableComputation_aux_partial
local notation "putX" => tableComputation_aux_set
local notation "vecX" => tableComputation_aux_vector
local notation "keyX" => tableComputation_aux_reading
local notation "costX" => tableComputation_aux_price
local notation "emptyRow" => tableComputation_aux_emptyRow

private theorem tableComputation_aux_liftZero {e} (s : Slot e) : liftQ s 0 = 0 := by
  cases s <;> ext i <;> simp [tableComputation_aux_addend,Pi.single_apply]

private def tableComputation_aux_list (j) := List.ofFn (menus a j).table.row

private def tableComputation_aux_expand (j : Fin a.D.k) (l : List (StateAt a)) :=
  (l ×ˢ tableComputation_aux_list a j).map fun x ↦ putX a x.1 j x.2

private theorem tableComputation_aux_expand_iff (j l y) :
    y ∈ tableComputation_aux_expand a j l ↔
      ∃ x ∈ l, ∃ r, putX a x j ((menus a j).table.row r) = y := by
  simp [tableComputation_aux_expand,tableComputation_aux_list,List.mem_product]

variable {p : ℕ} (M : Mat ℤ p (arcs a))

private def tableComputation_aux_layer : List (Fin a.D.k) → List (StateAt a)
  | [] => ((box a).table (spanBox a) (Window.effect M (lab a).γ)
      (tableComputation_aux_prices a).val).map (startX a)
  | j :: s => compact (keyX a M) (costX a)
      (tableComputation_aux_expand a j (tableComputation_aux_layer s))

local notation "layer" => tableComputation_aux_layer

private theorem tableComputation_aux_new {x : StateAt a} {s j}
    (hx : Partial a s x) (hj : j ∉ s) (w : Entry a.D.I.L.G) :
    keyX a M (putX a x j w) = keyX a M x + (M *ᵥ liftQ (slots a j) w.q,w.h) ∧
    costX a (putX a x j w) = costX a x + w.c := by
  have he : x.2 j = emptyRow _ := by simpa [hj] using hx.2 j
  have changeSum {G : Type} [AddCommGroup G]
      (f : Fin a.D.k → Entry a.D.I.L.G → G) (h0 : f j (emptyRow _) = 0) :
      ∑ i, f i ((putX a x j w).2 i) = (∑ i, f i (x.2 i)) + f j w := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ (fun i ↦ f i (x.2 i)) (Finset.mem_univ j),he,h0,add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [tableComputation_aux_set,(Finset.mem_erase.mp hi).1]
    simp [tableComputation_aux_set]
  have eq := changeSum (fun i u ↦ liftQ (slots a i) u.q) (tableComputation_aux_liftZero _)
  have eq' := changeSum (fun _ u ↦ u.h) rfl
  have eq'' := changeSum (fun _ u ↦ u.c) rfl
  simp only [tableComputation_aux_reading,tableComputation_aux_vector,tableComputation_aux_price,
    eq,eq',eq'',← add_assoc,mulVec_add]
  exact ⟨rfl,rfl⟩

private theorem tableComputation_aux_partial_put {s j x} (hx : Partial a s x)
    {w} (hw : ∃ r, (menus a j).table.row r = w) : Partial a (j :: s) (putX a x j w) := by
  refine ⟨hx.1,fun i ↦ ?_⟩
  by_cases hi : i = j
  · subst i; simpa [tableComputation_aux_set] using hw
  simpa [tableComputation_aux_set,hi] using hx.2 i

private theorem tableComputation_aux_partial_pop {s j x} (hx : Partial a (j :: s) x)
    (hj : j ∉ s) :
    ∃ y, Partial a s y ∧ ∃ r, putX a y j ((menus a j).table.row r) = x := by
  refine ⟨putX a x j (emptyRow _),⟨hx.1,?_⟩,?_⟩
  · intro i
    by_cases hi : i = j
    · subst i; simp [tableComputation_aux_set,hj]
    simpa [tableComputation_aux_set,hi] using hx.2 i
  obtain ⟨r,hr⟩ : ∃ r, (menus a j).table.row r = x.2 j := by simpa using hx.2 j
  refine ⟨r,Prod.ext rfl (funext fun i ↦ ?_)⟩
  by_cases h : i = j <;> simp [tableComputation_aux_set,h,hr]

private theorem tableComputation_aux_dp (s : List (Fin a.D.k)) (hs : s.Nodup) :
    ((layer a M s).map (keyX a M)).Nodup ∧
      (∀ x ∈ layer a M s, Partial a s x) ∧
      ∀ x, Partial a s x → IP.Representatives.Covers (keyX a M) (costX a) (layer a M s) x := by
  induction s with
  | nil =>
    have ini (x) : keyX a M (startX a x) = Window.effect M (lab a).γ x ∧
        costX a (startX a x) = evaluate (tableComputation_aux_prices a).val x := by
      simp only [tableComputation_aux_reading,tableComputation_aux_vector,tableComputation_aux_price,
        tableComputation_aux_init,tableComputation_aux_emptyRow,tableComputation_aux_liftZero,
        Finset.sum_const_zero,add_zero]
      exact ⟨rfl,trivial⟩
    obtain ⟨hn,hw,hc⟩ := Window.table_correct (Window.effect M (lab a).γ)
      (tableComputation_aux_prices a).val (tableComputation_aux_short a)
    rw [tableComputation_aux_layer]
    refine ⟨?_,?_,?_⟩
    · rw [List.map_map,show keyX a M ∘ startX a = _ from funext fun x ↦ (ini x).1]
      exact hn
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ⟨hw _ hy,by simp [tableComputation_aux_init]⟩
    intro x hx
    have e : x = startX a x.1 := Prod.ext rfl (funext fun j ↦ by simpa [tableComputation_aux_init] using hx.2 j)
    obtain ⟨z,hz,hk,le⟩ := hc x.1 hx.1
    refine ⟨_,List.mem_map_of_mem hz,?_,?_⟩
    · rw [(ini z).1,hk]
      exact ((ini x.1).1.symm.trans (congrArg (keyX a M) e.symm))
    rw [(ini z).2]
    exact le.trans_eq ((ini x.1).2.symm.trans (congrArg (costX a) e.symm))
  | cons j s ih =>
    obtain ⟨fresh,hs⟩ := List.nodup_cons.mp hs
    obtain ⟨_,sound,cover⟩ := ih hs
    rw [tableComputation_aux_layer]
    refine ⟨compact_nodup ..,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,r,rfl⟩ := (tableComputation_aux_expand_iff _ _ _ _).mp
        (compact_sub _ _ _ hx)
      exact tableComputation_aux_partial_put _ (sound y hy) ⟨_,rfl⟩
    intro x hx
    obtain ⟨y,hy,r,rfl⟩ := tableComputation_aux_partial_pop a hx fresh
    obtain ⟨z,hz,hk,le⟩ := cover y hy
    let w := (menus a j).table.row r
    have mem := (tableComputation_aux_expand_iff a j _ (putX a z j w)).mpr ⟨z,hz,r,rfl⟩
    obtain ⟨b,hb,eq,hc⟩ := compact_covers (keyX a M) (costX a) mem
    have l := tableComputation_aux_new a M (sound z hz) fresh w
    have k := tableComputation_aux_new a M hy fresh w
    exact ⟨b,hb,eq.trans (l.1.trans ((congrArg (· + _) hk).trans k.1.symm)),
      hc.trans (l.2.le.trans ((add_le_add_left le _).trans_eq k.2.symm))⟩

private theorem tableComputation_aux_valueBound {s x} (hx : Partial a s x) (i : Fin (arcs a)) :
    |vecX a x i| ≤ (((a.D.k + 1) * (a.D.I.L.m-1) : ℕ) : ℤ) := by
  have elem (j) : |liftQ (slots a j) (x.2 j).q i| ≤ rad a := by
    have hj := hx.2 j
    split at hj
    · obtain ⟨r,hr⟩ := hj
      have ho : (menus a j).table.offers (x.2 j).q (x.2 j).h (x.2 j).c := ⟨r,hr⟩
      have h := tableComputation_aux_traceBounds a ho
      by_cases hi : i ∈ (slots a j).uses
      · have t := tableComputation_aux_at_slot (slots a j) _ (a.D.H.2.2.2.1.distinct _ _)
          h.1 h.2.1 (rad a) (fun l ↦ by have := h.2.2 l; unfold tableComputation_aux_r; omega)
          (liftQ _ _) (fun _ _ ↦ rfl)
        exact abs_le.mpr (t.2 i hi)
      simp [tableComputation_aux_outside _ _ _ hi,tableComputation_aux_r]
    simp [hj,tableComputation_aux_emptyRow,tableComputation_aux_liftZero,tableComputation_aux_r]
  have rawBound : |x.1 i| ≤ rad a := by
    have h := hx.1 i
    have h' := tableComputation_aux_windowBounds a i
    exact abs_le.mpr ⟨h'.1.trans h.1,h.2.trans h'.2⟩
  rw [tableComputation_aux_vector,Pi.add_apply,Finset.sum_apply]
  apply (abs_add_le ..).trans
  refine (add_le_add rawBound ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j _ ↦ elem j)))).trans ?_
  simp [tableComputation_aux_r,add_mul,add_comm]

private abbrev tableComputation_aux_cap :=
  Window.capacity (arcs a) ((a.D.k + 1)*(a.D.I.L.m-1)) 1 5 (Fintype.card a.D.I.L.G)

private theorem tableComputation_aux_rank
    (hd : a.D.S.display a.D.u = .matrix _ M) :
    (overQ M).rank ≤ 5 ∧ ∀ i j, |M i j| ≤ ((1 : ℕ) : ℤ) := by
  have h := a.D.H.2.2.2.1.shape a.D.u
  rw [hd] at h
  exact ⟨h.2.1,fun i j ↦ (sign_iff_abs_le _).mp (h.1.apply i j)⟩

private theorem tableComputation_aux_length (hd : a.D.S.display a.D.u = .matrix _ M)
    (s : List (Fin a.D.k)) (hs : s.Nodup) : (layer a M s).length ≤ tableComputation_aux_cap a := by
  obtain ⟨hr,ha⟩ := tableComputation_aux_rank a M hd
  obtain ⟨hn,hw,_⟩ := tableComputation_aux_dp a M s hs
  let xs := layer a M s
  let S := xs.toFinset.image (fun x ↦ (keyX a M x).1)
  let b := (a.D.k + 1)*(a.D.I.L.m-1)
  have hS : S.card ≤ (2 * (arcs a * (1 * b)) + 1) ^ 5 := by
    apply reading_count (A := M) hr _ 0
    · intro v hv
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨vecX a x,rfl⟩
    intro v hv i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    rw [Pi.zero_apply,sub_zero]
    exact dot_bound (ha i) (tableComputation_aux_valueBound a (hw _ (List.mem_toFinset.mp hx)))
  have hm : (xs.map (keyX a M)).toFinset ⊆ S ×ˢ (Finset.univ : Finset a.D.I.L.G) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩,
      Finset.mem_univ _⟩
  have hh := Finset.card_le_card hm
  rw [List.toFinset_card_of_nodup hn,List.length_map,Finset.card_product,Finset.card_univ] at hh
  exact hh.trans (Nat.mul_le_mul_right _ hS)

private def tableComputation_aux_candidates :=
  (layer a M (List.finRange a.D.k)).filter fun x ↦ decide (keyX a M x = (0,a.h))

private theorem tableComputation_aux_score_eq (x : StateAt a) :
    costX a x = score a (asX a x) :=
  tableComputation_aux_cost_eq a (⟨fun _ ↦ 0,fun _ ↦ 0⟩ : Graph 1 (arcs a)) 0 0 (asX a x)

private theorem tableComputation_aux_clip_eq {x} (h : (box a).Contains x) : clipX a x = x := by
  ext i
  have he := ((tableComputation_aux_box_iff a x).mp h).2 i
  cases e : names a i with
  | none => simp [tableComputation_aux_clip,e,he e]
  | some => simp [tableComputation_aux_clip,e]

private theorem tableComputation_aux_final (hd : a.D.S.display a.D.u = .matrix _ M)
    (x : StateAt a) (hx : Partial a (List.finRange a.D.k) x) :
    keyX a M x = (0,a.h) ↔ LocalOK a (restore a (asX a x)) := by
  let X := asX a x
  have hp := tableComputation_aux_preserve a X (tableComputation_aux_phys a X)
  have ho (j) : (menus a j).table.offers (X.q j) (X.h j) (X.c j) := by
    obtain ⟨r,hr⟩ : ∃ r, (menus a j).table.row r = x.2 j := by simpa using hx.2 j
    exact ⟨r,hr⟩
  have hw := ((tableComputation_aux_box_iff a _).mp hx.1).1
  have hb : BaseOK a X ↔ (keyX a M x).2 = a.h := by
    change BaseOK a X ↔ evaluate (loadAt a a.D.I.L.γ 0) x.1 + ∑ j, (x.2 j).h = a.h
    rw [tableComputation_aux_original]
    exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨hw,ho,h⟩⟩
  have he : (restore a X).x = vecX a x := by
    simp only [X,tableComputation_aux_restore,tableComputation_aux_assign,tableComputation_aux_vector,
      tableComputation_aux_clip_eq a hx.1]
  have hk : Kernel (a.D.S.display a.D.u) (restore a X).x ↔ (keyX a M x).1 = 0 := by
    rw [hd,he]
    change Kernel (.matrix _ M) _ ↔ M *ᵥ _ = _
    simp [Kernel]
  rw [tableComputation_aux_base_iff]
  constructor
  · intro e
    have h := hb.mpr (congrArg Prod.snd e)
    exact ⟨hp.1.mpr h,hk.mpr (congrArg Prod.fst e),(tableComputation_aux_restoreOk a h).1⟩
  rintro ⟨base,hker,_⟩
  exact Prod.ext (hk.mp hker) (hb.mp (hp.1.mp base))

private theorem tableComputation_aux_best (hd : a.D.S.display a.D.u = .matrix _ M)
    (Y : Choice a.D) (hy : LocalOK a Y) :
    ∃ x ∈ tableComputation_aux_candidates a M, costX a x ≤ score a Y := by
  let x : StateAt a := (clipX a Y.x,fun j ↦ ⟨Y.q j,Y.h j,Y.c j⟩)
  obtain ⟨hb,_,_⟩ := (tableComputation_aux_base_iff a _).mp hy
  have phys (i) (hi : (names a i).isSome) : clipX a Y.x i = Y.x i := ite_eq_left hi
  have hp := tableComputation_aux_preserve a Y phys
  have hx : Partial a (List.finRange a.D.k) x := by
    refine ⟨(tableComputation_aux_box_iff _ _).mpr ⟨(hp.1.mpr hb).1,?_⟩,?_⟩
    · intro i hi
      simp [x,tableComputation_aux_clip,hi]
    intro j
    rw [ite_eq_left (List.mem_finRange j)]
    exact hb.2.1 j
  have eq : restore a (asX a x) = restore a Y := by
    have he : clipX a (clipX a Y.x) = clipX a Y.x :=
      tableComputation_aux_clip_eq a hx.1
    simp only [tableComputation_aux_restore,tableComputation_aux_assign,x,he]
  have key := (tableComputation_aux_final a M hd x hx).mpr (by
    rw [eq]; exact (tableComputation_aux_move a hy).1)
  obtain ⟨z,hz,hk,le⟩ := (tableComputation_aux_dp a M _ (List.nodup_finRange _)).2.2 x hx
  exact ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true (hk.trans key)⟩,
    le.trans_eq ((tableComputation_aux_score_eq a x).trans hp.2)⟩

private theorem tableComputation_aux_optimal (hd : a.D.S.display a.D.u = .matrix _ M)
    {x} (hx : x ∈ tableComputation_aux_candidates a M) : Opt a (restore a (asX a x)) := by
  obtain ⟨hn,hw,_⟩ := tableComputation_aux_dp a M _ (List.nodup_finRange _)
  obtain ⟨mem,e⟩ := List.mem_filter.mp hx
  have key := of_decide_eq_true e
  refine ⟨(tableComputation_aux_final a M hd _ (hw _ mem)).mp key,fun Y hy ↦ ?_⟩
  obtain ⟨z,hz,le⟩ := tableComputation_aux_best a M hd _ hy
  obtain ⟨hz,hk⟩ := List.mem_filter.mp hz
  have he : x = z := List.inj_on_of_nodup_map hn mem hz (key.trans (of_decide_eq_true hk).symm)
  rw [← he] at le
  exact (tableComputation_aux_preserve a _ (tableComputation_aux_phys a (asX a x))).2.le.trans
    ((tableComputation_aux_score_eq a x).symm.le.trans le)

private def tableComputation_aux_entry (x : Entry a.D.I.L.G) :=
  Value.pair (.integerVector x.q) (.pair (.groupIndex a.D.I.L.e x.h) (.rat x.c))

private def tableComputation_aux_state (x : StateAt a) :=
  Value.pair (.integerVector x.1) (.vec a.D.k fun j ↦ tableComputation_aux_entry a (x.2 j))

private def tableComputation_aux_rows (j) :=
  Value.list (tableComputation_aux_entry a) (tableComputation_aux_list a j)

private def tableComputation_aux_supply :=
  Value.pair (tableComputation_aux_entry a (emptyRow _)) (.vec a.D.k (tableComputation_aux_rows a))

private def tableComputation_aux_stateWords :=
  (arcs a + arcs a + 1) + (a.D.k*(tableComputation_aux_supply a).words + a.D.k + 1) + 1

local notation "item" => tableComputation_aux_entry
local notation "stateX" => tableComputation_aux_state
local notation "items" => tableComputation_aux_rows
local notation "supply" => tableComputation_aux_supply
local notation "stateWords" => tableComputation_aux_stateWords

private theorem tableComputation_aux_stateBound {s x} (hx : Partial a s x) :
    (stateX a x).words ≤ stateWords a ∧
    (stateX a x).width ≤ max (Value.window (box a)).width (supply a).width := by
  have hb (j) : (item a (x.2 j)).words ≤ (supply a).words ∧
      (item a (x.2 j)).width ≤ (supply a).width := by
    have he := hx.2 j
    split at he
    · obtain ⟨r,hr⟩ := he
      have hm : x.2 j ∈ tableComputation_aux_list a j := List.mem_ofFn.mpr ⟨r,hr⟩
      have h : (item a (x.2 j)).words ≤ (items a j).words ∧
          (item a (x.2 j)).width ≤ (items a j).width := Value.list_mem hm
      have hw := Finset.single_le_sum (f := fun l ↦ (items a l).words)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      simp only [tableComputation_aux_supply,Value.words,Value.width]
      exact ⟨by omega,h.2.trans ((Finset.le_sup (f := fun l ↦ (items a l).width)
        (Finset.mem_univ j)).trans (le_max_right ..))⟩
    rw [he]
    exact ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),le_max_left ..⟩
  constructor
  · have h : (∑ j, (item a (x.2 j)).words) ≤ a.D.k * (supply a).words := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ (hb j).1)
    simp only [tableComputation_aux_state,tableComputation_aux_stateWords,Value.words,
      Value.integerVector,Value.rats_words]
    omega
  have hy : (box a).Partial (List.finRange _) x.1 := Window.partial_all.mpr hx.1
  exact max_le_max hy.width (Finset.sup_le fun j _ ↦ (hb j).2)

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {n : Ω → ℕ} {N : ∀ i, Mat ℤ (n i) (arcs (A i))}
  {x : ∀ i, StateAt (A i)}

private theorem tableComputation_aux_windowCode (q : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ .window (box (A i))) := by
  have data := q.fst.fst.snd.snd.snd
  have z : SP E (fun _ ↦ .rat ((0 : ℤ) : ℚ)) := (Run.zeroQ E).congr fun _ ↦ by simp
  exact (tableComputation_aux_endCode q data.fst z).both
    (tableComputation_aux_endCode q data.snd.fst z)

private theorem tableComputation_aux_labCode (q : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ (lab (A i)).input) :=
  q.fst.fst.fst.fst.both ((tableComputation_aux_gainCode q).both q.fst.fst.fst.snd.snd)

private theorem tableComputation_aux_supplyCode (q : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ supply (A i)) := by
  have m := tableComputation_aux_menusCode q
  have g := Run.labellingGroup q.fst.fst.fst
  refine ((Run.const E 3).zeroHeights.both (g.fst.both (.zeroQ E))).both (m.len.vec ?_)
  intro F l hj
  have p := (m.pull l).get (i := fun i ↦ i.2) hj
  have rows := p.fst.len.vec (x := fun i r ↦ item (A i.1) ((menus (A i.1) i.2).table.row r))
    (fun _ w hr ↦ by
      have t := (p.fst.pull w).get (i := fun i ↦ i.2) hr
      exact t.fst.both (t.snd.both (((p.snd.fractionValues.pull w).entry hr).congr fun i ↦
        by rw [(menus _ _).equal])))
  exact rows.congr fun i ↦ by
    rw [tableComputation_aux_rows,tableComputation_aux_list,Value.list_fn]

private theorem tableComputation_aux_store (q : SP E (fun i ↦ raw (A i)))
    (hs : ∀ i, E.oracle i = silent)
    (hd : ∀ i, (A i).D.S.display (A i).D.u = .matrix _ (N i)) :
    Storage E (fun i ↦ (List.finRange (A i).D.k).length)
      (fun i t ↦ .list (stateX (A i)) (layer (A i) (N i)
        ((List.finRange (A i).D.k).drop ((List.finRange (A i).D.k).length-t)))) (fun _ _ _ ↦ True) := by
  have hw := tableComputation_aux_windowCode q
  have hu := tableComputation_aux_supplyCode q
  have n := hw.fst.len.idx_time
  have k := hu.snd.len.idx_time
  have m := (Run.labellingGroup q.fst.fst.fst).snd.len.idx_time
  have sz : Time E.N (fun i ↦ stateWords (A i)) :=
    (((n.add n).add (.const 1)).add (((k.mul hu.words).add k).add (.const 1))).add (.const 1)
  have cap : Time E.N (fun i ↦ tableComputation_aux_cap (A i)) :=
    ((((Small.const 2).mul (n.mul ((Small.const 1).mul ((k.add (.const 1)).mul
      (m.mono fun i ↦ Nat.sub_le _ 1))))).add (.const 1)).pow 5).mul
        (m.mono fun i ↦ by rw [← Fintype.card_congr (A i).D.I.L.e,Fintype.card_fin])
  let s := fun i t ↦ (List.finRange (A i).D.k).drop ((List.finRange (A i).D.k).length-t)
  have nd (i t) : (s i t).Nodup := (List.nodup_finRange _).drop
  have bd i t x (h : x ∈ layer (A i) (N i) (s i t)) :=
    tableComputation_aux_stateBound (A i) ((tableComputation_aux_dp _ _ _ (nd i t)).2.1 x h)
  constructor
  · refine ((((cap.mul sz).add cap).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have h := tableComputation_aux_length _ _ (hd i.1) _ (nd i.1 i.2.val)
    refine (Value.list_words (w := stateWords (A i.1)) (fun x hx ↦ (bd _ _ x hx).1)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ h) h) _
  refine ((((hw.both hu).integer hs).width.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono
    fun i ↦ Value.list_width fun x hx ↦ (bd i.1 i.2.val x hx).2

end

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {n : Ω → ℕ} {N : ∀ i, Mat ℤ (n i) (arcs (A i))}
  {x : ∀ i, StateAt (A i)}

private theorem tableComputation_aux_asCode (h : SP E (fun i ↦ stateX (A i) (x i))) :
    SP E (fun i ↦ flowOutput (A i).D.I.L.e (asX (A i) (x i))) :=
  h.fst.both ((h.snd.len.vec fun _ l hj ↦ ((h.snd.pull l).get (i := fun i ↦ i.2) hj).fst).both
    (h.snd.len.vec fun _ l hj ↦ ((h.snd.pull l).get (i := fun i ↦ i.2) hj).snd.fst))

private theorem tableComputation_aux_vecCode (q : SP E (fun i ↦ raw (A i)))
    (h : SP E (fun i ↦ stateX (A i) (x i))) :
    SP E (fun i ↦ .heights (vecX (A i) (x i))) := by
  have s := (tableComputation_aux_nodeCode q).snd.snd.snd
  refine h.fst.len.vector fun B l hi ↦ ?_
  have r := (s.len.pull l).sumQ
    (x := fun i j ↦ (liftQ (slots (A i.1) j) ((x i.1).2 j).q i.2 : ℚ))
    (fun _ w hj ↦ tableComputation_aux_liftCode (hj := hi.pull w)
      ((s.pull (w.trans l)).get (i := fun i ↦ i.2) hj)
      ((h.snd.pull (w.trans l)).get (i := fun i ↦ i.2) hj).fst)
  exact (((h.fst.pull l).entry hi).addQ r).congr fun _ ↦ by
    simp [tableComputation_aux_vector,Finset.sum_apply]

private theorem tableComputation_aux_costCode (q : SP E (fun i ↦ raw (A i)))
    (h : SP E (fun i ↦ stateX (A i) (x i))) :
    SP E (fun i ↦ .rat (costX (A i) (x i))) := by
  have cost := (tableComputation_aux_priceCode q).fractionValues
  have b := h.snd.len.sumQ (x := fun i j ↦ ((x i).2 j).c)
    (fun _ l hj ↦ ((h.snd.pull l).get (i := fun i ↦ i.2) hj).snd.snd)
  exact ((cost.dot h.fst).addQ b).congr fun _ ↦ by rw [tableComputation_aux_price,evaluate_eq_dot]

private def tableComputation_aux_codeKey (a : Trial) {n : ℕ} (k : Vec ℤ n × a.D.I.L.G) :=
  Value.pair (.heights k.1) (.element a.D.I.L.e k.2)

local notation "codeKey" => tableComputation_aux_codeKey

private theorem tableComputation_aux_keyCode (q : SP E (fun i ↦ raw (A i)))
    (hs : ∀ i, E.oracle i = silent) (m : SP E (fun i ↦ .integerMatrix (N i)))
    (h : SP E (fun i ↦ stateX (A i) (x i))) :
    ISP E (fun i ↦ codeKey (A i) (keyX (A i) (N i) (x i))) := by
  have w := m.matrixVecZ (tableComputation_aux_vecCode q h)
  have g := tableComputation_aux_labCode q
  have t := g.labellingGroup
  have b := t.labelSum (g := fun i j ↦ ((x i).2 j).h) (h.snd.len.vec fun _ l hj ↦
    ((h.snd.pull l).get (i := fun i ↦ i.2) hj).snd.fst) h.snd.len.univ
  refine (g.evaluateZ h.fst hs).share hs fun _ l e ↦ ?_
  exact ((w.pull l).both ((t.pull l).plus e (b.pull l))).integer (l.silent hs)

private theorem tableComputation_aux_sameCode
    {u v : ∀ i, Vec ℤ (n i) × (A i).D.I.L.G}
    (h : SP E (fun i ↦ codeKey (A i) (u i))) (k : SP E (fun i ↦ codeKey (A i) (v i))) :
    SP E (fun i ↦ .bit (decide (u i = v i))) :=
  ((h.fst.heightsEq k.fst).conj (h.snd.elementEq k.snd)).iff fun _ ↦ Prod.ext_iff.symm

private theorem tableComputation_aux_comparison (q : SP E (fun i ↦ raw (A i)))
    (hs : ∀ i, E.oracle i = silent) (m : SP E (fun i ↦ .integerMatrix (N i))) :
    Comparison E (fun i ↦ stateX (A i))
      (fun i x y ↦ decide (keyX (A i) (N i) x = keyX (A i) (N i) y)) := by
  intro Δ B π l x y hx hy
  have a := tableComputation_aux_keyCode (q.pull l) (l.silent hs) (m.pull l) hx
  have b := tableComputation_aux_keyCode (q.pull l) (l.silent hs) (m.pull l) hy
  refine (a.pair b).share (l.silent hs) fun _ k w ↦ ?_
  exact (tableComputation_aux_sameCode w.fst w.snd).integer ((k.trans l).silent hs)

private theorem tableComputation_aux_cheaper (q : SP E (fun i ↦ raw (A i)))
    (hs : ∀ i, E.oracle i = silent) :
    Comparison E (fun i ↦ stateX (A i))
      (fun i x y ↦ decide (costX (A i) x < costX (A i) y)) := by
  intro Δ B π l x y hx hy
  exact ((tableComputation_aux_costCode (q.pull l) hx).ltQ
    (tableComputation_aux_costCode (q.pull l) hy)).integer (l.silent hs)

private theorem tableComputation_aux_grow {j : ∀ i, Fin (A i).D.k} {xs : ∀ i, List (StateAt (A i))}
    (q : SP E (fun i ↦ raw (A i))) (hj : SP E (fun i ↦ .idx (j i).val))
    (h : SP E (fun i ↦ .list (stateX (A i)) (xs i))) :
    SP E (fun i ↦ .list (stateX (A i)) (tableComputation_aux_expand (A i) (j i) (xs i))) := by
  have w := (tableComputation_aux_supplyCode q).snd.get (i := j) hj
  refine (h.product w).listMap (B := fun i ↦ StateAt (A i)) (d := fun i ↦ stateX (A i))
    (f := fun i v ↦ putX (A i) v.1 (j i) v.2) ?_
  intro _ l t
  refine t.fst.fst.both (t.fst.snd.len.vec ?_)
  intro _ k hi
  have e := hi.eqFin (hj.pull (k.trans l))
  refine (e.ite (t.snd.pull k) ((t.fst.snd.pull k).get (i := fun i ↦ i.2) hi)).congr fun i ↦ ?_
  simp only [tableComputation_aux_set]
  split <;> rfl

private theorem tableComputation_aux_layers (q : SP E (fun i ↦ raw (A i)))
    (hs : ∀ i, E.oracle i = silent) (m : SP E (fun i ↦ .integerMatrix (N i)))
    (hd : ∀ i, (A i).D.S.display (A i).D.u = .matrix _ (N i)) :
    ISP E (fun i ↦ .list (stateX (A i)) (layer (A i) (N i) (List.finRange (A i).D.k))) := by
  have supplyCode := tableComputation_aux_supplyCode q
  have r := (Run.labellingGroup q.fst.fst.fst).snd.len.sub (Run.one E)
  have data := ISP.windowTable hs (tableComputation_aux_labCode q) m
    (tableComputation_aux_windowCode q) (r.add r) (tableComputation_aux_priceCode q)
    (Small.const 1) (fun i ↦ (tableComputation_aux_rank _ _ (hd i)).1)
    (fun i ↦ (tableComputation_aux_rank _ _ (hd i)).2) (fun _ ↦ tableComputation_aux_short _)
  have hk := tableComputation_aux_comparison q hs m
  have hc := tableComputation_aux_cheaper q hs
  let g := fun i s ↦ Value.list (stateX (A i)) (layer (A i) (N i) s)
  refine data.share hs fun D l t ↦ ?_
  have hv := l.silent hs
  have init : SP D (fun i ↦ g i []) := by
    simp only [g,tableComputation_aux_layer]
    refine t.listMap (B := fun i ↦ StateAt (A i)) (d := fun i ↦ stateX (A i))
      (f := fun i ↦ startX (A i)) fun _ k x ↦ ?_
    exact x.both ((supplyCode.snd.len.pull (k.trans l)).vec
      fun _ w _ ↦ supplyCode.fst.pull (w.trans (k.trans l)))
  refine ISP.scan (g := g) (supplyCode.snd.len.finRange.pull l) hv init
    (tableComputation_aux_store (q.pull l) hv hd) ?_
  intro F w j s hj ht
  have z := w.trans l
  exact ISP.compactPoints (z.silent hs) (hk.pull z) (hc.pull z)
    (tableComputation_aux_grow (q.pull z) hj ht)

private theorem tableComputation_aux_filterCode (q : SP E (fun i ↦ raw (A i)))
    (hs : ∀ i, E.oracle i = silent) (m : SP E (fun i ↦ .integerMatrix (N i)))
    (hd : ∀ i, (A i).D.S.display (A i).D.u = .matrix _ (N i)) :
    ISP E (fun i ↦ .list (stateX (A i)) (tableComputation_aux_candidates (A i) (N i))) := by
  have target : SP E (fun i ↦ codeKey (A i) ((0 : Vec ℤ (n i)),(A i).h)) :=
    m.len.zeroHeights.both q.snd.snd
  refine (tableComputation_aux_layers q hs m hd).share hs fun _ l t ↦ ?_
  refine ISP.filter (f := fun i x ↦ decide (keyX (A i) (N i) x = (0,(A i).h))) t (l.silent hs) ?_
  intro _ w x hx
  have z := w.trans l
  refine (tableComputation_aux_keyCode (q.pull z) (z.silent hs) (m.pull z) hx).share
    (z.silent hs) fun _ k a ↦ ?_
  exact (tableComputation_aux_sameCode a (target.pull (k.trans z))).integer ((k.trans z).silent hs)

end

private def tableComputation_aux_first : List (StateAt a) → Value
  | [] => noResult
  | x :: _ => withResult (stateX a x)

private abbrev tableComputation_aux_answer :=
  tableComputation_aux_first a (tableComputation_aux_candidates a M)

local notation "firstX" => tableComputation_aux_first
local notation "answerX" => tableComputation_aux_answer

section
variable {Ω : Type 1} {E : Env Ω} {A : Ω → Trial}
  {n : Ω → ℕ} {N : ∀ i, Mat ℤ (n i) (arcs (A i))}

private theorem tableComputation_aux_firstCode {xs : ∀ i, List (StateAt (A i))}
    (h : SP E (fun i ↦ .list (stateX (A i)) (xs i))) :
    SP E (fun i ↦ firstX (A i) (xs i)) := by
  apply (h.len.eq (.zero E)).branchOn
  · intro D _
    refine ((Run.no D).both (.no D)).congr fun i ↦ ?_
    rw [List.length_eq_zero_iff.mp i.2]
    rfl
  intro D l
  let j := fun i : {i // ¬(xs i).length = 0} ↦ (⟨0,Nat.pos_of_ne_zero i.2⟩ : Fin (xs i.val).length)
  refine ((Run.yes D).both ((h.pull l).listGet (i := j) (.zero D))).congr fun i ↦ ?_
  have eq (a : Trial) (l : List (StateAt a)) (hl : 0 < l.length) :
      withResult (stateX a (l.get ⟨0,hl⟩)) = firstX a l := by
    cases l with
    | nil => simp at hl
    | cons => rfl
  exact eq _ _ (Nat.pos_of_ne_zero i.2)

private theorem tableComputation_aux_matrixRun {B : Scale Ω} {s : Ω → Value}
    (p : Prog B s (fun i ↦ raw (A i)))
    (hd : ∀ i, (A i).D.S.display (A i).D.u = .matrix _ (N i)) :
    Solved B s (fun i ↦ (A i).1) := by
  let z := fun i ↦ answerX (A i) (N i)
  have h : Prog B s z := by
    apply p.after
    let x := fun i ↦ raw (A i)
    let E := make (fun i ↦ (x i).words) x Small.base
    have act : Act E x := Act.arg _ rfl
    have q : SP E x := Run.arg _
    have silent : ∀ i, E.oracle i = GroupSFM.Machine.silent := fun _ ↦ rfl
    have m : SP E (fun i ↦ .pair (.idx 2) (.integerMatrix (N i))) :=
      (tableComputation_aux_nodeCode q).fst.congr fun i ↦ by rw [hd]; rfl
    refine Act.beginInteger act act.fst.fst.snd.snd.snd.snd.snd (fun i ↦ (A i).D.H.1) ?_
    refine (tableComputation_aux_filterCode q silent m.snd hd).share silent fun _ l t ↦ ?_
    exact (tableComputation_aux_firstCode t).integer (l.silent silent)
  have tag (i) : z i = .pair (.bit (decide (z i ≠ noResult))) (tableComputation_aux_tail (z i)) := by
    unfold z tableComputation_aux_answer
    cases tableComputation_aux_candidates (A i) (N i) <;>
      simp [tableComputation_aux_first,noResult,withResult,tableComputation_aux_tail]
  have no (i) (hn : z i = noResult) (Y) (hy : LocalOK (A i) Y) : False := by
    obtain ⟨x,hx,_⟩ := tableComputation_aux_best _ _ (hd i) Y hy
    unfold z tableComputation_aux_answer at hn
    cases e : tableComputation_aux_candidates (A i) (N i) with
    | nil => simp [e] at hx
    | cons => simp [e,tableComputation_aux_first,noResult,withResult] at hn
  have yes (i : {i // z i ≠ noResult}) :
      ∃ x, tableComputation_aux_tail (z i.val) = stateX (A i.val) x ∧
        Opt (A i.val) (restore (A i.val) (asX (A i.val) x)) := by
    have hn := i.2
    unfold z tableComputation_aux_answer at hn ⊢
    cases e : tableComputation_aux_candidates (A i.val) (N i.val) with
    | nil => rw [e] at hn; exact (hn rfl).elim
    | cons x xs =>
      exact ⟨x,rfl,tableComputation_aux_optimal _ _ (hd i.val) (by rw [e]; simp)⟩
  choose x hx using yes
  refine tableComputation_aux_finish p h tag no
    (fun i ↦ restore (A i.val) (asX (A i.val) (x i))) (fun i ↦ (hx i).2) ?_
  intro _ q t
  exact tableComputation_aux_flowRead q (tableComputation_aux_asCode (t.congr fun i ↦ (hx i).1))

end

/-! ### Dispatch a fixed trace and label -/

section
variable {Ω : Type 1} {E : Env Ω} {Q : Ω → Query}

private theorem tableComputation_aux_negativeCode
    (h : SP E (fun i ↦ tableComputation_aux_request (Q i))) :
    SP E (fun i ↦ tableComputation_aux_reply (Q i).D (tableComputation_aux_none (Q i).D)) := by
  have p := (h.fst.snd.fst.snd.get (i := fun i ↦ (Q i).D.u) h.fst.snd.snd.fst).snd
  exact (Run.no E).both ((Run.zeroQ E).both (p.fst.len.zeroHeights.both
    (p.snd.snd.len.vec fun D _ _ ↦ (Run.no D).both (.zero D))))

private theorem tableComputation_aux_admissibleCode
    (h : SP E (fun i ↦ tableComputation_aux_request (Q i))) :
    SP E (fun i ↦ .bit (decide (tableComputation_aux_admissible (Q i)))) := by
  have t := h.snd.fst
  have u := h.fst.snd.snd.fst
  have node := h.fst.snd.fst.snd.get (i := fun i ↦ (Q i).D.u) u
  have edges := h.fst.snd.fst.fst.snd
  have zero := t.heightsEq (Run.const E 3).zeroHeights
  have root := u.eqFin (i := fun i ↦ (Q i).D.u)
    (j := fun i ↦ (Q i).D.S.tree.root) h.fst.snd.fst.fst.fst
  have x := t.entry (j := fun _ ↦ 0) (Run.zero E)
  have y := t.entry (j := fun _ ↦ 1) (Run.one E)
  have z := t.entry (j := fun _ ↦ 2) (Run.const E 2)
  have hw : SP E (fun i ↦ .bit (decide ((Q i).q ∈ W))) :=
    (((x.addQ y).addQ z).eqQ (Run.zeroQ E)).iff fun i ↦ by
      change _ ↔ (Q i).q 0 + (Q i).q 1 + (Q i).q 2 = 0
      norm_cast
  have r := ((Run.labellingGroup h.fst.fst.fst).snd.len.sub (.one E)).castQ
  have bound := (Run.const E 3).all (R := fun i j ↦ ((Q i).q j).natAbs ≤ (Q i).D.I.L.m-1)
    (fun _ l hj ↦ by
      have a := (t.pull l).entry hj
      have b := r.pull l
      refine ((b.negQ.leQ a).conj (a.leQ b)).iff fun i ↦ ?_
      norm_cast
      omega)
  have singleton : SP E (fun i ↦ .integerVector ![(Q i).q 0,-(Q i).q 0,0]) := by
    refine (tableComputation_aux_three x x.negQ (.zeroQ E)).congr fun i ↦ ?_
    unfold Value.integerVector
    apply congrArg Value.rats
    ext j
    fin_cases j <;> simp
  have he := t.heightsEq singleton
  have test := edges.len.all (R := fun i j ↦ (Q i).D.S.tree.child j = (Q i).D.u →
    tableComputation_aux_shape (arity ((Q i).D.S.slot (Q i).D.u j)) (Q i).q) (fun D l hj ↦ by
      have edge := (edges.pull l).get (i := fun i ↦ i.2) hj
      have tag := (tableComputation_aux_tagCode ((node.snd.snd.snd.pull l).get
        (i := fun i ↦ i.2) hj)).fst
      have size := ((tag.eq (.zero D)).imp (zero.pull l)).conj
        ((tag.eq (.one D)).imp (he.pull l))
      exact ((edge.snd.eqFin (u.pull l)).imp size).iff (fun _ ↦ Iff.rfl))
  exact (((root.imp zero).conj (hw.conj bound)).conj test).iff fun _ ↦ Iff.rfl

end

private theorem tableComputation_aux_cases {Ω : Type 1} {B : Scale Ω} {s : Ω → Value}
    {Q : Ω → Query} {P : Ω → Prop} [DecidablePred P]
    (test : Prog B s (fun i ↦ .bit (decide (P i))))
    (yes : Solved (B.pull (Subtype.val : Subtype P → Ω)) (fun i ↦ s i.1) (fun i ↦ Q i.1))
    (no : Solved (B.pull (Subtype.val : {j // ¬P j} → Ω)) (fun i ↦ s i.1) (fun i ↦ Q i.1)) :
    Solved B s Q :=
  test.byCases (X := fun i ↦ Reply (Q i).D)
    (enc := fun i ↦ tableComputation_aux_reply (Q i).D)
    (ok := fun i ↦ tableComputation_aux_ok (Q i).D (Q i).q (Q i).h) yes no

private theorem tableComputation_aux_dispatch {Ω : Type 1} {B : Scale Ω} {s : Ω → Value}
    {A : Ω → Trial} {K : tableComputation_aux_Group → ℕ}
    (calls : tableComputation_aux_graphCalls K) (p : Prog B s (fun i ↦ raw (A i)))
    (hm : ∀ i, B.m i = (A i).D.I.L.m) (hc : Bound B.m B.t (fun i ↦ K (A i).F)) :
    Solved B s (fun i ↦ (A i).1) := by
  let D := fun i ↦ (A i).D.S.display (A i).D.u
  let tag := fun i ↦ replacingMarkerSets_aux_tag (D i)
  let payload : ∀ {e}, Display e → Value
    | _, .graphic _ G | _, .cographic _ G => .signedGraph G
    | _, .matrix _ M => .integerMatrix M
  have test (n : ℕ) : Prog B s (fun i ↦ .bit (decide (tag i = n))) := by
    refine (p.fst.fst.pair p).process (fun i ↦ (A i).D.H.1) fun E _ q ↦ ?_
    have t : SP E (fun i ↦ .pair (.idx (tag i)) (payload (D i))) :=
      (tableComputation_aux_nodeCode q).fst.congr fun i ↦ by
        change Value.signedDisplay (D i) = _
        unfold tag
        cases D i <;> rfl
    exact t.fst.eq (Run.const E n)
  refine tableComputation_aux_cases (P := fun i ↦ tag i = 0) (test 0) ?_ ?_
  · have ex (i : {j // tag j = 0}) : ∃ (v : ℕ) (G : Graph v (arcs (A i.val))),
        D i.val = .graphic _ G := by
      have he : replacingMarkerSets_aux_tag (D i.1) = 0 := i.2
      revert he
      cases D i.1 <;> simp [replacingMarkerSets_aux_tag]
    choose v G he using ex
    exact tableComputation_aux_graphic (A := fun i : {j // tag j = 0} ↦ A i.1) calls
      (p.pull Subtype.val) (fun i ↦ hm i.1) (hc.pull Subtype.val) G he
  let Δ := {i // ¬ tag i = 0}
  let π := (Subtype.val : Δ → Ω)
  let P := fun i : Δ ↦ tag (π i) = 1
  refine tableComputation_aux_cases (P := P) ((test 1).pull π) ?_ ?_
  · let f := fun i : Subtype P ↦ π i.1
    have ex (i : Subtype P) : ∃ (v : ℕ) (G : Graph v (arcs (A (f i)))),
        D (f i) = .cographic _ G := by
      have he : replacingMarkerSets_aux_tag (D (f i)) = 1 := i.2
      revert he
      cases D (f i) <;> simp [replacingMarkerSets_aux_tag]
    choose v G he using ex
    exact tableComputation_aux_cographic (A := fun i ↦ A (f i)) calls
      (p.pull f) (fun i ↦ hm (f i)) (hc.pull f) G he
  let f := fun i : {j // ¬P j} ↦ π i.1
  have ex (i : {j // ¬P j}) : ∃ (r : ℕ) (M : Mat ℤ r (arcs (A (f i)))),
      D (f i) = .matrix _ M := by
    have h0 : replacingMarkerSets_aux_tag (D (f i)) ≠ 0 := i.1.2
    have h1 : replacingMarkerSets_aux_tag (D (f i)) ≠ 1 := i.2
    revert h0 h1
    cases D (f i) <;> simp [replacingMarkerSets_aux_tag]
  choose r N he using ex
  exact tableComputation_aux_matrixRun (A := fun i ↦ A (f i)) (N := N) (p.pull f) he

private theorem tableComputation_aux_one : ∃ K, tableComputation_aux_solver K := by
  obtain ⟨K,calls⟩ := tableComputation_aux_calls
  refine ⟨K,?_⟩
  intro Ω B s Q hm hc p
  let P := fun i ↦ tableComputation_aux_admissible (Q i)
  have test : Prog B s (fun i ↦ .bit (decide (P i))) :=
    (p.fst.fst.pair p).process (fun i ↦ (Q i).D.H.1) (fun _ _ q ↦ tableComputation_aux_admissibleCode q)
  refine tableComputation_aux_cases (P := P) test ?_ ?_
  · let A := fun i : Subtype P ↦ (⟨Q i.1,i.2⟩ : Trial)
    exact tableComputation_aux_dispatch (A := A) calls (p.pull Subtype.val)
      (fun i ↦ hm i.1) (hc.pull Subtype.val)
  let f := (Subtype.val : {j // ¬P j} → Ω)
  have h := p.pull f
  exact ⟨fun i ↦ tableComputation_aux_none (Q (f i)).D,
    (h.fst.fst.pair h).process (fun i ↦ (Q (f i)).D.H.1)
      (fun _ _ q ↦ tableComputation_aux_negativeCode q),
    fun i ↦ tableComputation_aux_reject i.2⟩

private theorem tableComputation_aux_coefficient {K r d t : ℕ} (h : t ≤ (K+r+2)^d) :
    t ≤ (K+1)^d * (r+2)^d := by
  rw [← mul_pow]
  exact h.trans (Nat.pow_le_pow_left (by nlinarith) _)

end

/-- Claim 5.B (Table computation). In the proof of Theorem 1.1 take the centered instance
of Corollary 2.4 with N ≥ 1 and the signed decomposition of Theorem 5.1. Impose (5.2)
before taking minima. Given the child tables, compute the TU-realizable parent table
and an attaining local assignment with child entries for every finite row. Use
degrees computable from the group order and a coefficient that may depend on G. -/
theorem tableComputation :
    ∃ (code : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ coeff : ℕ,
      ∀ (b k : ℕ) (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b),
        (I.L.G ≃+ G) → CenteredTree I S →
        let child := fun j ↦ S.tree.parent j = u
        ∀ (C : Fin k → Table I.L.G) (a : ∀ j, Fractions (C j).size),
          (∀ j, child j → SubtreeTable I S (S.tree.child j) (C j) ∧
            ∀ i, (a j).val i = ((C j).row i).c) →
          let input := childTableInput I S u C a
          Runs code (time I.L.m) (bits I.L.m) input.words input (AttainingTable I S u C) coeff := by
  obtain ⟨K,solve⟩ := tableComputation_aux_one
  obtain ⟨y,⟨p,t,run,⟨d,hd,ht⟩,⟨e,he,hw⟩⟩,valid⟩ := tableComputation_aux_all solve
  refine ⟨p,d,e,hd,he,?_⟩
  intro G add fin
  let F : tableComputation_aux_Group := ⟨G,add,fin⟩
  let ct := (K F + 1)^d (Fintype.card G)
  let cb := (K F + 1)^e (Fintype.card G)
  refine ⟨ct+cb,?_⟩
  intro b k I S u iso H child C a hc input
  let D : tableComputation_aux_Input := ⟨I,b,k,S,u,C,a,H,hc⟩
  let i : tableComputation_aux_Case := ⟨F,D,iso⟩
  have m : I.L.m = Fintype.card G :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (I.L.e.trans iso.toEquiv))
  refine ⟨t i,y i,run i,(Seed.Integral.noCalls (run i)).1,?_,?_,valid i⟩
  · have h : (t i).time ≤ (K F + input.words + 2)^d I.L.m := ht i
    rw [m] at h ⊢
    exact (tableComputation_aux_coefficient h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ct cb))
  have h : (t i).bits ≤ (K F + input.words + input.width + 2)^e I.L.m := hw i
  rw [m,add_assoc (K F) input.words input.width] at h
  rw [m]
  exact (tableComputation_aux_coefficient h).trans (Nat.mul_le_mul_right _ (Nat.le_add_left cb ct))

end GroupOptimization.GroupConstrainedIP
