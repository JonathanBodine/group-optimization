import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Extract

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Traces
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly Signed Circuits
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {U : Finset (Fin b)}
variable {I : Set (Coordinates n k)} {J : Finset I} {R : Type} [CommRing R]

theorem atNode {x : Coordinates n k → R} :
    Joint S U x ↔ ∀ u ∈ U, Joint S {u} x :=
  ⟨fun h _ hu ↦ single h hu,fun h u hu ↦ h u hu u (by simp)⟩

theorem castJoint (V : S.Valid) {x : Coordinates n k → ℤ} (h : Joint S U x) (R : Type)
    [CommRing R] : Joint S U (fun i ↦ (x i : R)) := by
  apply atNode.mpr
  intro u hu
  obtain ⟨p,A,_,H⟩ := node S u V
  have hz : A *ᵥ (fun i ↦ x i.val) = 0 := by simpa using (H ℤ x).mpr (single h hu)
  apply (H R _).mp
  ext i
  have e := congrArg (Int.cast (R := R)) (congrFun hz i)
  simpa [castM,mulVec,dotProduct] using e

theorem combine (V : S.Valid) {T : Type} {w : T → Coordinates n k → ℤ}
    (s : Finset T) (hw : ∀ j ∈ s, Joint S U (w j)) (x : T → R) :
    Joint S U (fun i ↦ ∑ j ∈ s, (w j i : R) * x j) := by
  apply atNode.mpr
  intro u hu
  obtain ⟨p,A,_,H⟩ := node S u V
  apply (H R _).mp
  ext i
  have aux (j) (hj : j ∈ s) := congrFun
    ((H R _).mpr (single (castJoint V (hw j hj) R) hu)) i
  simp only [mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [← mul_assoc, ← Finset.sum_mul]
  change (castM R A *ᵥ (fun a ↦ (w j a.val : R))) i * _ = _
  rw [aux j hj,Pi.zero_apply,zero_mul]

theorem liftBasis (V : S.Valid) (hi : I ⊆ scope S U) (h : ImageBasis S U I J)
    (j : J) :
    ∃ w : Coordinates n k → ℤ, Joint S U w ∧ ∀ i : J, w i.val.val = if i = j then 1 else 0 := by
  obtain ⟨y,⟨⟨z,hz,hy⟩,hval⟩,_⟩ := h (Pi.single j 1)
  have he (i : J) : z i.val.val = if i = j then 1 else 0 := by
    rw [hy i.val,hval,Pi.single_apply]
  have hp : z j.val.val = 1 := by simp [he]
  obtain ⟨w,hw,nw,pw⟩ := extract V hz _ (hi j.val.property) (by rw [hp]; norm_num)
  refine ⟨w,hw,fun i ↦ ?_⟩
  by_cases e : i = j
  · subst i
    have := pw j.val.val
    simpa [Piece,hp,nw,not_lt.mpr zero_le_one] using this
  rw [ite_eq_right e]
  exact (pw _).forced (by simp [he,e])

def block (w : J → Coordinates n k → ℤ) : Matrix ↥(Jᶜ) J ℤ :=
  fun a j ↦ w j a.val.val

def extend (w : J → Coordinates n k → ℤ) (x : J → R) (i : Coordinates n k) : R :=
  ∑ j, (w j i : R) * x j

structure BasisLifts (S : SignedTree n b k) (U : Finset (Fin b)) {I : Set (Coordinates n k)}
    {J : Finset I} (w : J → Coordinates n k → ℤ) : Prop where
  joint : ∀ j, Joint S U (w j)
  values : ∀ j i : J, w j i.val.val = if i = j then 1 else 0

variable {w : J → Coordinates n k → ℤ}

theorem BasisLifts.basisValue (hw : BasisLifts S U w) (x : J → R) (i : J) :
    extend w x i.val.val = x i := by simp [extend,hw.values,ite_mul]

theorem BasisLifts.good (hw : BasisLifts S U w) (V : S.Valid) (x : J → R) :
    Joint S U (extend w x) := combine V Finset.univ (fun j _ ↦ hw.joint j) x

theorem BasisLifts.real (hw : BasisLifts S U w) (V : S.Valid) (h : ImageBasis S U I J)
    {x : Coordinates n k → ℝ} (hx : Joint S U x) (a : I) :
    x a.val = extend w (fun j ↦ x j.val.val) a.val := by
  let z (j : J) := x j.val.val
  have e : (fun i : I ↦ x i.val) = (fun i ↦ extend w z i.val) :=
    (h z).unique ⟨⟨x,hx,fun _ ↦ rfl⟩,fun _ ↦ rfl⟩
      ⟨⟨_,hw.good V z,fun _ ↦ rfl⟩,hw.basisValue z⟩
  exact congrFun e a

theorem BasisLifts.integer (hw : BasisLifts S U w) (V : S.Valid) (h : ImageBasis S U I J)
    {x : Coordinates n k → ℤ} (hx : Joint S U x) (a : I) :
    x a.val = extend w (fun j ↦ x j.val.val) a.val := by
  have hh := hw.real V h (castJoint V hx ℝ) a
  unfold extend at *
  apply Int.cast_injective (α := ℝ)
  push_cast
  exact hh

theorem form (hw : BasisLifts S U w) (V : S.Valid)
    (he : ∀ x : Coordinates n k → R, Joint S U x → ∀ a : I,
      x a.val = extend w (fun j ↦ x j.val.val) a.val)
    (y : I → R) :
    jointImage S U I y ↔ (fun a : ↥(Jᶜ) ↦ y a.val) = castM R (block w) *ᵥ (fun i ↦ y i.val) := by
  constructor
  · rintro ⟨x,hx,e⟩
    have : y = fun i ↦ x i.val := (funext e).symm
    subst y
    exact funext fun a ↦ he x hx a.val
  · intro e
    refine ⟨_,hw.good V (fun j ↦ y j.val),fun i ↦ ?_⟩
    by_cases hi : i ∈ J
    · exact hw.basisValue _ ⟨i,hi⟩
    exact (congrFun e ⟨i,Finset.mem_compl.mpr hi⟩).symm

theorem restrictProduct {α β : Type} [Fintype β] (A : Matrix α β R)
    {d : ℕ} (f : Fin d → α) (g : Fin d → β) (hg : Function.Injective g)
    (x : β → R) (hx : ∀ j, (¬∃ t, g t = j) → x j = 0) (i : Fin d) :
    (A.submatrix f g *ᵥ (x ∘ g)) i = (A *ᵥ x) (f i) := by
  have h : ∑ j ∈ Finset.univ.image g, A (f i) j * x j = ∑ j, A (f i) j * x j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp at hj
    rw [hx j (by simpa using hj),mul_zero]
  rw [Finset.sum_image hg.injOn] at h
  exact h

theorem rightColumn (hw : BasisLifts S U w) (V : S.Valid) (hi : I ⊆ scope S U)
    (h : ImageBasis S U I J) {d : ℕ} (f : Fin d → ↥(Jᶜ)) (g : Fin d → J)
    (hg : Function.Injective g) (j : Fin d)
    (z : Fin d → ℝ) (hz : realMat ((block w).submatrix f g) *ᵥ z = Pi.single j 1) :
    ∃ v, (block w).submatrix f g *ᵥ v = Pi.single j 1 := by
  let x : J → ℝ := Function.extend g z 0
  have x0 (l : J) (hl : ¬∃ t, g t = l) : x l = 0 :=
    Function.extend_apply' _ _ _ hl
  have xe : x ∘ g = z := funext (hg.extend_apply _ _)
  let y := extend w x
  have ye (i) : y (f i).val.val = if i = j then 1 else 0 := by
    have he := restrictProduct (realMat (block w)) f g hg x x0 i
    rw [xe] at he
    change (realMat ((block w).submatrix f g) *ᵥ z) i = _ at he
    rw [hz,Pi.single_apply] at he
    exact he.symm
  have yj : y (f j).val.val = 1 := by simp [ye]
  obtain ⟨q,hq,nq,pq⟩ := extract V (hw.good V x) _ (hi (f j).val.property)
    (show y (f j).val.val ≠ 0 by rw [yj]; norm_num)
  have qe (i) : q (f i).val.val = if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst i
      have hh : Piece (y (f j).val.val) (q (f j).val.val) := pq _
      simpa [Piece,yj,nq,not_lt.mpr zero_le_one] using hh
    rw [ite_eq_right e]
    exact (pq _).forced (by rw [show extend w x (f i).val.val = _ from ye i,ite_eq_right e])
  let b : J → ℤ := fun l ↦ q l.val.val
  have b0 (l : J) (hl : ¬∃ t, g t = l) : b l = 0 :=
    (pq l.val.val).forced ((hw.basisValue x l).trans (x0 l hl))
  refine ⟨b ∘ g,?_⟩
  ext i
  rw [restrictProduct _ _ _ hg _ b0,Pi.single_apply,← qe]
  simpa [b,block,mulVec,dotProduct,extend] using (hw.integer V h hq (f i).val).symm

theorem blockTU (hw : BasisLifts S U w) (V : S.Valid) (hi : I ⊆ scope S U)
    (h : ImageBasis S U I J) : TotallyUnimodular (block w) := by
  intro d f g _ hg
  let M := (block w).submatrix f g
  by_cases hd : M.det = 0
  · exact ⟨0,hd.symm⟩
  have hu : IsUnit (realMat M).det := by
    apply isUnit_iff_ne_zero.mpr
    change ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    simpa using hd
  have hv (j : Fin d) : ∃ v, M *ᵥ v = Pi.single j 1 := by
    apply rightColumn hw V hi h f g hg j ((realMat M)⁻¹ *ᵥ Pi.single j 1)
    change realMat M *ᵥ _ = _
    rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  choose v hv using hv
  have inv : M * Matrix.of (fun i j ↦ v j i) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    simpa [Pi.single_apply,Matrix.mul_apply,mulVec,dotProduct] using congrFun (hv j) i
  rw [sign_iff_abs_le]
  change |M.det| ≤ 1
  rcases Int.isUnit_iff.mp (isUnit_det_of_right_inverse inv) with he|he <;> simp [he]

theorem identityBlock {α β : Type} [DecidableEq α] {P : Matrix α β ℤ}
    (h : TotallyUnimodular P) : TotallyUnimodular ((-P).fromCols (1 : Matrix α α ℤ)) := by
  have hn : TotallyUnimodular (-P) := by
    convert tu_signs h (fun _ ↦ -1) (fun _ ↦ 1) using 1
    apply Iff.of_eq
    congr 1
    ext i j
    simp
  apply append hn
  intro k
  refine ⟨k,?_⟩
  ext i
  simp [Pi.single_apply,Matrix.one_apply]

theorem basisKernel (V : S.Valid) (hi : I ⊆ scope S U) (h : ImageBasis S U I J) :
    ∃ P : Matrix ↥(Jᶜ) J ℤ, TotallyUnimodular ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)) ∧
      (∀ y : I → ℤ, jointImage S U I y ↔
        (fun i : ↥(Jᶜ) ↦ y i.val) = P *ᵥ (fun i ↦ y i.val)) ∧
        ∀ y : I → ℝ, jointImage S U I y ↔
          (fun i : ↥(Jᶜ) ↦ y i.val) = realMat P *ᵥ (fun i ↦ y i.val) := by
  choose w hw he using liftBasis V hi h
  have H : BasisLifts S U w := ⟨hw,he⟩
  refine ⟨block w,identityBlock (blockTU H V hi h),?_,form H V (fun _ ↦ H.real V h)⟩
  simpa only [cast_int] using form H V (fun _ ↦ H.integer V h)
end GroupOptimization.GroupConstrainedIP.Traces
