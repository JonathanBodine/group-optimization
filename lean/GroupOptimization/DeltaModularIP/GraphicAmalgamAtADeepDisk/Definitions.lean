import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Shared.Transport.Minor

/-!
# The graphic amalgam at a deep disk or an apex grid (Appendix D.24)

A vector on two disjoint lists of labels is a function on their sum. Thus
Sum.elim w a is the pair (w,a). In a drawing, the vertices are points of the plane,
while sets of points and connected components live in its one-point compactification.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

theorem exteriorSystems_aux_split (x : Bits (E ⊕ Θ)) :
    Sum.elim (Relations.phys E Θ x) (Relations.marks E Θ x) = x := by
  funext i
  cases i <;> rfl

theorem exteriorSystems_aux_pins (S : System E Θ) (I : Set E) :
    S ⊓ LinearMap.ker (read (ZMod 2) (fun e : I ↦ Sum.inl e.val)) =
      Shared.Block.center S (Sum.inl '' I) := by
  ext x
  rw [PairRepair.mem_cut, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact congrFun h ⟨i, hi⟩
  intro h
  exact funext fun i ↦ h _ ⟨i, i.property, rfl⟩

theorem exteriorSystems_aux_pair (S : System E Θ) :
    PairGenerating S ↔ Relations.PairGen S := by
  unfold PairGenerating
  simp_rw [exteriorSystems_aux_pins]
  rfl

theorem exteriorSystems_aux_error [Fintype Θ] (S : System E Θ) (b : ℕ) :
    AdmitsError S b ↔ PairRepair.repair S b := by
  unfold AdmitsError
  simp_rw [exteriorSystems_aux_pair]
  rfl

theorem exteriorSystems_aux_dual [Fintype E] [Fintype Θ] [Fintype R]
    (S : System E Θ) (A : Matrix R E (ZMod 2)) (N : Matrix R Θ (ZMod 2))
    (hp : Presents S A N) (y : Bits E) (v : Bits Θ) :
    Sum.elim y v ∈ Sᵥ S ↔ ∃ z, y = Aᵀ *ᵥ z ∧ v = Nᵀ *ᵥ z := by
  let L := (A.mulVecLin.comp (Relations.phys E Θ)) + (N.mulVecLin.comp (Relations.marks E Θ))
  have ker (x : Bits (E ⊕ Θ)) : L x = 0 ↔ x ∈ S := by
    rw [← exteriorSystems_aux_split x, hp]
    change A *ᵥ Relations.phys E Θ x + N *ᵥ Relations.marks E Θ x = 0 ↔ _
    rw [add_eq_zero_iff_eq_neg, show ∀ u : Bits R, -u = u from fun u ↦
      funext fun i ↦ CharTwo.neg_eq (u i)]
  have dot (x : Bits (E ⊕ Θ)) (z : Bits R) :
      L x ⬝ᵥ z = Sum.elim (Aᵀ *ᵥ z) (Nᵀ *ᵥ z) ⬝ᵥ x := by
    change (A *ᵥ Relations.phys E Θ x + N *ᵥ Relations.marks E Θ x) ⬝ᵥ z = _
    rw [dotProduct_comm, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec,
      mulVec_transpose, mulVec_transpose]
    rw [dotProduct, dotProduct, dotProduct, Fintype.sum_sum_type]
    rfl
  rw [Sᵥ, dual_eq, Shared.Binary.mem_dual]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Transport.descendDot ⊤ L
      (dotProductBilin (ZMod 2) (ZMod 2) (Sum.elim y v)) (fun x _ h0 ↦
        (dotProduct_comm _ _).trans (h x ((ker x).mp h0)))
    have he : Sum.elim y v = Sum.elim (Aᵀ *ᵥ z) (Nᵀ *ᵥ z) := by
      funext i
      simpa using (hz (Pi.single i 1) trivial).trans (dot _ z)
    exact ⟨z, funext fun i ↦ congrFun he (.inl i), funext fun i ↦ congrFun he (.inr i)⟩
  rintro ⟨z, rfl, rfl⟩ x hx
  rw [dotProduct_comm, ← dot, (ker x).mpr hx, zero_dotProduct]

theorem exteriorSystems_aux_transpose [Fintype E] [Fintype R]
    (A : Matrix R E (ZMod 2)) (h : Bijective A.mulVecLin) : Bijective Aᵀ.mulVecLin := by
  have hi : LinearIndependent (ZMod 2) A.col := mulVec_injective_iff.mp h.1
  have hs : Surjective Aᵀ.mulVecLin := by
    rw [mulVecLin_transpose]
    exact hi.vecMul_surjective
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective A.mulVecLin h).finrank_eq.symm).mpr hs, hs⟩

theorem exteriorSystems_aux_restrict [Fintype E] (A : Matrix R E (ZMod 2))
    (I : Set E) (w : Bits I) (u : Bits E) (h : ∀ i ∉ I, u i = 0)
    (hw : ∀ i : I, u i = w i) :
    A.submatrix id (Subtype.val : I → E) *ᵥ w = A *ᵥ u := by
  funext j
  apply Fintype.sum_of_injective (Subtype.val : I → E) Subtype.val_injective
  · intro i h'
    rw [h i (by simpa using h'), mul_zero]
  intro i
  rw [hw]
  rfl

theorem exteriorSystems_aux_chart [Fintype E] [Fintype Θ] [Fintype R]
    (S : System E Θ) (A : Matrix R E (ZMod 2)) (N : Matrix R Θ (ZMod 2))
    (hp : Presents S A N) (I : Set E) (hi : ColumnBasis A I) :
    HasChartRows (Sᵥ S) I (chart A N I hi) ∧
      ∀ w a, Sum.elim w a ∈ pinTo S I ↔ w = chart A N I hi *ᵥ a := by
  let B := A.submatrix id (Subtype.val : I → E)
  have solve (w : Bits I) (a : Bits Θ) : B *ᵥ w = N *ᵥ a ↔ w = chart A N I hi *ᵥ a := by
    rw [chart, LinearMap.toMatrix'_mulVec]
    exact (LinearEquiv.ofBijective B.mulVecLin hi).eq_symm_apply.symm
  constructor
  · intro i
    obtain ⟨z, hz⟩ := (exteriorSystems_aux_transpose B hi).2 (Pi.single i 1)
    refine ⟨Aᵀ *ᵥ z, hz, (exteriorSystems_aux_dual S A N hp _ _).mpr ⟨z, rfl, ?_⟩⟩
    apply dotProduct_eq
    intro a
    change (chart A N I hi *ᵥ a) i = _
    rw [mulVec_transpose, ← dotProduct_mulVec, ← (solve _ a).mpr rfl, dotProduct_mulVec]
    rw [mulVecLin_apply, mulVec_transpose] at hz
    rw [hz, single_one_dotProduct]
  intro w a
  rw [← solve, pinTo, exteriorSystems_aux_pins]
  have restrict (u : Bits E) (h : ∀ i ∉ I, u i = 0) (hw : ∀ i : I, u i = w i) :
      B *ᵥ w = A *ᵥ u := exteriorSystems_aux_restrict A I w u h hw
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨hs, hz⟩ := PairRepair.mem_cut.mp hx
    have ha : Relations.marks E Θ x = a := funext fun j ↦ congrFun he (.inr j)
    rw [restrict (Relations.phys E Θ x) (fun i h ↦ hz _ ⟨i, h, rfl⟩)
      (fun i ↦ congrFun he (.inl i)), ← hp, ← ha, exteriorSystems_aux_split]
    exact hs
  intro h
  let u : Bits E := fun i ↦ if h' : i ∈ I then w ⟨i, h'⟩ else 0
  have off (i) (h' : i ∉ I) : u i = 0 := by simp [u, h']
  have onI (i : I) : u i = w i := by simp [u, i.property]
  rw [restrict u off onI, ← hp] at h
  refine ⟨Sum.elim u a, PairRepair.mem_cut.mpr ⟨h, ?_⟩, ?_⟩
  · rintro _ ⟨i, h', rfl⟩
    exact off i h'
  funext j
  cases j with
  | inl i => exact onI i
  | inr i => rfl

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
