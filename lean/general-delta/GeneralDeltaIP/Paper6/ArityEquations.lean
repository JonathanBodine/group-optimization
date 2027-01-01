import GeneralDeltaIP.Paper6.ArityParity

/-! # The clique equations recover the exact private domain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Input

def raw (B : Input h m n) : Bits (Fin n) →ₗ[F] (Bits (Fin h) × Bits (Fin m)) :=
  ((bit B.privateRows).mulVecLin).prod ((bit B.exportRows).mulVecLin)

def test (B : Input h m n) : Bits (Fin n) →ₗ[F] Bits (Fin h ⊕ Fin m) :=
  (Binary.joinWords F (Fin h) (Fin m)).comp B.raw

theorem test_kernel (B : Input h m n) :
    LinearMap.ker B.test = dual (rowSpace B.privateRows) ⊓ LinearMap.ker B.read := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_inf,Triangular.cycle_iff,LinearMap.mem_ker]
  constructor
  · intro z
    have eq : bit B.exportRows *ᵥ x = 0 := funext fun i ↦ congrFun z (.inr i)
    exact ⟨funext fun i ↦ congrFun z (.inl i),show finish m (bit B.exportRows *ᵥ x) = 0 by
      rw [eq,map_zero]⟩
  rintro ⟨ma,ea⟩
  funext i
  cases i with
  | inl j => exact congrFun ma j
  | inr j =>
    change (bit B.exportRows *ᵥ x) j = 0
    rw [← finish_at (bit B.exportRows *ᵥ x) j,show finish m (bit B.exportRows *ᵥ x) = 0 from ea]
    rfl

theorem private_eval (B : Input h m n) (z : Bits (Labels m n)) (i : Fin h) :
    (bit B.board *ᵥ z) (finSumFinEquiv (.inl i)) =
      (bit B.privateRows *ᵥ (z ∘ Sum.inl)) i := by
  simp [board,bit,mulVec,dotProduct,Fintype.sum_sum_type]

theorem site_eval (B : Input h m n) (z : Bits (Labels m n)) (i : Fin m) :
    (bit B.board *ᵥ z) (finSumFinEquiv (.inr i)) =
      (bit B.exportRows *ᵥ (z ∘ Sum.inl)) i + (bit (incidence m) *ᵥ (z ∘ Sum.inr)) i := by
  simp [board,bit,mulVec,dotProduct,Fintype.sum_sum_type]

theorem cycles (B : Input h m n) (z : Bits (Labels m n)) :
    z ∈ dual (rowSpace B.board) ↔
    z ∘ Sum.inl ∈ dual (rowSpace B.privateRows) ∧
    bit B.exportRows *ᵥ (z ∘ Sum.inl) + bit (incidence m) *ᵥ (z ∘ Sum.inr) = 0 := by
  rw [Triangular.cycle_iff,Triangular.cycle_iff]
  constructor
  · intro eq
    exact ⟨funext fun i ↦ (B.private_eval z i).symm.trans (congrFun eq _),
      funext fun i ↦ (B.site_eval z i).symm.trans (congrFun eq _)⟩
  rintro ⟨priv,site⟩
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl k => exact (B.private_eval z k).trans (congrFun priv _)
  | inr k => exact (B.site_eval z k).trans (congrFun site _)

theorem star_lift (x : Bits (Fin m)) :
    ∃ v, bit (incidence m) *ᵥ v = x := by
  let v := ∑ i, (x i) • (Pi.single (star i) 1 : Bits (Link m))
  have col (i : Fin m) : (bit (incidence m)).col (star i) = Pi.single i 1 := by
    ext j
    simp [bit,incidence,star,root,unit,Pi.single_apply]
  refine ⟨v,?_⟩
  change (bit (incidence m)).mulVecLin v = _
  unfold v
  rw [map_sum]
  simp only [map_smul,Matrix.mulVecLin_apply,mulVec_single_one,col]
  ext i
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

def physical (m : ℕ) : Fin n → Labels m n := Sum.inl
def anchor (n : ℕ) : Link m → Labels m n := Sum.inr

theorem physical_range : Set.range (physical (n := n) m) = (Set.range (anchor n))ᶜ := by
  ext (i|i) <;> simp [physical,anchor]

open Replication

theorem domain (B : Input h m n) :
    copies (dual (rowSpace B.board)) (physical m) = dual (rowSpace B.privateRows) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ((B.cycles z).mp hz).1
  intro hx
  obtain ⟨y,eq⟩ := star_lift (-(bit B.exportRows *ᵥ x))
  refine ⟨Sum.elim x y,(B.cycles _).mpr ⟨hx,?_⟩,rfl⟩
  change bit B.exportRows *ᵥ x + bit (incidence m) *ᵥ y = 0
  rw [eq,add_neg_cancel]

theorem pinned (B : Input h m n) :
    LinearMap.ker B.test = copies (center (dual (rowSpace B.board)) (Set.range (anchor n)))
      (physical m) := by
  ext x
  rw [B.test_kernel,Submodule.mem_inf]
  constructor
  · rintro ⟨hx,hf⟩
    have eq : bit B.exportRows *ᵥ x = 0 := by
      funext i
      rw [← finish_at (bit B.exportRows *ᵥ x) i,show finish m (bit B.exportRows *ᵥ x) = 0 from LinearMap.mem_ker.mp hf]
      rfl
    refine ⟨Sum.elim x 0,Wing.mem_center_iff.mpr ⟨(B.cycles _).mpr ⟨hx,?_⟩,?_⟩,rfl⟩
    · change bit B.exportRows *ᵥ x + bit (incidence m) *ᵥ 0 = 0
      rw [eq,mulVec_zero,zero_add]
    rintro _ ⟨i,rfl⟩
    rfl
  rintro ⟨z,hz,rfl⟩
  obtain ⟨hz,zero⟩ := Wing.mem_center_iff.mp hz
  obtain ⟨priv,site⟩ := (B.cycles _).mp hz
  have off : z ∘ Sum.inr = 0 := funext fun i ↦ zero _ ⟨i,rfl⟩
  rw [off,mulVec_zero,add_zero] at site
  exact ⟨priv,LinearMap.mem_ker.mpr (show finish m (bit B.exportRows *ᵥ (z ∘ Sum.inl)) = 0 by
    rw [site,map_zero])⟩

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
