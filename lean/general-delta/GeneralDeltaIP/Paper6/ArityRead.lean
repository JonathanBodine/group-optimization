import GeneralDeltaIP.Paper6.ArityReduce
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.CliquePinClasses.Results

/-! # Extending cell boundaries to the complete set of anchors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Terminal
namespace Input
variable {u : Labels m n → Labels m n} {V : Type} [Fintype V]
  {t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)}

def augmented (B : Input h m n) (u : Labels m n → Labels m n) :
    Space (Labels m n) :=
  (B.pieces u).comap (Replication.read F (physical m))

def boundary (t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)) :
    Bits (Labels m n) →ₗ[F] Bits (Site m ⊕ V) :=
  t.comp (Replication.read F (physical m)) +
    (terminal (Site m) V).comp ((finish m).comp
      (((bit (incidence m)).mulVecLin).comp (Replication.read F (anchor n))))

omit [Fintype V] in
theorem boundary_def (z : Bits (Labels m n)) : boundary t z =
    t (z ∘ Sum.inl) +
      terminal (Site m) V (finish m (bit (incidence m) *ᵥ (z ∘ Sum.inr))) := rfl

theorem Drawing.cycles (d : Drawing (B := B) u V t) (z : Bits (Labels m n)) :
    z ∈ dual (rowSpace B.board) ↔ z ∈ B.augmented u ∧ boundary t z = 0 := by
  rw [B.cycles,boundary_def]
  conv => rhs; rw [← eq_neg_iff_add_eq_zero,← map_neg,← map_neg]
  change _ ↔ z ∘ Sum.inl ∈ B.pieces u ∧ _
  rw [d.pins]
  refine and_congr_right fun _ ↦ ?_
  rw [← eq_neg_iff_add_eq_zero]
  constructor
  · intro eq
    exact congrArg (finish m) eq
  intro eq
  change finish m _ = _ at eq
  exact funext fun i ↦ by simpa only [finish_at,Matrix.mulVecLin_apply] using congrFun eq i.castSucc

def charge {E : Type} [Fintype E] (w : Bits E) : Bits E →ₗ[F] F where
  toFun z := z ⬝ᵥ w
  map_add' _ _ := add_dotProduct ..
  map_smul' _ _ := smul_dotProduct ..

def cost {E : Type} [Fintype E] (g : Bits E →ₗ[F] F) : Bits E :=
  fun i ↦ g (Pi.single i 1)

theorem calc_cost {E : Type} [Fintype E] (g : Bits E →ₗ[F] F) (x : Bits E) :
    x ⬝ᵥ cost g = g x := by
  have expand : x = ∑ i, x i • (Pi.single i 1 : Bits E) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [expand,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct,cost]

def Prices (B : Input h m n) (u : Labels m n → Labels m n)
    (t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V))
    (w : Bits (Labels m n)) (x : Bits (Site m ⊕ V)) :=
  ∀ z ∈ B.augmented u, z ⬝ᵥ w = boundary t z ⬝ᵥ x

theorem Drawing.covers (d : Drawing (B := B) u V t) (w : Bits (Labels m n)) :
    w ∈ rowSpace B.board ↔ ∃ x, Prices B u t w x := by
  rw [← dual_dual (rowSpace B.board),mem_dual]
  constructor
  · intro kill
    exact Scalar.potential (g := charge w) (f := boundary t)
      (fun z hz hf ↦ kill z ((d.cycles z).mpr ⟨hz,hf⟩))
  rintro ⟨x,hx⟩ z hz
  obtain ⟨hz,off⟩ := (d.cycles z).mp hz
  rw [hx z hz,off,zero_dotProduct]

theorem extendsTo (B : Input h m n) (u : Labels m n → Labels m n)
    (t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)) (x : Bits (Site m ⊕ V)) :
    ∃ w, Prices B u t w x :=
  ⟨cost ((charge x).comp (boundary t)),fun z _ ↦ calc_cost _ z⟩

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
