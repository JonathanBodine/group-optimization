import GeneralDeltaChallenges.AstraDiskOperations
import GeneralDeltaIP.AstraDisk.Coordinates
import GeneralDeltaIP.ExteriorVertex.Results
import GeneralDeltaIP.TransportMinor.Results
import GeneralDeltaIP.TransportPairs.Results

/-! # Adjoining a graph as a series operation on relations -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Matrix Binary Relations Block PairRepair Transport Exterior Clique
open scoped Classical

variable {E F M N V : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N] [Fintype V]

omit [Fintype F] [Fintype M] [Fintype N] [Fintype V] in
lemma graph_read (a b : F → V) (p : M → V) (q : N → V) (φ : Bits V) :
    edgeRead a b (Sum.elim p q) univ φ =
      Sum.elim (cuts a b φ) (Sum.elim (φ ∘ p) (φ ∘ q)) := by
  funext i
  rcases i with i|i|i
  · simp [edgeRead,cuts]
  · rfl
  rfl

lemma flow_test (a b : F → V) (p : M → V) (q : N → V) (x : Bits F)
    (v : Bits M) (v' : Bits N) :
    Sum.elim x (Sum.elim v v') ∈ dual (edgeSide a b (Sum.elim p q) univ) ↔
      incidence a b x + push p v + push q v' = 0 := by
  have dot (φ : Bits V) :
      (incidence a b x + push p v + push q v') ⬝ᵥ φ =
        edgeRead a b (Sum.elim p q) univ φ ⬝ᵥ Sum.elim x (Sum.elim v v') := by
    rw [add_dotProduct,add_dotProduct,pushDot,pushDot,incidence,vecMulLinear_apply,
      ← dotProduct_mulVec,LinearMap.toMatrix'_mulVec,graph_read,sum_dot,sum_dot,
      dotProduct_comm (cuts a b φ),dotProduct_comm (φ ∘ p),dotProduct_comm (φ ∘ q),add_assoc]
    rfl
  constructor
  · intro h
    apply dotProduct_eq_zero
    intro φ
    rw [dot]
    exact mem_dual.mp h _ ⟨φ,rfl⟩
  intro h
  apply mem_dual.mpr
  rintro _ ⟨φ,rfl⟩
  rw [← dot,h,zero_dotProduct]

theorem graphExtension : GraphExtension := by
  intro E F M N V _ _ _ _ _ T a b p q
  refine ⟨?_,?_,fun k ↦ edgeTransfer T a b _ k⟩
  · intro w x u
    rw [seriesSpec]
    constructor
    · rintro ⟨v,hw,φ,hφ⟩
      rw [graph_read] at hφ
      have left : φ ∘ p = v := funext fun i ↦ congrFun hφ (.inr (.inl i))
      exact ⟨φ,left.symm ▸ hw,funext fun i ↦ (congrFun hφ (.inl i)).symm,
        funext fun i ↦ (congrFun hφ (.inr (.inr i))).symm⟩
    rintro ⟨φ,hw,rfl,rfl⟩
    exact ⟨_,hw,φ,graph_read _ _ _ _ _⟩
  intro y x v
  rw [dualSeries,seriesSpec]
  simp only [flow_test]

theorem identification : Identification := by
  refine ⟨pushDual,restrictVertex,?_⟩
  intro M N _ _ p x j
  have h := pushDot p x (Pi.single j 1)
  rw [dotProduct_single,mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  change x i * ((Pi.single j 1 : Bits N) (p i)) = _
  by_cases eq : p i = j <;> simp [eq]

theorem vertexOperations : VertexOperations :=
  ⟨graphExtension,identification,⟨minorDual,minorBounds⟩,vertexJoin⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
