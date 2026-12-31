import GeneralDeltaChallenges.FlowEqualityBorder
import GeneralDeltaIP.FlowEquality.WickMap
import GeneralDeltaIP.FlowEquality.WickSchur

/-! # Eliminating the state block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {U V K : Type} [Field K] [Fintype V]

private abbrev BlockPair (V K : Type) := (V → K) × (V → K)

private def augmented (T : Matrix V V K) :
    BlockPair V K →ₗ[K] BlockPair V K →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ x.1 ⬝ᵥ (T *ᵥ y.1 + y.2) - x.2 ⬝ᵥ y.1)
    (by intros; simp [add_dotProduct]; ring)
    (by intros; simp [smul_dotProduct,mul_sub,mul_add])
    (by intros; simp [mulVec_add,dotProduct_add]; ring)
    (by intros; simp [mulVec_smul,dotProduct_smul,mul_sub,mul_add])

private def point (x : V) : BlockPair V K := (Pi.single x 1,0)

private def embed (D : U → V → K) : U ⊕ V → BlockPair V K
  | .inl u => (0,D u)
  | .inr x => point x

private lemma skew (T : Matrix V V K) (sk : Tᵀ = -T) :
    Skew (fun x y ↦ augmented T x y) := by
  intro x y
  change x.1 ⬝ᵥ (T *ᵥ y.1 + y.2) - x.2 ⬝ᵥ y.1 =
    -(y.1 ⬝ᵥ (T *ᵥ x.1 + x.2) - y.2 ⬝ᵥ x.1)
  rw [dotProduct_add,dotProduct_add,dotProduct_mulVec,← mulVec_transpose,sk,neg_mulVec,
    neg_dotProduct,dotProduct_comm _ y.1,dotProduct_comm _ y.2,dotProduct_comm x.2]
  ring

private lemma entries (T : Matrix V V K) (D : U → V → K) (x y : U ⊕ V) :
    augmented T (embed D x) (embed D y) = border T D x y := by
  cases x <;> cases y <;> simp [augmented,embed,border,point]

private lemma span (L : List V) (all : ∀ x, x ∈ L) (v : V → K) :
    (v,(0 : V → K)) ∈ Submodule.span K {x | x ∈ L.map point} := by
  have eq : (v,(0 : V → K)) = ∑ i, v i • point i := by
    ext j <;> simp [point,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (List.mem_map.mpr ⟨i,all i,rfl⟩))

theorem borderSchur : BorderSchur := by
  intro U V K _ _ _ _ T D L sk unit all M
  let E := fun u ↦ ((0 : V → K),D u)
  let C := fun u ↦ (-(T⁻¹ *ᵥ D u),D u)
  have orth (x : BlockPair V K) (u : U) : augmented T x (C u) =
      x.2 ⬝ᵥ T⁻¹ *ᵥ D u := by
    simp [augmented,C,mulVec_neg,mulVec_mulVec,T.mul_nonsing_inv unit]
  have eq := wickSchur (augmented T) (skew T sk) (L.map point)
    (M.map fun u ↦ (E u,C u)) (by
      intro p hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      simpa [E,C] using span L all (T⁻¹ *ᵥ D u)) (by
      intro x hx y hy
      obtain ⟨_,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      rw [skew T sk]
      simp [orth,point])
  have aux (x y) : augmented T (point x) (point y) = T x y :=
    entries T D (.inr x) (.inr y)
  rw [show border T D = fun x y ↦ augmented T (embed D x) (embed D y) from
    funext fun x ↦ funext fun y ↦ (entries _ _ x y).symm,
    ← pf_map (embed D) (fun x y ↦ augmented T x y)]
  simp only [List.map_map,Function.comp_def,List.map_append,embed] at eq ⊢
  rw [eq,pf_map,pf_map]
  simp only [orth,aux]
  rfl

theorem plug_block {w : ℕ} (τ : Terminals V w) (T : Matrix (State V) (State V) K)
    (u v : Probe w K) : plugs τ u ⬝ᵥ T *ᵥ plugs τ v =
        block (T.submatrix (hole τ) (hole τ)) u v := by
  unfold plugs block
  rw [sum_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul,mulVec_sum,mulVec_smul]
  simp [dotProduct,mulVec,Finset.sum_apply,mul_comm]

end GroupOptimization.GeneralDeltaIP.Flow.Equality
