import GeneralDeltaIP.Paper3.TutteBound
import GeneralDeltaIP.RankError.Chart
import GeneralDeltaIP.WingChart.Basic
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.TraceLocal.Relabel

/-!
# Regular spaces are exactly the signable charts
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical

variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

def word (B : Matrix I J (ZMod 2)) (i : I) : Bits (I ⊕ J) :=
  Sum.elim (fun a ↦ if a = i then 1 else 0) (B i)

def graph (B : Matrix I J (ZMod 2)) : Space (I ⊕ J) :=
  Submodule.span (ZMod 2) (Set.range (word B))

theorem word_mem (B : Matrix I J (ZMod 2)) (i : I) : word B i ∈ graph B :=
  Submodule.subset_span ⟨i,rfl⟩

theorem graph_le {V : Space (I ⊕ J)} (h : ∀ i, word B i ∈ V) : graph B ≤ V :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

variable [Fintype I]

theorem left_sum (B : Matrix I J (ZMod 2)) (u : Bits I) (i : I) :
    (∑ k, u k • word B k) (.inl i) = u i := by
  simp [word,Finset.sum_apply,mul_ite]

theorem right_sum (B : Matrix I J (ZMod 2)) (u : Bits I) (j : J) :
    (∑ k, u k • word B k) (.inr j) = ∑ k, u k * B k j := by
  simp [word,Finset.sum_apply]

theorem mem_graph {y : Bits (I ⊕ J)} :
    y ∈ graph B ↔ ∀ j, y (.inr j) = ∑ i, y (.inl i) * B i j := by
  constructor
  · intro h
    rw [graph,Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨u,rfl⟩ := h
    intro j
    simp only [left_sum,right_sum]
  intro h
  suffices ∑ i, y (.inl i) • word B i = y by
    exact this ▸ (graph B).sum_mem (fun i _ ↦ (graph B).smul_mem _ (word_mem B i))
  funext v
  cases v with
  | inl i => exact left_sum _ _ _
  | inr j => exact (right_sum _ _ _).trans (h j).symm

theorem sign_regular (h : Signable B) : Regular (graph B) := by
  obtain ⟨A,tu,rfl⟩ := h
  let r := Fintype.equivFin I
  let W := A.fromCols (1 : Matrix I I ℤ)
  have ok : W.IsTotallyUnimodular := by
    apply (transpose_isTotallyUnimodular_iff _).mp
    rw [show W = A.fromCols (1 : Matrix I I ℤ) from rfl,transpose_fromCols]
    apply tu.transpose.fromRows_unitlike
    intro _ i
    refine ⟨i,1,?_⟩
    funext j
    simp [Matrix.one_apply,Pi.single_apply]
  let T := W.submatrix r.symm (Equiv.sumComm I J)
  refine ⟨_,T,ok.submatrix _ _,?_⟩
  unfold rowSpace graph
  congr 1
  have eq : (T.map (Int.castRingHom (ZMod 2))).row = word (red A) ∘ r.symm := by
    funext i v
    cases v with
    | inl a => simp [T,W,row,word,Matrix.one_apply,eq_comm]
    | inr j => rfl
  rw [eq,r.symm.surjective.range_comp]

theorem regular_sign [Fintype J] (h : Regular (graph B)) : Signable B := by
  let r := Fintype.equivFin I
  let f : Fin (Fintype.card I) → I ⊕ J := Sum.inl ∘ r.symm
  have bij : Bijective (fun z : graph B ↦ z.val ∘ f) := by
    constructor
    · intro s t eq
      have left (i : I) : s.val (.inl i) = t.val (.inl i) := by
        simpa [f] using congrFun eq (r i)
      apply Subtype.ext
      funext v
      cases v with
      | inl i => exact left i
      | inr j => simp only [mem_graph.mp s.property j,mem_graph.mp t.property j,left]
    intro u
    refine ⟨⟨∑ k, u (r k) • word B k,(graph B).sum_mem
      (fun i _ ↦ (graph B).smul_mem _ (word_mem B i))⟩,?_⟩
    funext i
    simpa [f] using left_sum B (u ∘ r) (r.symm i)
  obtain ⟨T,tu,unit,eq⟩ := RankError.regular_chart f h bij
  refine ⟨T.submatrix r Sum.inr,tu.submatrix _ _,?_⟩
  ext i j
  have mem : (T.map (Int.castRingHom (ZMod 2))).row (r i) ∈ graph B :=
    eq ▸ Submodule.subset_span ⟨r i,rfl⟩
  have left (a : I) : T (r i) (.inl a) = if a = i then 1 else 0 := by
    simpa [f,Matrix.one_apply,eq_comm] using congrArg (fun M ↦ M (r i) (r a)) unit
  simpa [row,left,mul_ite,ite_mul,red_apply] using mem_graph.mp mem j

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
