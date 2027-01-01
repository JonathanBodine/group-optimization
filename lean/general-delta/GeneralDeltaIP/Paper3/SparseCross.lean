import GeneralDeltaIP.Paper3.SparseCover

/-!
# A low-rank correction eliminating all crossing rows
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

variable [Fintype V] [Fintype I] {M : Matrix I V K} {S : Set V}

theorem separate (bound : ∀ D : Set I, LinearIndepOn K (restrictions M.row S) D →
    LinearIndepOn K (restrictions M.row T) D → D.ncard ≤ k) :
    Separate M S T k := by
  let F := {D : Set I | LinearIndepOn K (restrictions M.row S) D ∧
    LinearIndepOn K (restrictions M.row T) D}
  have empty : ∅ ∈ F := ⟨linearIndepOn_empty ..,linearIndepOn_empty ..⟩
  obtain ⟨D,⟨left,right⟩,maximal⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  let U := Submodule.span K (M.row '' D)
  have dim : finrank K U ≤ k :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans
      ((Set.ncard_image_le (s := D) (f := M.row)).trans (bound D left right))
  have lift (i : I) (L : Set V) (h : restrictions M.row L i ∈
      Submodule.span K (restrictions M.row L '' D)) :
      ∃ y ∈ U, ∀ v ∈ L, M i v = y v := by
    have mem : restrictions M.row L i ∈ Submodule.map (restrictCoords K L) U := by
      rw [show U = Submodule.span K (M.row '' D) from rfl, Submodule.map_span,
        Set.image_image]
      exact h
    obtain ⟨y,hy,eq⟩ := mem
    exact ⟨y,hy,fun v hv ↦ (congrFun eq ⟨v,hv⟩).symm⟩
  have all (i) : ∃ y ∈ U, (∀ v ∈ S, M i v = y v) ∨ (∀ v ∈ T, M i v = y v) := by
    by_cases l : restrictions M.row S i ∈ Submodule.span K (restrictions M.row S '' D)
    · obtain ⟨y,hy,eq⟩ := lift _ _ l
      exact ⟨y,hy,.inl eq⟩
    by_cases r : restrictions M.row T i ∈ Submodule.span K (restrictions M.row T '' D)
    · obtain ⟨y,hy,eq⟩ := lift _ _ r
      exact ⟨y,hy,.inr eq⟩
    have off : i ∉ D := fun hi ↦ l (Submodule.subset_span ⟨i,hi,rfl⟩)
    have bigger := maximal (insert i D) ⟨left.insert l,right.insert r⟩
    rw [Set.ncard_insert_of_notMem off] at bigger
    omega
  choose y hy exactOn using all
  let B := Matrix.of fun i ↦ -(y i)
  refine ⟨B,(rank_bound (U := U) (fun i ↦ U.neg_mem (hy i))).trans dim,?_⟩
  intro i
  rcases exactOn i with l|r
  · exact .inl fun v hv ↦ by simp [B,l v hv]
  exact .inr fun v hv ↦ by simp [B,r v hv]

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
