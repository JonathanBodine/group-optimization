import GeneralDeltaChallenges.PathCube
import GeneralDeltaIP.PathCubeSize.Results
import GroupOptimization.TU.NetworkMatrices

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ}

private theorem profiles (T : TreeEdges r) (P : ColumnPairs r n) (tree : T.Tree) :
    ∃ X : Finset (Bits r), Shape univ X ∧
      ∀ j, link X (((pathMatrix T P).map (Int.castRingHom (ZMod 2))).col j) := by
  let f : Fin (r+1) → Bits r := fun v i ↦
    (cutMatrix T i v : ZMod 2) - (cutMatrix T i 0 : ZMod 2)
  let X := univ.image f
  have mem (v) : f v ∈ X := mem_image_of_mem _ (mem_univ v)
  have path {s : ℕ} (G : ColumnPairs r s) (j : Fin s) :
      link X (((pathMatrix T G).map (Int.castRingHom (ZMod 2))).col j) := by
    refine ⟨f (G.tail j),mem _,f (G.head j),mem _,?_⟩
    funext i
    change (_ - _) - (_ - _) = ((cutMatrix T i (G.head j) - cutMatrix T i (G.tail j) : ℤ) : ZMod 2)
    rw [Int.cast_sub]
    abel
  have self : pathMatrix T T = 1 := by
    rw [← cut_mul_forest tree.1]
    ext i j
    simp [Matrix.mul_apply,Digraph.incidence,mul_sub,sum_sub_distrib,mul_ite,pathMatrix,cutMatrix]
  refine ⟨X,⟨?_,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,path P⟩
  · have zero : f 0 = 0 := by funext i; simp [f]
    rw [← zero]
    exact mem 0
  · intro i _
    have step := path T i
    rw [self] at step
    convert step using 1
    funext j
    simp [oneBit,Matrix.one_apply]
  · simpa using (card_image_le : X.card ≤ (univ : Finset (Fin (r+1))).card)

private theorem witness (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (X : Finset (Bits r)) (shape : Shape univ X) (edges : ∀ j, link X (Y.col j)) :
    IsPath Y := by
  have count : Fintype.card (Fin (r+1)) = Fintype.card ↥X := by
    rw [Fintype.card_fin,Fintype.card_coe]
    simpa using ((size univ X ⟨0,shape.root⟩ shape.steps).antisymm shape.size)
  let e := Fintype.equivOfCardEq count
  let M : Matrix (Fin r) (Fin (r+1)) (ZMod 2) := Matrix.of fun i v ↦ (e v).val i
  let o := e.symm ⟨0,shape.root⟩
  have zero (i) : M i o = 0 := by simp [M,o]
  have realize {s : ℕ} (Y' : Matrix (Fin r) (Fin s) (ZMod 2)) (mem : ∀ j, link X (Y'.col j)) :
      ∃ G : ColumnPairs r s, M * G.incidence.map (Int.castRingHom (ZMod 2)) = Y' := by
    unfold link at mem
    choose x hx y hy eq using mem
    let G : ColumnPairs r s :=
      ⟨fun j ↦ e.symm ⟨x j,hx j⟩,fun j ↦ e.symm ⟨y j,hy j⟩⟩
    refine ⟨G,?_⟩
    ext i j
    simpa [Matrix.mul_apply,Digraph.incidence,mul_sub,sum_sub_distrib,mul_ite,M,G]
      using congrFun (eq j) i
  obtain ⟨T,axis⟩ := realize (1 : Matrix (Fin r) (Fin r) (ZMod 2)) (by
    intro i
    have h : (1 : Matrix (Fin r) (Fin r) (ZMod 2)).col i = oneBit i := by
      funext j
      simp [oneBit,Matrix.one_apply]
    rw [h]
    exact shape.steps i (mem_univ _))
  obtain ⟨P,read⟩ := realize Y edges
  have tree : T.Tree := by
    apply (reduced_det_iff_tree T o).mp
    have inv : M.submatrix id o.succAbove *
        (T.reducedIncidence o).map (Int.castRingHom (ZMod 2)) = 1 := by
      rw [← axis]
      ext i j
      rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_succAbove
        (fun v ↦ M i v * (T.incidence.map (Int.castRingHom (ZMod 2))) v j) o]
      simp [zero,Digraph.reducedIncidence]
    have unit := congrArg Matrix.det inv
    rw [det_mul,det_one] at unit
    intro bad
    have z : ((T.reducedIncidence o).det : ZMod 2) = 0 := by rw [bad,Int.cast_zero]
    rw [Int.cast_det] at z
    change ((T.reducedIncidence o).map (Int.castRingHom (ZMod 2))).det = 0 at z
    rw [z,mul_zero] at unit
    exact zero_ne_one unit
  refine ⟨T,P,tree,?_⟩
  rw [← read,← incidence_mul_path (T := T) (G := P) ⟨tree.1,fun _ ↦ tree.2 _ _⟩,
    Matrix.map_mul,← Matrix.mul_assoc,axis,Matrix.one_mul]

theorem realization : Realization := by
  intro r n Y
  constructor
  · rintro ⟨T,P,tree,rfl⟩
    exact profiles T P tree
  · rintro ⟨X,shape,edges⟩
    exact witness Y X shape edges

end GroupOptimization.GeneralDeltaIP.PathCube
