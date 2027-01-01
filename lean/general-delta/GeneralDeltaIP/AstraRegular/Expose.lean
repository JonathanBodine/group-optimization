import GeneralDeltaIP.AstraRegular.Pivot

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Lower

open Matrix SignedSums
open scoped Classical

variable {p q : ℕ} {X Y : Type}
    {D : Matrix (Fin p) X ℤ} {C : Matrix (Fin p) Y ℤ} {E : Matrix (Fin q) Y ℤ}

private theorem sign {z : ℤ} (t : Polyhedra.Ternary z) (n : z ≠ 0) : IsUnit z := by
  unfold Polyhedra.Ternary at t
  rw [Int.isUnit_iff]
  omega

private theorem along (P : PathMinor E) (tu : (fromBlocks D C 0 E).IsTotallyUnimodular)
    (u v : Fin p → ℤ) (x y : Y → ℤ) (val : ∀ i j, C i j = u i * x j + v i * y j)
    (a : IsUnit (x (P.col 0))) (stop : ∀ j, j ≠ 0 → j ≠ Fin.last _ →
      x (P.col j) = 0 ∧ y (P.col j) = 0)
    (left : y (P.col 0) = 0) (right : x (P.col (Fin.last _)) = 0)
    (l : Fin (P.length + 1)) :
    ∃ R T, Relation.ReflTransGen step (fromBlocks D C 0 E) (fromBlocks D R 0 T) ∧
      (fromBlocks D R 0 T).IsTotallyUnimodular ∧
      (∃ z : ℤ, IsUnit z ∧ ∀ i, R i (P.col l) = z * u i + y (P.col l) * v i) ∧
      (∀ j, l < j → ∀ i, R i (P.col j) = C i (P.col j)) ∧
      ∀ t, l ≤ Fin.castSucc t → T (P.row t) = E (P.row t) := by
  induction l using Fin.induction with
  | zero =>
    exact ⟨C,E,.refl,tu,⟨_,a,fun i ↦ by rw [val,mul_comm (u i),mul_comm (v i)]⟩,
      fun _ _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  | succ l ih =>
    obtain ⟨R,T,seq,full,⟨z,hz,now⟩,future,rows⟩ := ih
    have inc : l.castSucc < l.succ := Fin.castSucc_lt_succ
    have eq := rows l le_rfl
    have unit : IsUnit (T (P.row l) (P.col l.castSucc)) := by rw [eq]; exact P.leftUnit l
    obtain ⟨R',T',one,new,update,keep⟩ := exchange full (P.row l) (P.col l.castSucc) unit.ne_zero
    refine ⟨R',T',seq.tail one,new,?_,?_,?_⟩
    · have yl : y (P.col l.castSucc) = 0 := by
        by_cases f : l.castSucc = 0
        · rwa [f]
        exact (stop _ f (Fin.castSucc_ne_last l)).2
      have xn : x (P.col l.succ) = 0 := by
        by_cases f : l.succ = Fin.last _
        · rwa [f]
        exact (stop _ (Fin.succ_ne_zero l) f).1
      refine ⟨-(z * E (P.row l) (P.col l.castSucc) * E (P.row l) (P.col l.succ)),
        ((hz.mul (P.leftUnit l)).mul (P.rightUnit l)).neg,fun i ↦ ?_⟩
      rw [update,eq,now,future _ inc,val,yl,xn]
      ring
    · intro j hj i
      rw [update,eq,P.off l j (by omega) (by omega),mul_zero,sub_zero,future _ (by omega)]
    intro t ht
    have inc' : t.castSucc < t.succ := Fin.castSucc_lt_succ
    have old := rows t (by omega)
    rw [keep _ (by rw [old]; exact P.off t _ (by omega) (by omega)),old]

private theorem orient (u v : Fin p → ℤ) (z w : ℤ) (hz : IsUnit z) (hw : IsUnit w)
    (j : Y) (col : ∀ i, C i j = z * u i + w * v i) :
    ∃ (a η : ℤˣ), ∀ i, C i j = (a : ℤ) * (u i + (η : ℤ) * v i) := by
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨b,rfl⟩ := hw
  refine ⟨a,a⁻¹*b,fun i ↦ ?_⟩
  rw [col,mul_add,← mul_assoc (a : ℤ),← Units.val_mul,mul_inv_cancel_left]

theorem expose : Expose := by
  intro m r A M X B ground S hv hs U V eq tern
  have val (i j) : B.C i j = U i 0 * V 0 j + U i 1 * V 1 j := by
    rw [eq,Matrix.mul_apply,Fin.sum_univ_two]
  let red := {j | V 0 j ≠ 0}
  let blue := {j | V 1 j ≠ 0}
  by_cases hit : ∃ j, j ∈ red ∧ j ∈ blue
  · obtain ⟨j,hj,hj'⟩ := hit
    refine ⟨_,_,.refl,B.tu,j,orient (C := B.C) (U.col 0) (U.col 1) _ _
      (sign (tern 0 j) hj) (sign (tern 1 j) hj') j ?_⟩
    intro i
    rw [val,mul_comm (U i 0),mul_comm (U i 1)]
    rfl
  let T : SignedSums.CutBlocks A M X :=
    ⟨B.topSize,B.bottomSize,B.D,B.C,B.E,B.xBasis,B.yBasis,B.d_units,B.c_zero,B.e_units,
      B.tu,B.groundRank,B.ranks,B.cutRank,B.kernel,B.binary_kernel⟩
  have dis : Disjoint red blue := Set.disjoint_left.mpr fun j a b ↦ hit ⟨j,a,b⟩
  obtain ⟨P,h₁,h₂,rest⟩ := right_colored_path T ground hv hs red blue dis (U.col 0) (U.col 1)
    (V 0) (V 1)
    (fun j hj i ↦ by change B.C i j = U i 0 * V 0 j; rw [val,show V 1 j = 0 from
      not_not.mp hj,mul_zero,add_zero])
    (fun j hj i ↦ by change B.C i j = U i 1 * V 1 j; rw [val,show V 0 j = 0 from
      not_not.mp hj,mul_zero,zero_add])
  obtain ⟨R,H,seq,tu,⟨z,hz,col⟩,_,_⟩ := along P B.tu (U.col 0) (U.col 1) (V 0) (V 1)
    val (sign (tern 0 _) h₁) (fun j a b ↦
      ⟨not_not.mp (rest j a b).1,not_not.mp (rest j a b).2⟩)
    (not_not.mp (Set.disjoint_left.mp dis h₁))
    (not_not.mp (Set.disjoint_right.mp dis h₂)) (Fin.last _)
  exact ⟨R,H,seq,tu,_,orient (C := R) (U.col 0) (U.col 1) _ _
    hz (sign (tern 1 _) h₂) _ col⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Lower
