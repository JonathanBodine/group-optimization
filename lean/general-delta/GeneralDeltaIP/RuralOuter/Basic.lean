import GeneralDeltaChallenges.RuralPeel
import GeneralDeltaIP.RuralStart.Results
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Moving at most two newly exposed ends back to the old rim -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem prefixChoice (p : Fin (m+2) → V) (w : Fin n → V)
    (walk : Walk a b H p) (i j : Fin ((m+2)+n)) (ij : i < j)
    (k : Fin n) (jk : j < k.natAdd (m+2)) :
    let r := ring (p 0) (p (Fin.last (m+1))) w
    let f := Fin.append p w
    let L := f '' Set.Iio (k.natAdd (m+2))
    ∃ u v P Q, u < v ∧ v < k.succ.succ ∧ P ⊆ L ∧ Q ⊆ L ∧
      Tied a b H P ∧ Tied a b H Q ∧ r u ∈ P ∧ r v ∈ Q ∧ f i ∈ P ∧ f j ∈ Q ∧
      (Injective f → Disjoint P Q) := by
  intro r f L
  have hit (t) (lt : t < k.natAdd (m+2)) : f t ∈ L := ⟨t,lt,rfl⟩
  have inside (d e : Fin (m+2)) : p '' Set.Icc d e ⊆ L := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x.castAdd n,show x.castAdd n < k.natAdd (m+2) by
      change x.val < m + 2 + k.val
      omega,Fin.append_left _ _ _⟩
  have point (x : V) : Tied a b H {x} := by
    intro _ _ y hy z hz
    rw [Set.mem_singleton_iff.mp hy,Set.mem_singleton_iff.mp hz]
  have fst (i : Fin (m+2)) := traceWalk a b H _ p walk 0 i (Fin.zero_le _)
  have split (i j : Fin (m+2)) (lt : i < j) :
      Disjoint (p '' Set.Icc 0 i) (p '' Set.Icc j (Fin.last (m+1))) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact (not_le_of_gt lt) (hy.1.trans ((walk.1 eq).le.trans hx.2))
  have left (i : Fin (m+2)) : f (i.castAdd n) = p i := Fin.append_left _ _ _
  have right (i : Fin n) : f (i.natAdd (m+2)) = w i := Fin.append_right _ _ _
  have tail (j : Fin n) : r j.succ.succ = w j := by simp [r,ring]
  have first : r 0 = p 0 := by simp [r,ring]
  have head : r (0 : Fin (n+1)).succ = p (Fin.last (m+1)) := by simp [r,ring]
  have shift (u v : Fin n) (uv : u.natAdd (m+2) < v.natAdd (m+2)) :
      u.succ.succ < v.succ.succ := by
    change m+2+u.val < m+2+v.val at uv
    change u.val+1+1 < v.val+1+1
    omega
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      refine ⟨0,(0 : Fin (n+1)).succ,_,_,Fin.succ_pos _,
        Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _),inside 0 i,inside j (Fin.last (m+1)),
        fst i,traceWalk _ _ _ _ p walk j _ (Fin.le_last _),
        ⟨0,Set.left_mem_Icc.mpr (Fin.zero_le _),first.symm⟩,
        ⟨_,Set.right_mem_Icc.mpr (Fin.le_last _),head.symm⟩,
        ⟨_,Set.right_mem_Icc.mpr (Fin.zero_le _),(left i).symm⟩,
        ⟨_,Set.left_mem_Icc.mpr (Fin.le_last _),(left j).symm⟩,fun _ ↦ split i j ij⟩
    | right j =>
      refine ⟨0,j.succ.succ,_,_,Fin.succ_pos _,shift j k jk,inside 0 i,
        Set.singleton_subset_iff.mpr (hit _ jk),fst i,point _,
        ⟨0,Set.left_mem_Icc.mpr (Fin.zero_le _),first.symm⟩,
        (tail j).trans (right j).symm,
        ⟨_,Set.right_mem_Icc.mpr (Fin.zero_le _),(left i).symm⟩,rfl,?_⟩
      intro inj
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,_,rfl⟩ (eq : p x = _)
      have hh := congrArg Fin.val (inj ((left x).trans eq))
      change x.val = m + 2 + j.val at hh
      omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      change m + 2 + i.val < j.val at ij
      omega
    | right j =>
      refine ⟨i.succ.succ,j.succ.succ,_,_,shift i j ij,
        shift j k jk,
        Set.singleton_subset_iff.mpr (hit _ (ij.trans jk)),Set.singleton_subset_iff.mpr (hit _ jk),
        point _,point _,(tail i).trans (right i).symm,(tail j).trans (right j).symm,
        rfl,rfl,fun inj ↦ Set.disjoint_singleton.mpr (inj.ne ij.ne)⟩

end GroupOptimization.GeneralDeltaIP.Rural
