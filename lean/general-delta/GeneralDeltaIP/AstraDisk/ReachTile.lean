import GeneralDeltaIP.AstraDisk.BranchTrace

/-! # Grid connectivity on rectangles and around a square -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

lemma linked.symm (h : linked i j) : linked j i := Or.symm h

lemma linkedSet.union (l : linkedSet R) (r : linkedSet T) (m : (R ∩ T).Nonempty) :
    linkedSet (R ∪ T) := by
  obtain ⟨q,h,k⟩ := m
  intro P f i u pi j v
  have L := l P (fun i n j o ↦ f i (.inl n) j (.inl o))
  have R := r P (fun i n j o ↦ f i (.inr n) j (.inr o))
  have start := u.elim (fun n ↦ L i n pi q h) (fun n ↦ R i n pi q k)
  exact v.elim (L q h start j) (R q k start j)

lemma linkedSet.rect (row : ∀ i ∈ R, ∀ j ∈ R, (i.1,j.2) ∈ R)
    (hor : ∀ i ∈ R, ∀ j ∈ R, ∀ k, i.1 ≤ k → k ≤ j.1 → (k,i.2) ∈ R)
    (ver : ∀ i ∈ R, ∀ j ∈ R, ∀ k, i.2 ≤ k → k ≤ j.2 → (i.1,k) ∈ R) : linkedSet R := by
  intro P f i h pi j k
  have r : ∀ u ∈ R, ∀ v ∈ R, u.2 = v.2 → P u → P v := by
    intro u m v n e hu
    induction diff : (u.1.val-v.1.val)+(v.1.val-u.1.val) using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      rcases lt_trichotomy u.1.val v.1.val with l|l|l
      · let w : Squares _ := (⟨v.1.val-1,by omega⟩,u.2)
        have t : w ∈ R := hor u m v n _ (by change u.1.val ≤ v.1.val-1; omega)
          (by change v.1.val-1 ≤ v.1.val; omega)
        exact f w t v n (.inl (.inl ⟨by simp [w]; omega,e⟩))
          (ih _ (by simp only [w]; omega) w t rfl rfl)
      · exact (show u = v from Prod.ext (Fin.ext l) e) ▸ hu
      let w : Squares _ := (⟨v.1.val+1,by omega⟩,v.2)
      have t : w ∈ R := hor v n u m _ (by change v.1.val ≤ v.1.val+1; omega)
        (by change v.1.val+1 ≤ u.1.val; omega)
      exact f w t v n (.inr (.inl ⟨rfl,rfl⟩))
        (ih _ (by simp only [w]; omega) w t e rfl)
  have c : ∀ u ∈ R, ∀ v ∈ R, u.1 = v.1 → P u → P v := by
    intro u m v n e hu
    induction diff : (u.2.val-v.2.val)+(v.2.val-u.2.val) using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      rcases lt_trichotomy u.2.val v.2.val with l|l|l
      · let w : Squares _ := (u.1,⟨v.2.val-1,by omega⟩)
        have t : w ∈ R := ver u m v n _ (by change u.2.val ≤ v.2.val-1; omega)
          (by change v.2.val-1 ≤ v.2.val; omega)
        exact f w t v n (.inl (.inr ⟨e,by simp [w]; omega⟩))
          (ih _ (by simp only [w]; omega) w t rfl rfl)
      · exact (show u = v from Prod.ext e (Fin.ext l)) ▸ hu
      let w : Squares _ := (v.1,⟨v.2.val+1,by omega⟩)
      have t : w ∈ R := ver v n u m _ (by change v.2.val ≤ v.2.val+1; omega)
        (by change v.2.val+1 ≤ u.2.val; omega)
      exact f w t v n (.inr (.inr ⟨rfl,rfl⟩))
        (ih _ (by simp only [w]; omega) w t e rfl)
  exact c _ (row j k i h) j k rfl (r i h _ (row j k i h) rfl pi)

namespace Tile

lemma linkedCore (s : Tile m) : linkedSet s.core := by
  apply linkedSet.rect <;> simp only [core,mem_ofPred_eq,Fin.le_def] <;> intros <;> omega

lemma linkedOutside (s : Tile m) : linkedSet s.cellsᶜ := by
  let L : Set (Squares m) := {q | q.1.val < s.x}
  let R : Set (Squares m) := {q | s.x+s.size < q.1.val}
  let D : Set (Squares m) := {q | q.2.val < s.y}
  let U : Set (Squares m) := {q | s.y+s.size < q.2.val}
  have eq : s.cellsᶜ = L ∪ D ∪ R ∪ U := by
    ext q
    simp only [cells,band,mem_compl_iff,mem_ofPred_eq,mem_union,L,R,D,U]
    omega
  have l : linkedSet L := by
    apply linkedSet.rect <;> simp only [L,mem_ofPred_eq,Fin.le_def] <;> intros <;> omega
  have r : linkedSet R := by
    apply linkedSet.rect <;> simp only [R,mem_ofPred_eq,Fin.le_def] <;> intros <;> omega
  have u : linkedSet U := by
    apply linkedSet.rect <;> simp only [U,mem_ofPred_eq,Fin.le_def] <;> intros <;> omega
  have d : linkedSet D := by
    apply linkedSet.rect <;> simp only [D,mem_ofPred_eq,Fin.le_def] <;> intros <;> omega
  rw [eq]
  have := s.right
  exact ((l.union d ⟨(⟨0,by omega⟩,⟨0,by omega⟩),s.left,s.low⟩).union r
    ⟨(⟨_,s.right⟩,⟨0,by omega⟩),.inr s.low,Nat.lt_succ_self _⟩).union u
    ⟨(⟨0,by omega⟩,⟨_,s.high⟩),.inl (.inl s.left),Nat.lt_succ_self _⟩

end Tile

end GroupOptimization.GeneralDeltaIP.Astra.Disk
