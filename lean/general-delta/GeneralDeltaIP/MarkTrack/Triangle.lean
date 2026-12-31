import GeneralDeltaIP.MarkTrack.Slice

/-! # Cutting a pair interval once and using the two flanks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

namespace Layout

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}

theorem triangle {a b c : Fin 3} {X Y U : Set V} {B : Fin 3 → Set V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hx : B a ⊆ X ∧ X ⊆ R ∧ Joined G E X)
    (hy : B b ⊆ Y ∧ Y ⊆ R ∧ Joined G E Y)
    (hu : B c ⊆ U ∧ U ⊆ R ∧ Joined G E U)
    (xy : Disjoint X Y) (xu : Disjoint X U) (yu : Disjoint Y U)
    (e₁ : LinkSets G E X Y) (e₂ : LinkSets G E X U) (e₃ : LinkSets G E Y U) :
    Configuration G E R B := by
  let D : Fin 3 → Set V := fun j ↦ if j = a then X else if j = b then Y else U
  have all := (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ j : Fin 3, j = a ∨ j = b ∨ j = c) a b c ab ac bc
  have ha : D a = X := by simp [D]
  have hb : D b = Y := by simp [D,ab.symm]
  have hc : D c = U := by simp [D,ac.symm,bc.symm]
  have both (j k) (ne : j ≠ k) : Disjoint (D j) (D k) ∧ LinkSets G E (D j) (D k) := by
    rcases all j with rfl|rfl|rfl <;> rcases all k with rfl|rfl|rfl <;>
      try exact (ne rfl).elim
    · rw [ha,hb]; exact ⟨xy,e₁⟩
    · rw [ha,hc]; exact ⟨xu,e₂⟩
    · rw [hb,ha]; exact ⟨xy.symm,e₁.symm⟩
    · rw [hb,hc]; exact ⟨yu,e₃⟩
    · rw [hc,ha]; exact ⟨xu.symm,e₂.symm⟩
    rw [hc,hb]; exact ⟨yu.symm,e₃.symm⟩
  refine ⟨D,?_,fun j k ne ↦ (both j k ne).1,.inl fun j k ne ↦ (both j k ne).2⟩
  intro j
  rcases all j with rfl|rfl|rfl
  · rw [ha]; exact hx
  · rw [hb]; exact hy
  rw [hc]; exact hu

theorem split_interval {x y : ℕ} {I : Set ℕ} (line : Line G E l)
    (it : Interval m I) (hx : x ∈ I) (hy : y ∈ I) (lt : x < y) :
    Interval m (I ∩ Set.Iic x) ∧ Interval m (I ∩ Set.Ioi x) ∧
      Disjoint (I ∩ Set.Iic x) (I ∩ Set.Ioi x) ∧
      LinkSets G E (track l (I ∩ Set.Iic x)) (track l (I ∩ Set.Ioi x)) := by
  have mem := it.2 x hx y hy (x+1) (by omega) lt
  have adj := line.2 ⟨x,it.1 hx⟩ ⟨x+1,it.1 mem⟩ rfl
  refine ⟨⟨Set.inter_subset_left.trans it.1,?_⟩,⟨Set.inter_subset_left.trans it.1,?_⟩,
    Set.disjoint_left.mpr fun _ u v ↦ (not_lt_of_ge (Set.mem_Iic.mp u.2)) (Set.mem_Ioi.mp v.2),
    _,⟨_,⟨hx,Set.mem_Iic.mpr (le_refl x)⟩,rfl⟩,_,⟨_,⟨mem,Set.mem_Ioi.mpr (Nat.lt_succ_self x)⟩,rfl⟩,adj⟩
  · exact fun _ u _ v _ a b ↦ ⟨it.2 _ u.1 _ v.1 _ a b,Set.mem_Iic.mpr (b.trans (Set.mem_Iic.mp v.2))⟩
  exact fun _ u _ v _ a b ↦ ⟨it.2 _ u.1 _ v.1 _ a b,Set.mem_Ioi.mpr (lt_of_lt_of_le (Set.mem_Ioi.mp u.2) a)⟩

end Layout

end GroupOptimization.GeneralDeltaIP.Mark
