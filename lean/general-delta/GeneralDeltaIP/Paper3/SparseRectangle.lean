import GeneralDeltaIP.Paper3.SparseToggle
import GeneralDeltaIP.Paper3.SparseDiagonal

/-!
# Freezing two switchable tables on a rectangle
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

open Switch (Rect Axis both branch Ends)

private theorem constant_sample {C : Type} [Fintype C] [Nonempty C] (m : ℕ)
    (f : Fin (Fintype.card C * m) → C) :
    ∃ a : Fin m ↪o Fin (Fintype.card C * m), ∃ c, ∀ i, f (a i) = c := by
  have size : (univ : Finset C).card * m ≤
      (univ : Finset (Fin (Fintype.card C * m))).card := by simp
  obtain ⟨c,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  exact ⟨S.orderEmbOfFin num,c,fun i ↦ (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2⟩


theorem rectangle (m c : ℕ) (pos : 0 < m) :
    ∃ p q : ℕ, ∀ {K : Type} [Field K] {C : Finset K} (D : Table K p q),
      (∀ x i j, D x i j ∈ C) → C.card ≤ c →
      ∃ (a : Fin m → Fin p) (b : Fin m → Fin q) (X Y : Bool → Fin m → Fin m → K),
        Injective a ∧ Injective b ∧
        (∀ x i j l, D x (a i,b j) (.inl (a l)) = X x i l) ∧
        (∀ x i j l, D x (a i,b j) (.inr (b l)) = Y x j l) := by
  let p := Fintype.card (Bool → Fin m → Fin m → Fin (c+1)) * m
  let q := Fintype.card (Bool → Fin p → Fin p → Fin (c+1)) * m
  refine ⟨p,q,?_⟩
  intro K _ C D all size
  let g := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin (c+1)) by simp; omega))
  let code x i j := g ⟨D x i j,all x i j⟩
  obtain ⟨b,U,left⟩ := constant_sample m (fun j x i l ↦ code x (i,j) (.inl l))
  obtain ⟨a,Y,right⟩ := constant_sample m (fun i x j l ↦ code x (i,b j) (.inr (b l)))
  let o : Fin m := ⟨0,pos⟩
  refine ⟨a,b,fun x i l ↦ D x (a i,b o) (.inl (a l)),
    fun x j l ↦ D x (a o,b j) (.inr (b l)),a.injective,b.injective,?_,?_⟩
  · intro x i j l
    exact congrArg Subtype.val (g.injective (congrFun (congrFun (congrFun
      ((left j).trans (left o).symm) x) (a i)) (a l)))
  intro x i j l
  exact congrArg Subtype.val (g.injective (congrFun (congrFun (congrFun
    ((right i).trans (right o).symm) x) j) l))

def whole (X Y : Bool → Fin m → Fin m → K) (b c : Fin m → Bool)
    (i : Rect m m) : Word K (Axis m m) := Sum.elim (X (b i.1) i.1) (Y (c i.2) i.2)

theorem thin (m c : ℕ) (pos : 0 < m) :
    ∃ p q : ℕ, ∀ {E K : Type} [Field K] {U : Code K E} {C : Finset K},
      Palette U C → C.card ≤ c → Freely U p q →
      ∃ X Y : Bool → Fin m → Fin m → K, Flip X ∧ Flip Y ∧
        ∀ b d, sMinor U (frame (whole X Y b d)) := by
  obtain ⟨p,q,pick⟩ := rectangle m (c+1) pos
  refine ⟨p,q,?_⟩
  rintro E K _ U C pal size ⟨D,dx,dy,free⟩
  have all (x i j) : D x i j ∈ insert 0 C := by
    have m := free (fun _ ↦ x) (fun _ ↦ x)
    have e := Palette.entry (Palette.below pal m) i j
    cases j <;> exact e
  obtain ⟨a,b,X,Y,ha,hb,left,right⟩ := pick D all ((card_insert_le ..).trans (by omega))
  let o : Fin m := ⟨0,pos⟩
  refine ⟨X,Y,?_,?_,?_⟩
  · intro i j
    rw [← left true i o,← left false i o,dx]
    exact ha.eq_iff
  · intro i j
    rw [← right true o i,← right false o i,dy]
    exact hb.eq_iff
  intro u v
  let b' := extend a u (fun _ ↦ false)
  let c' := extend b v (fun _ ↦ false)
  let A := choice D (b' ∘ Prod.fst) (c' ∘ Prod.snd)
  have eq : (fun i j ↦ A (Prod.map a b i) (Sum.map a b j)) = whole X Y u v := by
    funext i j
    rcases i with ⟨i,j'⟩
    cases j <;> simp [A,choice,whole,b',c',ha.extend_apply,hb.extend_apply,left,right]
  rw [← eq]
  exact (free _ _).trans (unsigned (frameMinor A _ _ (ha.prodMap hb) (ha.sumMap hb)))

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
