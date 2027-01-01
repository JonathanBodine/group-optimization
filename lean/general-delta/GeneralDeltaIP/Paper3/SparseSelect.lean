import GeneralDeltaIP.Paper3.SparseUnits

/-!
# Two simultaneous lists of column differences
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

open Switch (both)

def Rich (A : I → Word K V) (S : Set V) :=
  ∃ X Y : Set V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
    Injective (restrictions A X) ∧ Injective (restrictions A Y)

theorem Units.comp {A : I → Word K V} {a : R → I} {x : R × Bool → V}
    (h : Units A a x) {b : J → R} (inj : Injective b) :
    Units A (a ∘ b) (x ∘ Prod.map b id) := by
  constructor
  · exact h.1.comp (inj.prodMap injective_id)
  intro i j
  change A (a (b i)) (x (b j,false)) - A (a (b i)) (x (b j,true)) ≠ 0 ↔ i = j
  simpa only [inj.eq_iff] using h.2 (b i) (b j)


theorem twoLists (R : Type) [Fintype R] (c : ℕ) :
    ∃ n : ℕ, ∀ {K I V W : Type} [Field K] [Fintype I] {C : Finset K}
      (A : I → Word K V) (B : I → Word K W),
      n ≤ Fintype.card I → Injective A → Injective B →
      values A C → values B C → C.card ≤ c →
        ∃ (a : R → I) (x : R × Bool → V) (y : R × Bool → W),
          Injective a ∧ Units A a x ∧ Units B a y := by
  obtain ⟨m,second⟩ := oneList (Fintype.card R) c
  obtain ⟨n,first⟩ := oneList m c
  refine ⟨n,?_⟩
  intro K I V W _ _ C A B size ai bi av bv cost
  obtain ⟨a,x,inj,ha⟩ := first A size ai av cost
  obtain ⟨b,y,inb,hb⟩ := second (B ∘ a) (by simp) (bi.comp inj) (fun i ↦ bv (a i)) cost
  let e := Fintype.equivFin R
  exact ⟨a ∘ b ∘ e,_,_,inj.comp (inb.comp e.injective),
    ha.comp (inb.comp e.injective),hb.comp e.injective⟩

theorem selection (R : Type) [Fintype R] (c : ℕ) :
    ∃ n : ℕ, ∀ {K I V : Type} [Field K] [Fintype I] {C : Finset K}
      (A : I → Word K V) (S : Set V), n ≤ Fintype.card I → Rich A S →
      (∀ i v, v ∈ S → A i v ∈ C) → C.card ≤ c →
      ∃ (a : R → I) (x y : R × Bool → V), Injective a ∧
        Units (A ∘ a) id x ∧ Units (A ∘ a) id y ∧
        Injective (both x y) ∧ Set.range (both x y) ⊆ S := by
  obtain ⟨n,extract⟩ := twoLists R c
  refine ⟨n,?_⟩
  rintro K I V _ _ C A S big ⟨X,Y,sx,sy,apart,ix,iy⟩ entries cost
  obtain ⟨a,x,y,ia,hx,hy⟩ := extract (restrictions A X) (restrictions A Y) big ix iy
    (fun i v ↦ entries i _ (sx v.property)) (fun i v ↦ entries i _ (sy v.property)) cost
  let l : R × Bool → V := Subtype.val ∘ x
  let r : R × Bool → V := Subtype.val ∘ y
  have il : Injective l := Subtype.val_injective.comp hx.1
  have ir : Injective r := Subtype.val_injective.comp hy.1
  have ne (i j) : l i ≠ r j := by
    intro eq
    have mem : l i ∈ Y := eq.symm ▸ (show r j ∈ Y from (y j).property)
    exact Set.disjoint_left.mp apart (x i).property mem
  refine ⟨a,l,r,ia,⟨il,hx.2⟩,⟨ir,hy.2⟩,?_,?_⟩
  · rintro ⟨(i|i),b⟩ ⟨(j|j),c⟩ h
    · exact congrArg (Prod.map (Sum.inl : R → R ⊕ R) id) (il (a₁ := (i,b)) (a₂ := (j,c)) h)
    · exact (ne (i,b) (j,c) h).elim
    · exact (ne (j,c) (i,b) h.symm).elim
    · exact congrArg (Prod.map (Sum.inr : R → R ⊕ R) id) (ir (a₁ := (i,b)) (a₂ := (j,c)) h)
  rintro _ ⟨⟨(i|i),b⟩,rfl⟩
  · exact sx (x (i,b)).property
  · exact sy (y (i,b)).property

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
