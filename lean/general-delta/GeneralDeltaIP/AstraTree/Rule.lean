import GeneralDeltaIP.AstraTree.Pad

/-! # Replacement and aggregation of three interface tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module
open scoped BigOperators

variable {n m W b c : ℕ} {L : Space n} {a : Vec ℚ n} {S A B C : Mask n}
  {x y z l u : Vec ℤ n} {Q : Mat ℤ m n}

namespace Partition

variable (h : Partition S A B C)

include h

theorem parts : A ⊆ S ∧ B ⊆ S ∧ C ⊆ S := by rw [h.cover]; grind

theorem separate (i : Fin n) : (i ∈ A → i ∉ B ∧ i ∉ C) ∧
    (i ∈ B → i ∉ A ∧ i ∉ C) ∧ (i ∈ C → i ∉ A ∧ i ∉ B) := by
  have a : i ∈ A → i ∉ B := fun hi ↦ Finset.disjoint_left.mp h.ab hi
  have b : i ∈ A → i ∉ C := fun hi ↦ Finset.disjoint_left.mp h.ac hi
  have c : i ∈ B → i ∉ C := fun hi ↦ Finset.disjoint_left.mp h.bc hi
  tauto

theorem split (v : Vec ℤ n) : pad S v = pad A v + pad B v + pad C v := by
  ext i
  obtain ⟨a,b,c⟩ := h.separate i
  rw [h.cover]
  by_cases ha : i ∈ A
  · simp [ha,(a ha).1,(a ha).2]
  by_cases hb : i ∈ B
  · simp [hb,ha,(b hb).2]
  by_cases hc : i ∈ C <;> simp [ha,hb,hc]

theorem concat (p : Point L a A l u x) (b : Point L a B l u y)
    (c : Point L a C l u z) :
    pad S (x+y+z) = x+y+z ∧ InBox S l u (x+y+z) := by
  constructor
  · refine pad_eq.mpr fun j hj ↦ ?_
    have hA : j ∉ A := fun e ↦ hj (h.parts.1 e)
    have hB : j ∉ B := fun e ↦ hj (h.parts.2.1 e)
    have hC : j ∉ C := fun e ↦ hj (h.parts.2.2 e)
    simp [pad_eq.mp p.known j hA,pad_eq.mp b.known j hB,pad_eq.mp c.known j hC]
  intro j hj
  rw [h.cover,Finset.mem_union,Finset.mem_union] at hj
  obtain ⟨p₁,q,r⟩ := h.separate j
  rcases hj with (e|e)|e
  · simpa [pad_eq.mp b.known j (p₁ e).1,pad_eq.mp c.known j (p₁ e).2] using p.2 j e
  · simpa [pad_eq.mp p.known j (q e).1,pad_eq.mp c.known j (q e).2] using b.2 j e
  · simpa [pad_eq.mp p.known j (r e).1,pad_eq.mp b.known j (r e).2] using c.2 j e

end Partition

namespace Box

variable {J : Box} {S A B C : J.Side} {x y z : J.X}

theorem key_refl (J : Box) (x : J.X) : J.key x x := ⟨Same.refl _ _,rfl⟩

theorem key_symm (h : J.key x y) : J.key y x := ⟨h.1.symm,h.2.symm⟩

theorem key_trans (h : J.key x y) (k : J.key y z) : J.key x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem tag_add (J : Box) (x y : J.X) : J.tag (x+y) = J.tag x + J.tag y := by
  simp [tag,evaluate,add_smul,Finset.sum_add_distrib]

theorem key_add {s t : J.X} (h : J.key x y) (k : J.key s t) : J.key (x+s) (y+t) :=
  ⟨h.1.add k.1,by rw [tag_add,tag_add,h.2,k.2]⟩

theorem price_add (J : Box) (x y : J.X) : J.price (x+y) = J.price x + J.price y :=
  dotProduct_add ..

variable {X Y Z T : J.Table}

theorem joined (h : Partition S A B C)
    (a : J.Good A X) (b : J.Good B Y) (c : J.Good C Z)
    (d : J.Best (J.candidates S X Y Z) T) : J.Good S T := by
  refine ⟨fun i ↦ ?_,d.labels,d.unique,fun x hx ↦ ?_⟩
  · obtain ⟨f,j,k,m,eq⟩ := d.valid i
    exact ⟨f,eq.symm ▸ (h.concat (a.valid j) (b.valid k) (c.valid m)).2⟩
  have fx : Point J.I.space J.I.a.val S J.l J.u x := hx
  obtain ⟨i,ei,hi⟩ := a.covers _ (fx.shrink h.parts.1)
  obtain ⟨j,ej,hj⟩ := b.covers _ (fx.shrink h.parts.2.1)
  obtain ⟨k,ek,hk⟩ := c.covers _ (fx.shrink h.parts.2.2)
  let v := (X.row i).x + (Y.row j).x + (Z.row k).x
  have eq : pad A x + pad B x + pad C x = x := (h.split x).symm.trans fx.known
  have ky : J.key x v := eq ▸ key_add (key_add ei ej) ek
  have better : J.price x ≤ J.price v := by
    have t := add_le_add (add_le_add hi hj) hk
    rwa [← price_add,← price_add,← price_add,← price_add,eq] at t
  have hy := (h.concat (a.valid i) (b.valid j) (c.valid k)).1
  have fv := fx.1.replace (w := intVec ℚ v) (by rw [pad_cast,show pad S v = v from hy]) ky.1
  obtain ⟨p,e,u⟩ := d.covers v ⟨fv,i,j,k,rfl⟩
  exact ⟨p,key_trans ky e,better.trans u⟩

end Box

theorem tableRule : TableRule :=
  ⟨fun _ _ _ _ _ h _ _ _ _ ↦ Box.joined h,
    fun _ _ h ↦ ⟨fun _ _ ↦ same_equations h,fun _ _ _ ↦ complete h⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Shore
