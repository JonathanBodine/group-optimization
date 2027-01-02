import GroupOptimization.DeltaModularIP.Shared.Rails.Center
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Faces

/-! # Side order and the two tips of a sampled gap -/

namespace GroupOptimization.DeltaModularIP.Shared.Rails

open SquareTest Records

private theorem side_lt {n : ℕ} {i j : Rim n} (lt : side i < side j) : i < j := by
  obtain ⟨⟨a,x⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp [side] at lt
  have bound := Nat.mul_le_mul_right (n+1) (show a.val+1 ≤ b.val from lt)
  rw [Nat.add_mul, one_mul] at bound
  change (slot a x).val < (slot b y).val
  rw [(rimLabels.2 a x).2.2, (rimLabels.2 b y).2.2]
  omega

theorem sides :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest in
    ∀ {I : Type} {m n : ℕ} (v : Fin m → I → Rim n), Orderly v →
      ∀ a b, together v a b → ∀ i j, side (v i a) = side (v j b) := by
  intro I m n v order a b both i j
  rcases lt_trichotomy (side (v i a)) (side (v j b)) with lt | eq | gt
  · apply (both.1 ?_).elim
    intro u w
    apply side_lt
    rwa [order.sideEq u i a, order.sideEq w j b]
  · exact eq
  · apply (both.2 ?_).elim
    intro w u
    apply side_lt
    rwa [order.sideEq u i a, order.sideEq w j b]

private theorem tip_bound {n : ℕ} (g : Gap n) (x : Bool) :
    (tip g false).val ≤ (tip g x).val ∧ (tip g x).val ≤ (tip g false).val + 1 := by
  cases x <;> simp [tip, (rimLabels.2 _ _).2.2, Nat.add_assoc]

theorem endpoints :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest in
    ∀ {m n : ℕ} (g : Fin m → Fin 3 → Gap n), 2 ≤ m → Orderly (ends g) →
      ∀ a x y, together (ends g) (a,x) (a,y) := by
  intro m n g large order a x y
  have no (u w : Bool) : ¬earlier (ends g) (a,u) (a,w) := by
    intro before
    have le (i j : Fin m) : ends g i (a,false) ≤ ends g j (a,false) := by
      have lo := (tip_bound (g i a) u).1
      have hi := (tip_bound (g j a) w).2
      have lt : (tip (g i a) u).val < (tip (g j a) w).val := before i j
      change (tip (g i a) false).val ≤ (tip (g j a) false).val
      omega
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    exact order.apart i j Nat.zero_lt_one (a,false) (a,false) (le_antisymm (le i j) (le j i))
  exact ⟨no x y, no y x⟩

end GroupOptimization.DeltaModularIP.Shared.Rails
