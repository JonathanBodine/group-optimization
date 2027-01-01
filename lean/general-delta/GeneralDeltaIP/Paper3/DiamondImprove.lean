import GeneralDeltaIP.Paper3.DiamondCut

/-!
# Strict improvement at a small directed separator
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}

def flip (u : Bits (Place n)) (X : Set (Place n)) : Bits (Place n) :=
  fun v ↦ if v ∈ X then u v + 1 else u v

def arrows (w : Bits (Tile n)) (u : Bits (Place n)) (p q : Place n) : Prop :=
  ∃ e, fitted w u e ∧ entry e = p ∧ exit e = q

def Pack (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  ∃ D : Fin (m+1) → Set (Place n), TrackNet.pack (arrows w u) (front n) (back n) D

theorem changed {a b c : ZMod 2} (bad : ¬ a + b = c) : a + 1 + b = c :=
  (by decide : ∀ a b c : ZMod 2, ¬ a + b = c → a + 1 + b = c) a b c bad

theorem delta (bound : entry e ∈ X → exit e ∉ X → fitted w u e →
    entry e ∈ K ∨ exit e ∈ K) :
    bit X (entry e) - bit X (exit e) - 2 * (bit K (entry e) + bit K (exit e)) ≤
      (if fitted w (flip u X) e then (1:ℤ) else 0) -
        (if fitted w u e then 1 else 0) := by
  have non : 0 ≤ bit K (entry e) := by unfold bit; split <;> simp
  have non' : 0 ≤ bit K (exit e) := by unfold bit; split <;> simp
  by_cases h : entry e ∈ X
  · by_cases h' : exit e ∈ X
    · have eq : fitted w (flip u X) e ↔ fitted w u e := by
        have swap (a b : ZMod 2) : a + 1 + (b + 1) = a + b := by
          rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
        simp [fitted,flip,h,h',swap]
      rw [if_congr eq rfl rfl,sub_self,show bit X (entry e) = 1 from ite_eq_left h,
        show bit X (exit e) = 1 from ite_eq_left h']
      omega
    rw [show bit X (entry e) = 1 from ite_eq_left h,show bit X (exit e) = 0 from ite_eq_right h']
    by_cases good : fitted w u e
    · rcases bound h h' good with hk|hk
      · have : bit K (entry e) = 1 := ite_eq_left hk
        split_ifs <;> omega
      have : bit K (exit e) = 1 := ite_eq_left hk
      split_ifs <;> omega
    have ok : fitted w (flip u X) e := by
      simp only [fitted,flip,h,h',ite_true,ite_false]
      exact changed good
    simp only [ite_eq_left ok,ite_eq_right good]
    omega
  rw [show bit X (entry e) = 0 from ite_eq_right h]
  by_cases h' : exit e ∈ X
  · rw [show bit X (exit e) = 1 from ite_eq_left h']
    split_ifs <;> omega
  have eq : fitted w (flip u X) e ↔ fitted w u e := by simp [fitted,flip,h,h']
  rw [if_congr eq rfl rfl,sub_self,show bit X (exit e) = 0 from ite_eq_right h']
  omega

theorem improves (width : 8*m < n)
    (split : TrackNet.Split (arrows w u) (front n) (back n) A B)
    (small : (A ∩ B).ncard ≤ m) :
    score w u < score w (flip u (A \ back n)) := by
  let X := A \ back n
  have first : front n ⊆ X := by
    intro p hp
    have : p.1.val = 0 := hp
    exact ⟨split.first hp,fun eq ↦ by change p.1.val = 2*n at eq; omega⟩
  have last : Disjoint (back n) X := Set.disjoint_left.mpr fun _ l h ↦ h.2 l
  have bound (e : Tile n) : entry e ∈ X → exit e ∉ X → fitted w u e →
      entry e ∈ A ∩ B ∨ exit e ∈ A ∩ B := by
    intro inside outside ok
    by_cases bar : entry e ∈ B
    · exact Or.inl ⟨inside.1,bar⟩
    have m : exit e ∈ A := by
      by_contra miss
      exact split.forbid _ _ bar miss ⟨e,ok,rfl,rfl⟩
    exact Or.inr ⟨m,split.last (by_contra fun h ↦ outside ⟨m,h⟩)⟩
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun e _ ↦ delta (bound e))
  rw [Finset.sum_sub_distrib,gap X first last,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at sum
  have := charge entry start_inj (A ∩ B)
  have := charge exit end_inj (A ∩ B)
  change score w u < score w (flip u X)
  unfold score
  omega

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
