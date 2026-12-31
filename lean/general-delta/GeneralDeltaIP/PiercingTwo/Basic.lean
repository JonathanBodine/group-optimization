import GeneralDeltaChallenges.PiercingTwo
import GeneralDeltaIP.PiercingWeighted.Basic
import GeneralDeltaIP.PiercingLight.Results
import GeneralDeltaIP.PiercingPrices.Results

/-! # Fractional weights and the two sets of left endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {I J P Q : Type} {a b k m n r : ℕ}

theorem weighted : Weighted := weighted_of_light light

private theorem later [LinearOrder P] {u v w x y : P} (hx : x ∈ Set.Icc u v)
    (hy : x ∈ Set.Icc w y) : u ∈ Set.Icc w y ∨ w ∈ Set.Icc u v := by
  rcases le_total u w with h|h
  · exact .inr ⟨h,hy.1.trans hx.2⟩
  exact .inl ⟨h,hx.1.trans hy.2⟩

theorem firstPoints : FirstPoints := by
  rintro I P Q _ _ a b c d i j ⟨z,xi,xj⟩
  cases z with
  | inl x =>
    simp [pair] at xi xj
    rcases later (show x ∈ Set.Icc (a i) (b i) from xi)
        (show x ∈ Set.Icc (a j) (b j) from xj) with h|h
    · exact .inl ⟨_,mem_insert_self _ _,.inl ⟨_,h,rfl⟩⟩
    exact .inr ⟨_,mem_insert_self _ _,.inl ⟨_,h,rfl⟩⟩
  | inr x =>
    simp [pair] at xi xj
    rcases later (show x ∈ Set.Icc (c i) (d i) from xi)
        (show x ∈ Set.Icc (c j) (d j) from xj) with h|h
    · exact .inl ⟨_,mem_insert_of_mem (mem_singleton_self _),.inr ⟨_,h,rfl⟩⟩
    exact .inr ⟨_,mem_insert_of_mem (mem_singleton_self _),.inr ⟨_,h,rfl⟩⟩

theorem twoOrders_of_heavy (heavy : Heavy) : TwoOrders := by
  intro I P Q _ _ _ _ _ a b c d k left right pack
  let F := pair a b c d
  have present (i) : (F i).Nonempty :=
    ⟨.inl (a i),.inl ⟨_,⟨le_rfl,left i⟩,rfl⟩⟩
  have bound := weighted F _ 2 k present (firstPoints a b c d) (by simp) pack
  obtain ⟨u,pos,total,pay⟩ := prices _ _ bound
  let x := u ∘ Sum.inl
  let y := u ∘ Sum.inr
  obtain ⟨A,la,hit⟩ := heavy a b x left (fun _ ↦ pos _)
  obtain ⟨B,lb,touch⟩ := heavy c d y right (fun _ ↦ pos _)
  refine ⟨A,B,?_,?_⟩
  · rw [Fintype.sum_sum_type] at total
    have val : (∑ p, x p) + ∑ q, y q ≤ (↑(2*2*k) : ℚ) := total
    push_cast at val
    have le : (A.ncard : ℚ) + B.ncard ≤ 8*k := by linarith
    exact_mod_cast le
  intro i
  have meet : 1 ≤ mass x (Set.Icc (a i) (b i)) + mass y (Set.Icc (c i) (d i)) := by
    simpa [F,x,y,mass,pair,Fintype.sum_sum_type] using pay i
  by_cases enough : 1 ≤ 2 * mass x (Set.Icc (a i) (b i))
  · exact .inl (hit i enough)
  exact .inr (touch i (by linarith))

end GroupOptimization.GeneralDeltaIP.Piercing
