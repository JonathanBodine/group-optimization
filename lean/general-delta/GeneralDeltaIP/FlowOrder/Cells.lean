import GeneralDeltaIP.FlowOrder.Cross

/-! # Cutting at the first and last visit in each fine time interval

Inside one coarse block, a cell meeting two different fine intervals
is already contained in a single round-trip neighborhood. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def Uniform (A : Finset (Fin n)) (S : Finset (Finset (Fin n))) :=
  ∀ B ∈ S, ∀ x ∈ A, x ∈ B → A ⊆ B

theorem Uniform.sub {S : Finset (Finset (Fin n))} (h : Uniform A S) (sub : B ⊆ A) :
    Uniform B S := fun _ hc _ hx hb ↦ sub.trans (h _ hc _ (sub hx) hb)

theorem cells (T : Trace d) (pos : 0 < a) (bound : T.t T.last < (k:ℚ)/16)
    (count : T.t T.last / a < (l:ℚ)) :
    ∃ S : Finset (Finset (Fin n)), S.card ≤ 2*l ∧ (∀ B ∈ S, T.Cut k B) ∧
      ∀ A, Uniform A S → T.Small A a ∨ ∃ u, A ⊆ near d u := by
  let fine (i) := ⌊T.t i / a⌋₊
  have mono : Monotone fine := fun i j le ↦ Nat.floor_mono
    (div_le_div_of_nonneg_right (T.mono le) pos.le)
  let group j := (range (T.last+1)).filter fun i ↦ fine i = j
  let x j := (group j).sup id
  let y j := tip (group j)
  choose r lo hi cut using T.cut bound
  let B j := ball d false (T.x (x j)) (r false (T.x (x j)))
  let F j := ball d true (T.x (y j)) (r true (T.x (y j)))
  let S := (range l).image B ∪ (range l).image F
  refine ⟨S,?_,?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by simp [two_mul]))
  · intro U h
    rcases mem_union.mp h with b|f
    · obtain ⟨j,_,rfl⟩ := mem_image.mp b
      exact cut _ _
    obtain ⟨j,_,rfl⟩ := mem_image.mp f
    exact cut _ _
  intro A uni
  by_cases sm : T.Small A a
  · exact Or.inl sm
  unfold Small at sm
  push Not at sm
  obtain ⟨b,i,bi,j,bj,gap⟩ := sm
  have le : i ≤ j := le_of_not_gt fun bad ↦ by linarith [T.mono bad.le]
  have span : T.t j - T.t i ≤ 1/32 := by
    have lb := Nat.floor_le (show 0 ≤ 32*T.t i by linarith [T.nonneg i])
    have ub := Nat.lt_floor_add_one (32*T.t j)
    have eq : (⌊32*T.t i⌋₊ : ℚ) = ↑⌊32*T.t j⌋₊ := congrArg Nat.cast
      ((mem_filter.mp bi).2.2.trans (mem_filter.mp bj).2.2.symm)
    linarith
  have lt : fine i < fine j := by
    by_contra! bad
    have lb : (fine i:ℚ) ≤ T.t i / a := Nat.floor_le (div_nonneg (T.nonneg _) pos.le)
    have ub : T.t j / a < (fine j:ℚ) + 1 := Nat.lt_floor_add_one _
    have e : (fine j:ℚ) ≤ fine i := by exact_mod_cast bad
    have diff : 1 < (T.t j - T.t i) / a := (one_lt_div pos).mpr gap
    rw [sub_div] at diff
    linarith
  have gi : i ∈ group (fine i) := mem_filter.mpr ⟨(mem_filter.mp bi).1,rfl⟩
  have gj : j ∈ group (fine j) := mem_filter.mpr ⟨(mem_filter.mp bj).1,rfl⟩
  have iX : i ≤ x (fine i) := le_sup (f := id) gi
  have Yj : y (fine j) ≤ j := tip_le gj
  have XY : x (fine i) ≤ y (fine j) := by
    apply Finset.sup_le
    intro q hq
    have hy := (mem_filter.mp (tip_mem (show (group (fine j)).Nonempty from ⟨_,gj⟩))).2
    change fine (y (fine j)) = _ at hy
    exact le_of_not_gt fun bad ↦ lt.not_ge
      (hy.symm.le.trans ((mono bad.le).trans (mem_filter.mp hq).2.le))
  have jl : fine j < l := by
    have jj : j ≤ T.last := by have := mem_range.mp (mem_filter.mp bj).1; omega
    exact (Nat.floor_lt (div_nonneg (T.nonneg j) pos.le)).mpr
      ((div_le_div_of_nonneg_right (T.mono jj) pos.le).trans_lt count)
  have back : A ⊆ B (fine i) := by
    refine uni _ (mem_union_left _ (mem_image_of_mem B (mem_range.mpr (lt.trans jl))))
      _ (mem_filter.mp bi).2.1 ?_
    simp only [B,ball,mem_filter,mem_univ,true_and,Bool.false_eq_true,ite_false]
    linarith [T.cost _ _ iX,T.mono (XY.trans Yj),lo false (T.x (x (fine i)))]
  have front : A ⊆ F (fine j) := by
    refine uni _ (mem_union_right _ (mem_image_of_mem F (mem_range.mpr jl)))
      _ (mem_filter.mp bj).2.1 ?_
    simp only [F,ball,mem_filter,mem_univ,true_and,ite_true]
    linarith [T.cost _ _ Yj,T.mono (iX.trans XY),lo true (T.x (y (fine j)))]
  refine Or.inr ⟨T.x (x (fine i)),fun v hv ↦ mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
  · have f := front hv
    simp [F,ball] at f
    change y (fine j) ≤ j at Yj
    linarith [T.cost _ _ XY,T.mono iX,T.mono Yj,
      d.tri (T.x (x (fine i))) (T.x (y (fine j))) v,hi true (T.x (y (fine j)))]
  have f := back hv
  simp [B,ball] at f
  linarith [hi false (T.x (x (fine i)))]

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
