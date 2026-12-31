import GeneralDeltaChallenges.SurfaceShrink
import GeneralDeltaIP.ExteriorPin.Basic
import GeneralDeltaIP.TransportPlug.Results

/-! # Extending boundary coefficients across omitted contacts -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations PairRepair

private theorem extend_cyclic {k m : ℕ} (j : Fin (k+1) ↪o Fin (m+1))
    (s : Bits (Fin (k+1))) :
    ∃ w : Bits (Fin (m+1)), w ∘ j = s ∧
      ∀ x : Bits (Fin (m+1)), cyclic m x ⬝ᵥ w = cyclic k (x ∘ j) ⬝ᵥ s := by
  obtain ⟨p,spec⟩ := Exterior.groupGaps j
  let u : Bits (Fin (m+1)) := s ∘ p
  have read : u ∘ j = s := funext fun i ↦ congrArg s (spec.1 i).1
  let d := (Device.keep (Set.range j)ᶜ).comp (cyclic m)
  let f := (dotProductBilin (ZMod 2) (ZMod 2) s).comp
      ((cyclic k).comp (Replication.read (ZMod 2) j)) -
    (dotProductBilin (ZMod 2) (ZMod 2) u).comp (cyclic m)
  have eval (x : Bits (Fin (m+1))) :
      f x = cyclic k (x ∘ j) ⬝ᵥ s - cyclic m x ⬝ᵥ u := by
    rw [dotProduct_comm _ s,dotProduct_comm _ u]
    rfl
  have kill : ∀ x ∈ (⊤ : Space (Fin (m+1))), d x = 0 → f x = 0 := by
    intro x _ zero
    have pin : ∀ i ∉ Set.range j, cyclic m x i = 0 := by
      intro i hi
      have eq : (Set.range j)ᶜ.indicator (cyclic m x) i = 0 := congrFun zero i
      rwa [Set.indicator_of_mem (show i ∈ (Set.range j)ᶜ from hi)] at eq
    obtain ⟨y,hy⟩ := Exterior.integrate j p spec x pin
    have sel : x ∘ j = y := by
      rw [← hy]
      exact funext fun i ↦ congrArg y (spec.1 i).1
    rw [eval,sel,← hy,dotProduct_comm _ u,Exterior.readTable j p spec y u]
    change cyclic k y ⬝ᵥ s - (u ∘ j) ⬝ᵥ cyclic k y = 0
    rw [read,dotProduct_comm,sub_self]
  obtain ⟨v,hv⟩ := Transport.descendDot ⊤ d f kill
  refine ⟨Device.keep (Set.range j)ᶜ v + u,?_,?_⟩
  · funext i
    change (Set.range j)ᶜ.indicator v (j i) + u (j i) = s i
    rw [Set.indicator_of_notMem (show j i ∉ (Set.range j)ᶜ from fun h ↦ h ⟨i,rfl⟩),
      zero_add]
    exact congrFun read i
  intro x
  have eq : cyclic m x ⬝ᵥ Device.keep (Set.range j)ᶜ v = d x ⬝ᵥ v := by
    apply Finset.sum_congr rfl
    intro i _
    change cyclic m x i * (Set.range j)ᶜ.indicator v i =
      (Set.range j)ᶜ.indicator (cyclic m x) i * v i
    by_cases hi : i ∈ Set.range j <;> simp [hi]
  rw [dotProduct_add,eq,← hv x Submodule.mem_top,eval,sub_add_cancel]

theorem extend : Extend := by
  intro E V _ m n k a b H p y j z s t bal
  obtain ⟨w,read,eval⟩ := extend_cyclic j s
  refine ⟨w,?_,read⟩
  intro x
  rw [eval]
  exact bal x

end GroupOptimization.GeneralDeltaIP.Surface
