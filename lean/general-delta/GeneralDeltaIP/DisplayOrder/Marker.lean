import GeneralDeltaChallenges.BagPacking

/-! # Constant binary readings on a marker triple -/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Assembly GroupConstrainedIP StarRefinement Matrix
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k}

private theorem reduce_rows {r : ℕ} (A : Matrix (Fin r) (Fin e) ℤ) {x : Fin e → ℤ}
    (h : A.map (Int.castRingHom ℤ) *ᵥ x = 0) :
    A.map (Int.castRingHom (ZMod 2)) *ᵥ (fun i ↦ (x i : ZMod 2)) = 0 := by
  have hz : A *ᵥ x = 0 := by simpa using h
  funext i
  exact ((Int.castRingHom (ZMod 2)).map_mulVec A x i).symm.trans (by simp [hz])

theorem reduceKernel (D : Display e) {x : Fin e → ℤ} (h : Kernel D x) :
    Kernel D (fun i ↦ (x i : ZMod 2)) := by
  cases D with
  | graphic _ G => exact reduce_rows G.incidence h
  | matrix _ A => exact reduce_rows A h
  | cographic _ G =>
    obtain ⟨p,hp⟩ := h
    exact ⟨fun i ↦ (p i : ZMod 2),fun i ↦ by simp [hp i]⟩

theorem tripleKernel (valid : S.Valid) (u : Fin b) (j : Fin k)
    (long : ¬ (S.slot u j).short) (a : ZMod 2) :
    Kernel (S.display u) ((S.slot u j).uses.indicator (fun _ ↦ a)) := by
  let X := (S.slot u j).uses
  let x := X.indicator (fun _ ↦ (a.val : ℤ))
  have h : Kernel (S.display u) x := by
    apply ((valid.line u j long).1 x (fun _ hi ↦ Set.indicator_of_notMem hi _)).mpr
    intro i hi l hl
    exact (Set.indicator_of_mem hi _).trans (Set.indicator_of_mem hl (fun _ ↦ (a.val : ℤ))).symm
  have eq : (fun i ↦ (x i : ZMod 2)) = X.indicator (fun _ ↦ a) := by
    funext i
    by_cases hi : i ∈ X <;> simp [x,hi]
  exact eq ▸ reduceKernel _ h

theorem zeroKernel (D : Display e) : Kernel D (0 : Fin e → ZMod 2) := by
  cases D with
  | graphic _ G => exact mulVec_zero _
  | matrix _ A => exact mulVec_zero _
  | cographic _ G => exact ⟨0,fun i ↦ by simp⟩

theorem subKernel (D : Display e) {x y : Fin e → ZMod 2} (hx : Kernel D x) (hy : Kernel D y) :
    Kernel D (x - y) := by
  cases D with
  | graphic _ G | matrix _ G =>
    simp only [Kernel] at *
    rw [mulVec_sub,hx,hy,sub_self]
  | cographic _ G =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    refine ⟨p-q,fun i ↦ ?_⟩
    simp only [Pi.sub_apply,hp,hq]
    abel

end GroupOptimization.GeneralDeltaIP.DisplayTree
