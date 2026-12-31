import GeneralDeltaChallenges.SquareTestRank

/-! # Lifting row errors to the perimeter coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Relations PairRepair Readout Finset

variable {I J : Type} [Fintype J] {n : ℕ}

theorem transpose_mem_rows (P : J → Bits I) (a : Bits J) :
    transpose P a ∈ rows P Set.univ := by
  have eq : transpose P a = ∑ j, a j • P j := by
    funext i
    simp [transpose, Finset.sum_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, Set.mem_univ _, rfl⟩)

def attachedMap (P : J → Bits (Rim n)) :
    (Bits J × Bits (Grid.Vertex n)) →ₗ[ZMod 2] Bits (DualLabels n J) where
  toFun := attached P
  map_add' x y := by
    funext e
    rcases e with j | e | i
    · rfl
    · simp [attached]
    · simp only [attached, Prod.fst_add, Prod.snd_add, Sum.elim_inr, Pi.add_apply, transpose,
        add_mul, sum_add_distrib]
      ac_rfl
  map_smul' c x := by
    funext e
    rcases e with j | e | i
    · rfl
    · simp [attached]
    · simp [attached, transpose, mul_add, mul_sum, mul_assoc]

theorem attachedPresents (P : J → Bits (Rim n)) :
    presents (LinearMap.range (attachedMap P)) (attached P) :=
  fun _ ↦ Iff.rfl

private def onRim (n : ℕ) (J : Type) : Bits (Rim n) →ₗ[ZMod 2] Bits (DualLabels n J) where
  toFun x := Sum.elim 0 (Sum.elim 0 x)
  map_add' x y := by
    funext e
    rcases e with j | e | i <;> simp
  map_smul' c x := by
    funext e
    rcases e with j | e | i <;> simp

theorem editGridOf (edit : EditFlags) : EditGrid := by
  intro J _ n k r P Q limited low
  apply edit _ _ k r limited ⟨_,attachedPresents Q⟩
  refine ⟨(rows (P-Q) Set.univ).map (onRim n J), (Submodule.finrank_map_le _ _).trans low, ?_⟩
  intro w
  refine ⟨_, transpose_mem_rows (P-Q) w.1, ?_⟩
  funext e
  rcases e with j | e | i
  · simp [attached, onRim]
  · simp [attached, onRim]
  · simp [attached, onRim, transpose, mul_sub, sum_sub_distrib]

end GroupOptimization.GeneralDeltaIP.SquareTest
