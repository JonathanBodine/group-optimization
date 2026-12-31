import GeneralDeltaIP.MatrixTables.Select
import GeneralDeltaIP.MatrixTables.Requests
import GeneralDeltaIP.MarkedTypes.Results

/-! # Matrix tables

Each marked item can be reduced to a nonzero-value atom with at most
six low slots. Disjointness tests on short families of these atoms
reduce to the table rule by adding their kernel vectors and tags.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset Assembly

namespace MatrixTables

variable {I G : Type} [Fintype I] [AddCommGroup G] {a r m q : ℕ}
    {P : Tables I a G} {A : Matrix (Fin r) (Fin a) ℤ}

theorem test (shape : P.Shape (.matrix r A)) (rule : P.Rule (.matrix r A) q)
    (hm : m ≤ q) (x : Fin m → Fin a → ℤ) (b : Fin m → I → Tag G)
    (ker : ∀ j, A *ᵥ x j = 0) (ok : ∀ j i, (P.entry i).allow (P.read (x j) i) (b j i))
    (disj : Pairwise (fun j k ↦ Disjoint (low P (x j)) (low P (x k))))
    (zero : ∑ j, ∑ i, (b j i).1 = 0) : ∑ j, ∑ i, (b j i).2 = 0 := by
  classical
  have total : Kernel (.matrix r A) (∑ j, x j) := by
    rw [MatrixPorts.matrix_kernel, mulVec_sum]
    exact sum_eq_zero fun j _ ↦ ker j
  have req (i) : (P.entry i).Request q (P.read (∑ j, x j) i) (∑ j, b j i) := by
    rw [read_sum shape.2.2]
    refine request hm (fun j ↦ ok j i) ?_
    intro j k ne hj
    by_contra hk
    exact disjoint_left.mp (disj ne) (mem_filter.mpr ⟨mem_univ i, hj⟩)
      (mem_filter.mpr ⟨mem_univ i, hk⟩)
  have label : ∑ i, (∑ j, b j i).1 = 0 := by
    simp_rw [Prod.fst_sum]
    rwa [sum_comm]
  have h := rule _ _ total req label
  simp only [Prod.snd_sum] at h
  rwa [sum_comm]

end MatrixTables

open MatrixTables

theorem matrixTables : MatrixTables := by
  classical
  intro q p _
  refine ⟨q, fun L ↦ ⟨2 * q * 6 * L, ?_⟩⟩
  intro G _ _ card _ I _ a r P A shape rule H _ z τ w ker ok mark nn load
  choose x b null allow nz sub small using fun h ↦
    MatrixTables.select shape (ker h) (ok h) (fun e ↦ mark h (by rw [e]; exact dvd_zero _))
  have bound (i : I) : (∑ h, if i ∈ low P (x h) then w h else 0) ≤ (L : ℝ) := by
    refine (sum_le_sum fun h _ ↦ ?_).trans (load i)
    by_cases hi : i ∈ low P (x h)
    · have lo := (mem_filter.mp (sub h hi)).2
      simp [hi, lo]
    simp only [hi, ↓reduceIte]
    split <;> simp [nn h]
  refine (markedTypes (fun h ↦ ∑ i, (b h i).1) (fun h ↦ ∑ i, (b h i).2)
    (fun h ↦ low P (x h)) 6 w L nz small nn (by positivity) bound ?_).trans ?_
  · intro m hm f disj
    exact test shape rule (hm.trans card) (fun j ↦ x (f j)) (fun j ↦ b (f j))
      (fun j ↦ null (f j)) (fun j ↦ allow (f j)) disj
  exact_mod_cast Nat.mul_le_mul_right L (Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left 2 card))

end GroupOptimization.GeneralDeltaIP.Packing
