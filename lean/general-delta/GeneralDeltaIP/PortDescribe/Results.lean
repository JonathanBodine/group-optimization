import GeneralDeltaChallenges.PortMarks

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix

variable {E : Type} {r : ℕ}

theorem mem_mat (A : Table E r Bin) (x : E → Bin) :
    x ∈ Submodule.span Bin (Set.range A.mat.row) ↔
      ∃ s t : Bin, x - (s • A.a + t • A.b) ∈ Submodule.span Bin (Set.range A.T.row) := by
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨c 0, c (Fin.succ 0), fun i ↦ c i.succ.succ, ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change _ = c 0 • A.a + (c (Fin.succ 0) • A.b + ∑ i, c i.succ.succ • A.T.row i) - _
    rw [← add_assoc, add_sub_cancel_left]
  rintro ⟨s,t,c,hc⟩
  refine ⟨Fin.cons s (Fin.cons t c), ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change s • A.a + (t • A.b + ∑ i, c i • A.T.row i) = x
  rw [hc, ← add_assoc, add_sub_cancel]

private theorem padded (T : Matrix (Fin r) E Bin) (w : E ⊕ Fin 3 → Bin) :
    w ∈ Submodule.span Bin (Set.range (T.fromCols 0).row) ↔
      w ∘ Sum.inl ∈ Submodule.span Bin (Set.range T.row) ∧ ∀ i, w (.inr i) = 0 := by
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨⟨c, ?_⟩, ?_⟩
    · funext i
      simp
    intro i
    simp
  rintro ⟨⟨c,hc⟩, hz⟩
  refine ⟨c, ?_⟩
  funext i
  cases i with
  | inl j => simpa [sum_apply] using congrFun hc j
  | inr j => simp [hz]

theorem describe : Describe := by
  intro E r A w
  let B : Table (E ⊕ Fin 3) r Bin :=
    ⟨A.T.fromCols 0, Sum.elim A.a ![1,0,1], Sum.elim A.b ![0,1,1]⟩
  have eq : A.extended = B.mat := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j <;> rfl
    | succ i => cases i using Fin.cases <;> cases j <;> rfl
  rw [eq, mem_mat]
  simp only [B, padded]
  constructor
  · rintro ⟨s,t,h,hz⟩
    have h0 : w (.inr 0) = s := by simpa [sub_eq_zero] using hz 0
    have h1 : w (.inr 1) = t := by simpa [sub_eq_zero] using hz 1
    subst s t
    exact ⟨by simpa [even, sub_eq_zero] using hz 2, h⟩
  rintro ⟨he,h⟩
  refine ⟨w (.inr 0), w (.inr 1), h, ?_⟩
  change w (.inr 2) = w (.inr 0) + w (.inr 1) at he
  intro i
  fin_cases i <;> simp [he]

end GroupOptimization.GeneralDeltaIP.PortChart
