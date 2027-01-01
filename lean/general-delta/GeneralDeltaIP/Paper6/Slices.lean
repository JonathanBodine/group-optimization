import GeneralDeltaIP.Paper6.Masked
import GeneralDeltaIP.Paper6.Projection

/-! # Re-encoding a labelled box as a sum of the computed coordinate classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

open Matrix Polyhedra IP GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {N D g : ℕ} {I : S1.Box} (h : LocalCap I D g)

def offset (S : Set (Fin N)) (v : Fractions N) : Fractions N :=
  ⟨S.indicator v.num,v.den,v.pos⟩

theorem offset_val (S : Set (Fin N)) (v : Fractions N) :
    (offset S v).val = S.indicator v.val := by
  ext i
  by_cases hi : i ∈ S <;> simp [offset, Fractions.val,hi]

def limits (S : Set (Fin N)) (v : Vec (Option ℤ) N) : Vec (Option ℤ) N :=
  fun j ↦ if j ∈ S then v j else some 0

def part (I : S1.Box) (S : Set (Fin I.N)) : Piece I.N :=
  ⟨_,basis (masked S I.A),offset S I.a,limits S I.lower,limits S I.upper⟩

abbrev parts : SumBox := ⟨I.N,I.N,I.L,I.c,fun i ↦ part I (cell (H h) i)⟩

theorem space_eq (i : Fin I.N) :
    ((parts h).part i (parts h).L.r).space = padded I.space (cell (H h) i) :=
  (basis_ok _).2.trans (masked_space _ _)

theorem ready : (parts h).Promised D g := by
  refine ⟨h.2.1,fun i ↦ ⟨(basis_ok _).1,?_,h.2.1⟩⟩
  obtain ⟨T,ht,hs,hc⟩ := h.2.2 i
  rw [space_eq h]
  exact cap_subset _ _ (cell_subset _ i ht (support h hs)) hc

theorem sumMask {K : Type} [AddCommMonoid K] (x : Fin I.N → K) :
    ∑ i, (cell (H h) i).indicator x = x := by
  ext j
  obtain ⟨i,hi,hu⟩ := oneCell (H h) j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Set.indicator_of_mem hi]
  exact fun k _ hk ↦ Set.indicator_of_notMem (fun hm ↦ hk (hu k hm)) x

theorem castMask (S : Set (Fin N)) (x : Vec ℤ N) :
    intVec ℚ (S.indicator x) = S.indicator (intVec ℚ x) := by
  ext i
  by_cases hi : i ∈ S <;> simp [intVec, hi]

theorem withinMask (S : Set (Fin N)) {l u : Vec (Option ℤ) N} {x : Vec ℤ N}
    (hx : Within l u x) : Within (limits S l) (limits S u) (S.indicator x) := by
  constructor
  · intro j b e
    by_cases hj : j ∈ S
    · rw [Set.indicator_of_mem hj]; exact hx.1 j b (by simpa [limits,hj] using e)
    simp [limits,hj] at e
    simp [hj,←e]
  intro j b e
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj]; exact hx.2 j b (by simpa [limits,hj] using e)
  simp [limits,hj] at e
  simp [hj,←e]

theorem recedesMask (S : Set (Fin N)) {l u : Vec (Option ℤ) N} {x : Vec ℤ N}
    (hx : Recedes l u x) : Recedes (limits S l) (limits S u) (S.indicator x) := by
  constructor
  · intro j b e
    by_cases hj : j ∈ S
    · rw [Set.indicator_of_mem hj]; exact hx.1 j b (by simpa [limits,hj] using e)
    simp [hj]
  intro j b e
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj]; exact hx.2 j b (by simpa [limits,hj] using e)
  simp [hj]

theorem castSum (x : Fin N → Vec ℤ N) :
    intVec ℚ (∑ i, x i) = ∑ i, intVec ℚ (x i) := by
  ext j
  simp [intVec, Finset.sum_apply]

theorem sole {x : Fin I.N → Vec ℤ I.N} (i j : Fin I.N) (hij : j ∈ cell (H h) i)
    (off : ∀ k, j ∉ cell (H h) k → x k j = 0) : (∑ k, x k) j = x i j := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  exact fun k _ hk ↦ off _ (fun hkj ↦ hk ((oneCell (H h) j).unique hkj hij))

theorem feasible (y : Vec ℤ I.N) : (parts h).Feasible y ↔ I.Feasible y := by
  constructor
  · rintro ⟨x,rfl,hx,lab⟩
    refine ⟨?_,?_,lab⟩
    · rw [castSum, ← sumMask h I.a.val, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro i _
      have p := (hx i).1
      rw [space_eq h] at p
      change intVec ℚ (x i) - (offset (cell (H h) i) I.a).val ∈ _ at p
      rw [offset_val] at p
      exact padded_le _ _ (separates h i) p
    have b (i : Fin I.N) : Within (limits (cell (H h) i) I.lower)
        (limits (cell (H h) i) I.upper) (x i) := (hx i).2
    have e (i j : Fin I.N) (hij : j ∈ cell (H h) i) : (∑ k, x k) j = x i j :=
      sole h i j hij fun k hk ↦ le_antisymm
        ((b k).2 j 0 (by simp [limits,hk])) ((b k).1 j 0 (by simp [limits,hk]))
    constructor <;> intro j v hv <;>
      obtain ⟨i,hi,_⟩ := oneCell (H h) j <;> rw [e i j hi]
    · exact (b i).1 j v (by simp [limits,hi,hv])
    exact (b i).2 j v (by simp [limits,hi,hv])
  rintro ⟨hx,box,lab⟩
  refine ⟨fun i ↦ (cell (H h) i).indicator y,(sumMask h y).symm, fun i ↦
    ⟨?_,withinMask _ box⟩, lab⟩
  rw [space_eq h]
  apply (mem_padded _ _).mpr
  refine ⟨_,hx,?_⟩
  change _ = intVec ℚ ((cell (H h) i).indicator y) - (offset (cell (H h) i) I.a).val
  rw [castMask,offset_val]
  ext j
  by_cases hj : j ∈ cell (H h) i <;> simp [hj]

theorem direction (y : Vec ℤ I.N) : (parts h).Direction y ↔ I.Direction y := by
  constructor
  · rintro ⟨x,rfl,hx,lab⟩
    refine ⟨?_,?_,lab⟩
    · rw [castSum]
      apply Submodule.sum_mem
      intro i _
      have p := (hx i).1
      rw [space_eq h] at p
      exact padded_le _ _ (separates h i) p
    have b (i : Fin I.N) : Recedes (limits (cell (H h) i) I.lower)
        (limits (cell (H h) i) I.upper) (x i) := (hx i).2
    have e (i j : Fin I.N) (hij : j ∈ cell (H h) i) : (∑ k, x k) j = x i j :=
      sole h i j hij fun k hk ↦ le_antisymm
        ((b k).2 j 0 (by simp [limits,hk])) ((b k).1 j 0 (by simp [limits,hk]))
    constructor <;> intro j v hv <;>
      obtain ⟨i,hi,_⟩ := oneCell (H h) j <;> rw [e i j hi]
    · exact (b i).1 j v (by simp [limits,hi,hv])
    exact (b i).2 j v (by simp [limits,hi,hv])
  rintro ⟨hx,box,lab⟩
  refine ⟨fun i ↦ (cell (H h) i).indicator y,(sumMask h y).symm, fun i ↦
    ⟨?_,recedesMask _ box⟩, lab⟩
  rw [space_eq h]
  apply (mem_padded _ _).mpr
  exact ⟨_,hx,(castMask _ _).symm⟩

theorem correct (a : Answer I.N) : (parts h).Correct a ↔ I.Correct a := by
  cases a <;> simp only [SumBox.Correct,S1.Box.Correct,feasible h,direction h]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Slice
