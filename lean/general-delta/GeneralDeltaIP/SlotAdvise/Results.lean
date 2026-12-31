import GeneralDeltaIP.SlotGood.Results

/-! # Recovering every repeated occurrence relative to one active mark -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}
    {y : Fin s → Fin m → Bits r} {A : Finset (Fin k)} {B : Finset (Fin m)}
    {a : Fin k → Fin m} {i L : Fin s}

theorem adviseAt (hs : 0 < s) (hm : 0 < m) (src : accepts g T b x)
    (mv : ∀ i, move g (x i) (y i))
    (h : A.Nonempty → (occurs g x A).Nonempty → ∀ u, u ∉ A → resolved g x y A u) :
    ∃ p : Advice s k m, ∀ i ∈ occurs g x A,
      (p.chart g T A i (T i (b i)).z).good g (T i (b i)) (y i) := by
  have ok (i) := move_fits (src.1 i) (mv i)
  let o : Fin m := ⟨0,hm⟩
  by_cases zero : A = ∅
  · refine ⟨defaultAdvice ⟨0,hs⟩ o,?_⟩
    intro i hi
    rw [Advice.chart,ite_eq_left zero]
    exact empty_good (ok i) _ ((sameActive (src.1 i).2.1).trans ((mem_filter.mp hi).2.trans zero))
  have live := nonempty_iff_ne_empty.mpr zero
  by_cases occ : (occurs g x A).Nonempty
  swap
  · exact ⟨defaultAdvice ⟨0,hs⟩ o,fun i hi ↦ (occ ⟨i,hi⟩).elim⟩
  obtain ⟨L,_,a,ha,join⟩ := anchors (g := g) src.2 A occ live
  obtain ⟨tie,good⟩ := lone_good hm (ok L)
  obtain ⟨f,read⟩ := chooseHints hs hm src (h live occ)
  let p : Advice s k m := ⟨L,tie,o,a,f⟩
  refine ⟨p,?_⟩
  intro i hi
  rw [Advice.chart,ite_eq_right zero]
  by_cases ne : i = L
  · subst i
    rw [ite_eq_left (show L = p.lone from rfl)]
    exact good
  rw [ite_eq_right (show i ≠ p.lone from ne)]
  obtain ⟨u,hu⟩ := live
  let z := (T i (b i)).z
  have agree := (src.1 i).2.1
  have off (j) (hj : j ∈ carrier g A) : rel g z a j = x i j - x i (a u) := by
    have hj' := (mem_filter.mp hj).2
    unfold rel z
    rw [← agree _ _ (ha _ hj').symm,join i hi ne _ hj' _ hu]
  have same (j) (hj : j ∈ carrier g A) (l) (hl : l ∈ carrier g A) :
      ker (rel g z a) j l ↔ x i j = x i l := by
    rw [ker,off j hj,off l hl,sub_left_inj]
  have fixed (j) (hj : g j ∈ A) : y i j = x i j :=
    (mv i).2.1 j (by rwa [(mem_filter.mp hi).2])
  have atOrigin (j) : p.origin g T A z j ∈ carrier g A ∧
      y i j = x i (p.origin g T A z j) := by
    unfold Advice.origin
    by_cases hj : g j ∈ A
    · rw [ite_eq_left hj]
      exact ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,fixed j hj⟩
    rw [ite_eq_right hj]
    exact read i hi j hj _ same
  apply common_good (ok i)
  refine ⟨a u,fun j ↦ ?_⟩
  change rel g z a (p.origin g T A z j) = _
  rw [off _ (atOrigin j).1,← (atOrigin j).2,fixed (a u) (by rwa [ha _ hu])]

end GroupOptimization.GeneralDeltaIP.PathSlots
