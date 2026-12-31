import GeneralDeltaChallenges.InterpolationPetals
import GeneralDeltaIP.InterpolationCounts.Results
import GeneralDeltaIP.GroupFresh.Basic

/-! # A common centre with disjoint nonempty row errors -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations Function
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I}
    {D : Set J} {x : Bits I} {n : ℕ}

/-- Discard the unique possible row at the centre. -/
private theorem nonzero_rows (inj : Set.InjOn f D) (x : Bits I) :
    ∃ R ⊆ D, D.ncard ≤ R.ncard + 1 ∧ ∀ i ∈ R, 0 < wt (f i - x) := by
  let Z := {i ∈ D | f i = x}
  have small : Z.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun _ hi _ hj ↦ inj hi.1 hj.1 (hi.2.trans hj.2.symm))
  have count := Set.ncard_sdiff_add_ncard_of_subset (show Z ⊆ D from fun _ h ↦ h.1)
  refine ⟨D \ Z,Set.sdiff_subset,by omega,?_⟩
  intro i hi
  have ne : f i - x ≠ 0 := fun eq ↦ hi.2 ⟨hi.1,sub_eq_zero.mp eq⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨j,hj⟩

/-- Moving a shared nonzero coordinate into the centre leaves distinct
singletons, after at most one further deletion. -/
private theorem absorb (inj : Set.InjOn f D) (small : ∀ i ∈ D, wt (f i - x) ≤ 2)
    (big : n+1 < D.ncard) (a : I) (hit : ∀ i ∈ D, a ∈ support (f i - x)) :
    ∃ R ⊆ D, n < R.ncard ∧ ∃ u, petals f R u 1 := by
  let u : Bits I := x + Pi.single a 1
  obtain ⟨R,sub,count,pos⟩ := nonzero_rows inj u
  have one (i) (hi : i ∈ R) : wt (f i - u) = 1 := by
    have live := hit i (sub hi)
    have bit : f i a - x a = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ live
    have inc : support (f i - u) ⊆ support (f i - x) \ {a} := by
      intro j hj
      have ne : j ≠ a := by
        rintro rfl
        exact hj (by simp [u,← sub_sub,bit])
      exact ⟨by simpa [u,ne] using hj,ne⟩
    have upper := Set.ncard_le_ncard inc
    rw [Set.ncard_sdiff_singleton_of_mem live] at upper
    have lo := pos i hi
    have high := small i (sub hi)
    unfold wt at *
    omega
  refine ⟨R,sub,by omega,u,one,?_⟩
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  intro b bi bj
  have eq : support (f i - u) = support (f j - u) := by
    have singleton (k) (hk : k ∈ R) (mem : b ∈ support (f k - u)) :
        support (f k - u) = {b} := by
      obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp (one k hk)
      rw [hc] at mem
      exact hc.trans (congrArg singleton (Set.mem_singleton_iff.mp mem).symm)
    rw [singleton i hi bi,singleton j hj bj]
  exact ne (inj (sub hi) (sub hj) (sub_left_inj.mp (bits_equal eq)))

theorem disjointErrors_of_fiber (fib : Fiber) : DisjointErrors := by
  intro I J _ _ f D x n inj small big
  obtain ⟨T,td,count,pos⟩ := nonzero_rows inj x
  let E (i) := support (f i - x)
  let F := {R | R ⊆ T ∧ ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (E i) (E j)}
  have empty : ∅ ∈ F := ⟨Set.empty_subset _,by simp⟩
  obtain ⟨R,⟨rt,apart⟩,maximal⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  by_cases large : 2*n < R.ncard
  · -- Select the more frequent of the two possible nonzero weights.
    let g := fun i ↦ decide (wt (f i - x) = 1)
    have bound : (g '' R).ncard ≤ 2 :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
    obtain ⟨S,sr,many,same⟩ := fib R g 2 n bound large
    obtain ⟨j,hj⟩ := (Set.ncard_pos S.toFinite).mp ((Nat.zero_le _).trans_lt many)
    have cases (i) (hi : i ∈ S) : wt (f i - x) = 1 ∨ wt (f i - x) = 2 := by
      have := pos i (rt (sr hi))
      have := small i (td (rt (sr hi)))
      omega
    refine ⟨S,(sr.trans rt).trans td,many,x,_,cases j hj,?_,
      fun i hi k hk ↦ apart i (sr hi) k (sr hk)⟩
    intro i hi
    have eq : wt (f i - x) = 1 ↔ wt (f j - x) = 1 := by simpa [g] using same i hi j hj
    have := cases i hi
    have := cases j hj
    omega
  -- The union of the maximal family meets every remaining error.
  let A := ⋃ i ∈ R, E i
  have few : A.ncard ≤ 4*n :=
    (unionBound R E 2 (fun i hi ↦ small i (td (rt hi)))).trans (by omega)
  let L := fun a ↦ {i ∈ T | a ∈ E i}
  have cover : T ⊆ ⋃ a ∈ A, L a := by
    intro i hi
    by_contra miss
    have dis (j) (hj : j ∈ R) : Disjoint (E i) (E j) := by
      apply Set.disjoint_left.mpr
      intro a ai aj
      exact miss (Set.mem_iUnion₂.mpr ⟨a,Set.mem_iUnion₂.mpr ⟨j,hj,aj⟩,hi,ai⟩)
    have fresh : i ∉ R := by
      intro hr
      obtain ⟨a,ha⟩ := (Set.ncard_pos (E i).toFinite).mp (pos i hi)
      exact Set.disjoint_left.mp (dis i hr) ha ha
    have bigger : insert i R ∈ F := by
      refine ⟨Set.insert_subset hi rt,?_⟩
      rintro j (rfl|hj) k (rfl|hk) ne
      · exact (ne rfl).elim
      · exact dis _ hk
      · exact (dis _ hj).symm
      exact apart _ hj _ hk ne
    have le := maximal _ bigger
    rw [Set.ncard_insert_of_notMem fresh] at le
    exact (Nat.lt_irrefl _) le
  obtain ⟨a,_,many⟩ : ∃ a ∈ A, n+1 < (L a).ncard := by
    by_contra! all
    have le := ((Set.ncard_le_ncard cover).trans (unionBound A L _ all)).trans
      (Nat.mul_le_mul_right (n+1) few)
    unfold manyRows at big
    omega
  have ld : L a ⊆ D := fun _ hi ↦ td hi.1
  obtain ⟨S,sub,manyS,u,pet⟩ := absorb (inj.mono ld)
    (fun i hi ↦ small i (ld hi)) many a (fun _ hi ↦ hi.2)
  exact ⟨S,sub.trans ld,manyS,u,1,.inl rfl,pet⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
