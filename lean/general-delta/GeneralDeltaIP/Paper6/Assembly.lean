import GeneralDeltaIP.Paper6.Assignment

/-! # Mathematical correctness of the direct-sum assembly -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Finset

variable {I : SumBox} {a : I.Replies}

private theorem labelSum {n s : ℕ} {G : Type} [AddCommGroup G] (γ : Vec G n)
    (x : Fin s → Vec ℤ n) :
    evaluate γ (∑ i, x i) = ∑ i, evaluate γ (x i) := map_sum (Distance.label γ) _ _

private theorem partValid (h : I.Valid a) (i : Fin I.b) (j : Fin I.L.m) :
    (I.part i (I.L.e j)).Correct (a (finProdFinEquiv (i,j))) := by
  have H := h (finProdFinEquiv (i,j))
  unfold request row tag at H
  rw [finProdFinEquiv.symm_apply_apply] at H
  exact H

private theorem localPoint {B : S1.Box} {q : Answer B.N} (h : B.Correct q)
    (hp : pin q = 1) : B.Feasible (point q) := by
  cases q with
  | infeasible => simp [pin] at hp
  | optimal x | unbounded x d => exact h.1

private theorem localSale {B : S1.Box} {q : Answer B.N} (h : B.Correct q)
    {x : Vec ℤ B.N} (hx : B.Feasible x) :
    pin q = 1 ∧ (B.c ⬝ᵥ ray q ≤ 0 → B.c ⬝ᵥ x ≤ B.c ⬝ᵥ point q) := by
  cases q with
  | infeasible => exact (h _ hx).elim
  | optimal y => exact ⟨rfl,fun _ ↦ h.2 _ hx⟩
  | unbounded y d => exact ⟨rfl,fun le ↦ (not_lt.mpr le h.2.2.2).elim⟩

private theorem localRay {B : S1.Box} {q : Answer B.N} (h : B.Correct q) :
    B.Direction (ray q) ∧ 0 ≤ B.c ⬝ᵥ ray q := by
  have zero : B.Direction 0 := by
    refine ⟨?_,⟨fun _ _ _ ↦ le_rfl,fun _ _ _ ↦ le_rfl⟩,?_⟩
    · rw [show intVec ℚ (0 : Vec ℤ B.N) = 0 by ext; simp [intVec]]
      exact B.space.zero_mem
    exact map_zero (Distance.label B.L.γ)
  cases q with
  | infeasible | optimal _ => exact ⟨zero,by simp [ray]⟩
  | unbounded x d => exact ⟨h.2.1,h.2.2.2.le⟩

theorem readFeasible (h : I.Valid a) {t : Vec ℤ I.count}
    (ht : (I.assignment a).problem.Feasible t) : I.Feasible (I.read a t) := by
  obtain ⟨f,rfl,hf,he⟩ := (assignmentFeasible a t).mp ht
  let y := fun i ↦ point (a (finProdFinEquiv (i,f i)))
  have hy (i) : (I.part i (I.L.e (f i))).Feasible (y i) :=
    localPoint (partValid h i _) (hf i)
  rw [read,sumPicked]
  refine ⟨y,rfl,fun i ↦ ⟨(hy i).1,(hy i).2.1⟩,?_⟩
  rw [labelSum,← he]
  exact sum_congr rfl fun i _ ↦ (hy i).2.2

theorem escapeDirection (h : I.Valid a) : I.Direction (I.escape a) := by
  let z := fun i (j : Fin I.L.m) ↦ ray (a (finProdFinEquiv (i,j)))
  have ok (i j) : (I.part i (I.L.e j)).Direction (z i j) :=
    (localRay (partValid h i j)).1
  rw [escape,sumPairs (I := I)]
  refine ⟨fun i ↦ ∑ j, z i j,rfl,fun i ↦ ⟨?_,?_,?_⟩,?_⟩
  · rw [show intVec ℚ (∑ j, z i j) = ∑ j, intVec ℚ (z i j) by
      ext; simp [intVec,Finset.sum_apply]]
    exact (I.part i I.L.r).space.sum_mem fun j _ ↦ (ok i j).1
  · intro k b hb
    change 0 ≤ (∑ j, (z i j : Fin I.N → ℤ)) k
    rw [Finset.sum_apply]
    exact sum_nonneg fun j _ ↦ (ok i j).2.1.1 _ b hb
  · intro k b hb
    change (∑ j, (z i j : Fin I.N → ℤ)) k ≤ 0
    rw [Finset.sum_apply]
    exact sum_nonpos fun j _ ↦ (ok i j).2.1.2 _ b hb
  rw [labelSum]
  apply sum_eq_zero
  intro i _
  rw [labelSum]
  exact sum_eq_zero fun j _ ↦ (ok i j).2.2

theorem assignFeasible (h : I.Valid a) {x : Vec ℤ I.N} (hx : I.Feasible x) :
    ∃ t, (I.assignment a).problem.Feasible t ∧
      (I.c ⬝ᵥ I.escape a ≤ 0 → I.c ⬝ᵥ x ≤ I.c ⬝ᵥ I.read a t) := by
  obtain ⟨v,rfl,hv,he⟩ := hx
  let f := fun i ↦ I.L.e.symm (evaluate I.L.γ (v i))
  have hf (i) : I.L.e (f i) = evaluate I.L.γ (v i) := I.L.e.apply_symm_apply _
  have base (i) : (I.part i (I.L.e (f i))).Feasible (v i) :=
    ⟨(hv i).1,(hv i).2,(hf i).symm⟩
  have sale (i) := localSale (partValid h i (f i)) (base i)
  refine ⟨I.picked f,(assignmentFeasible _ _).mpr ⟨f,rfl,fun i ↦ (sale i).1,?_⟩,?_⟩
  · rw [labelSum] at he
    exact (sum_congr rfl (fun i _ ↦ hf i)).trans he
  intro noRay
  rw [escape,dotProduct_sum] at noRay
  rw [read,sumPicked,dotProduct_sum,dotProduct_sum]
  refine sum_le_sum fun i _ ↦ (sale i).2 ?_
  have hn (k) : 0 ≤ I.c ⬝ᵥ ray (a k) := (localRay (h k)).2
  exact (single_le_sum (fun k _ ↦ hn k) (mem_univ _)).trans noRay

theorem finishCorrect (h : I.Valid a) {q : Answer I.count}
    (ok : (I.assignment a).problem.Correct q) : I.Correct (I.finish a q) := by
  cases q with
  | infeasible =>
    intro x hx
    obtain ⟨t,ht,_⟩ := assignFeasible h hx
    exact ok _ ht
  | unbounded x d =>
    have zero : d = 0 := by
      funext k
      exact le_antisymm (ok.2.1.1.2.2 k _ rfl) (ok.2.1.1.2.1 k _ rfl)
    have lt := ok.2.2
    rw [zero] at lt
    simp [evaluate] at lt
  | optimal t =>
    have ht := readFeasible h ok.1
    rw [finish]
    split
    · next pos =>
      refine ⟨ht,escapeDirection h,fun hz ↦ ?_,pos⟩
      simp [hz] at pos
    next no =>
      refine ⟨ht,fun x hx ↦ ?_⟩
      obtain ⟨u,hu,le⟩ := assignFeasible h hx
      have best := ok.2 _ hu
      rw [assignmentPrice,assignmentPrice,neg_le_neg_iff] at best
      exact (le (le_of_not_gt no)).trans (Int.cast_le.mp best)

end GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox
