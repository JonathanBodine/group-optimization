import GeneralDeltaChallenges.BoxRect

/-! # Propagating vertex potentials along segments of the grid -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior Relations

variable {E : Type} {n m : ℕ}

private theorem step (i j : Fin (n+1)) (h : i.val + 1 = j.val) :
    ∃ k : Fin n, i = k.castSucc ∧ j = k.succ :=
  ⟨⟨i.val,by omega⟩,rfl,Fin.ext h.symm⟩

theorem adjacentBridge : AdjacentBridge := by
  rintro E n a z ⟨l,_,edges⟩ ⟨i,j⟩ ⟨u,v⟩ h
  change (i = u ∧ _) ∨ (j = v ∧ _) at h
  rcases h with ⟨rfl,h|h⟩|⟨rfl,h|h⟩
  · obtain ⟨k,rfl,rfl⟩ := step j v h
    exact ⟨_,edges (.inr (i,k))⟩
  · obtain ⟨k,rfl,rfl⟩ := step v j h
    exact ⟨_,Or.symm (edges (.inr (i,k)))⟩
  · obtain ⟨k,rfl,rfl⟩ := step i u h
    exact ⟨_,edges (.inl (k,j))⟩
  obtain ⟨k,rfl,rfl⟩ := step u i h
  exact ⟨_,Or.symm (edges (.inl (k,j)))⟩

theorem consecutive_of_edges (a z : E → Vertex n) (S : Set (Vertex n)) (x : Bits (Vertex n))
    (ord : Ordinary a z) (h : ∀ e, a e ∈ S → z e ∈ S → x (a e) = x (z e)) :
    Consecutive S x := by
  intro v hv w hw adj
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adjacentBridge a z ord v w adj
  · exact h e hv hw
  exact (h e hw hv).symm

private theorem along (x : Bits (Fin (n+1))) (i j : Fin (n+1))
    (next : ∀ k : Fin n, min i j ≤ k.castSucc → k.succ ≤ max i j →
      x k.castSucc = x k.succ) : x i = x j := by
  have flat (l : Fin (n+1)) (lo : min i j ≤ l) (hi : l ≤ max i j) : x (min i j) = x l := by
    induction l using Fin.induction with
    | zero => exact congrArg x (le_antisymm lo (Fin.zero_le _))
    | succ k ih =>
      by_cases eq : min i j = k.succ
      · exact congrArg x eq
      have lt : min i j < k.succ := lt_of_le_of_ne lo eq
      have lower : min i j ≤ k.castSucc := Nat.le_of_lt_succ lt
      exact (ih lower (Fin.castSucc_lt_succ.le.trans hi)).trans (next k lower hi)
  exact (flat i (min_le_left _ _) (le_max_left _ _)).symm.trans
    (flat j (min_le_right _ _) (le_max_right _ _))

theorem propagate : Propagate := by
  rintro n S x cons ⟨i,j⟩ ⟨u,v⟩ same inside
  change i = u ∨ j = v at same
  rcases same with rfl|rfl
  · have mem (k) (lo : min j v ≤ k) (hi : k ≤ max j v) : (i,k) ∈ S :=
      inside _ (min_le_left _ _) (le_max_left _ _) lo hi
    apply along (fun k ↦ x (i,k)) j v
    intro k lo hi
    have step : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
    exact cons _ (mem _ lo (step.trans hi)) _ (mem _ (lo.trans step) hi) (.inl ⟨rfl,.inl rfl⟩)
  have mem (k) (lo : min i u ≤ k) (hi : k ≤ max i u) : (k,j) ∈ S :=
    inside _ lo hi (min_le_left _ _) (le_max_left _ _)
  apply along (fun k ↦ x (k,j)) i u
  intro k lo hi
  have step : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
  exact cons _ (mem _ lo (step.trans hi)) _ (mem _ (lo.trans step) hi) (.inr ⟨rfl,.inl rfl⟩)

private theorem closed_tied (a z : E → Vertex n) (B : Box n m) (ord : Ordinary a z) :
    Tied a z {v | B.closed v} := by
  intro x h v hv w hw
  have cons := consecutive_of_edges a z {v | B.closed v} x ord h
  refine Eq.trans (propagate _ _ cons v (v.1,w.2) (.inl rfl) ?_)
    (propagate _ _ cons (v.1,w.2) w (.inr rfl) ?_)
  all_goals
    intro u l r b t
    simp only [Set.mem_ofPred_eq,Box.closed,min_le_iff,le_max_iff,Fin.le_def] at *
    omega

private theorem outside_tied (a z : E → Vertex n) (B : Box n m) (ord : Ordinary a z) :
    Tied a z {v | ¬ B.between v} := by
  intro x h v hv w hw
  have cons := consecutive_of_edges a z {v | ¬ B.between v} x ord h
  have origin (p : Vertex n) (out : ¬ B.between p) : x p = x (0,0) := by
    by_cases row : B.row < p.1.val ∧ p.1.val < B.row + m
    · refine Eq.trans (propagate _ _ cons p (0,p.2) (.inr rfl) ?_)
        (propagate _ _ cons (0,p.2) (0,0) (.inl rfl) ?_)
      all_goals
        intro u l r b t
        simp only [Set.mem_ofPred_eq,Box.between,min_self,max_self,Fin.le_def,Fin.val_zero] at *
        omega
    refine Eq.trans (propagate _ _ cons p (p.1,0) (.inl rfl) ?_)
      (propagate _ _ cons (p.1,0) (0,0) (.inr rfl) ?_)
    all_goals
      intro u l r b t
      simp only [Set.mem_ofPred_eq,Box.between,min_self,max_self,Fin.le_def,Fin.val_zero] at *
      omega
  exact (origin v hv).trans (origin w hw).symm

theorem rectangles : Rectangles :=
  fun a z B ord ↦ ⟨closed_tied a z B ord,outside_tied a z B ord⟩

end GroupOptimization.GeneralDeltaIP.BoxGrid
