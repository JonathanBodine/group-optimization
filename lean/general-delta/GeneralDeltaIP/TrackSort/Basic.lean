import GeneralDeltaChallenges.TrackSigns

/-! # Subdividing consistency classes and numbering each oriented class -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Function Finset

variable {I K : Type} {x : K → I → ℤ} {D E : Set I}

private theorem coherent_subset (h : consistent x D) (sub : E ⊆ D) : consistent x E := by
  intro a b
  exact (h a b).imp (fun t i hi j hj ↦ t i (sub hi) j (sub hj))
    (fun t i hi j hj ↦ t i (sub hi) j (sub hj))

private theorem oriented_subset (h : oriented x D) (sub : E ⊆ D) : oriented x E := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun a b i hi j hj ↦ h a b i (sub hi) j (sub hj)⟩

private theorem by_active [Fintype K] (split : ThreePieces) (n : ℕ)
    (h : consistent x D) (bound : (active x D).ncard ≤ n) :
    ∃ p : I → Fin (3^n), ∀ i, oriented x {u ∈ D | p u = i} := by
  induction n generalizing D with
  | zero =>
    by_cases done : oriented x D
    · exact ⟨fun _ ↦ ⟨0,by simp⟩,fun _ ↦ oriented_subset done (fun _ hu ↦ hu.1)⟩
    obtain ⟨p,lt⟩ := split x D h done
    have := Set.ncard_lt_ncard (lt 0)
    omega
  | succ n ih =>
    by_cases done : oriented x D
    · exact ⟨fun _ ↦ ⟨0,by positivity⟩,fun _ ↦ oriented_subset done (fun _ hu ↦ hu.1)⟩
    obtain ⟨p,lt⟩ := split x D h done
    choose q good using fun i ↦ ih
      (coherent_subset h (show {u ∈ D | p u = i} ⊆ D from fun _ hu ↦ hu.1))
      (Nat.le_of_lt_succ ((Set.ncard_lt_ncard (lt i)).trans_le bound))
    rw [pow_succ]
    refine ⟨fun u ↦ finProdFinEquiv (q (p u) u,p u), ?_⟩
    intro j
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    apply oriented_subset (good i k)
    rintro u ⟨hu,eq⟩
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
    exact ⟨⟨hu,eq₂⟩,eq₂ ▸ eq₁⟩

theorem subdivide_of_split (split : ThreePieces) : Subdivide := by
  intro K I _ x D h
  apply by_active split _ h
  simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (active x D)

/-- Count strict predecessors in the lexicographic order of score and label. -/
private theorem number [Fintype I] (score : I → ℤ) :
    ∃ f : I → ℕ, Injective f ∧ ∀ i j, score i < score j → f i < f j := by
  let label := Fintype.equivFin I
  let prev (j : I) := {i | score i < score j ∨ score i = score j ∧ label i < label j}
  let f (j : I) := (prev j).ncard
  have lt (i j : I) (h : i ∈ prev j) : f i < f j := by
    refine Set.ncard_lt_ncard ?_
    constructor
    · intro k hk
      simp only [prev, Set.mem_ofPred_eq] at h hk ⊢
      omega
    · intro sub
      have self := sub h
      simp [prev] at self
  refine ⟨f,?_,fun i j ij ↦ lt i j (.inl ij)⟩
  intro i j eq
  apply label.injective
  have l : i ∉ prev j := fun h ↦ (lt i j h).ne eq
  have r : j ∉ prev i := fun h ↦ (lt j i h).ne eq.symm
  simp only [prev,Set.mem_ofPred_eq] at l r
  omega

theorem arrange : Arrange := by
  rintro K I _ _ x D ⟨s,h⟩
  let y (a : K) := signed (s a) (x a)
  obtain ⟨f,inj,lt⟩ := number (fun i ↦ ∑ a, y a i)
  refine ⟨f,inj,?_⟩
  intro a
  have mono : together f (y a) D := by
    intro i hi j hj ij
    by_contra! rev
    exact ij.not_ge (lt j i (sum_lt_sum (fun b _ ↦ h a b j hj i hi rev)
      ⟨a, mem_univ _, rev⟩)).le
  cases eq : s a
  · left
    intro i hi j hj ij
    simpa [y,eq,signed] using mono i hi j hj ij
  right
  intro i hi j hj ij
  simpa [y,eq,signed] using mono i hi j hj ij

end GroupOptimization.GeneralDeltaIP.Track
