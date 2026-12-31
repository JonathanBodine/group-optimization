import GeneralDeltaIP.PruneSample.Results

/-! # Patching line potentials at a monochromatic sample -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Grid Relations
open scoped Classical

private theorem integrate {n : ℕ} (z : Bits (Fin n)) :
    ∃ u : Bits (Fin (n+1)), ∀ i : Fin n, u i.castSucc - u i.succ = z i := by
  let u := Fin.induction (motive := fun _ : Fin (n+1) ↦ ZMod 2) 0 (fun i a ↦ a - z i)
  refine ⟨u,fun i ↦ ?_⟩
  unfold u
  rw [Fin.induction_succ,sub_sub_cancel]

theorem colourLines : ColourLines := by
  intro m
  obtain ⟨n,pick⟩ := sample (ZMod 2 × ZMod 2 × ZMod 2) m
  refine ⟨n,?_⟩
  intro z
  choose x dx using fun j : Fin (n+1) ↦ integrate (fun i : Fin n ↦ z (.inl (.inl (i,j))))
  choose y dy using fun i : Fin (n+1) ↦ integrate (fun j : Fin n ↦ z (.inl (.inr (i,j))))
  obtain ⟨r,s,⟨a,b,c⟩,sampled⟩ := pick (fun p ↦ (x p.2 p.1,y p.1 p.2,z (.inr p)))
  simp only [Prod.mk.injEq] at sampled
  let u : Bits (Vertex n) := fun p ↦
    if p.2 ∈ Set.range s then x p.2 p.1 - a + c else y p.1 p.2 - b + c
  have col (i j) (hj : j ∈ Set.range s) : u (i,j) = x j i - a + c :=
    ite_eq_left hj
  have row (i j) (hi : i ∈ Set.range r) : u (i,j) = y i j - b + c := by
    by_cases hj : j ∈ Set.range s
    · rw [col _ _ hj]
      obtain ⟨p,rfl⟩ := hi
      obtain ⟨q,rfl⟩ := hj
      rw [(sampled p q).1,(sampled p q).2.1,sub_self,sub_self]
    exact ite_eq_right hj
  refine ⟨r,s,u,?_⟩
  rintro ((⟨i,j⟩|⟨i,j⟩)|⟨i,j⟩) hit
  · change u (i.castSucc,j) - u (i.succ,j) = _
    rw [col _ _ hit,col _ _ hit,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact dx j i
  · change u (i,j.castSucc) - u (i,j.succ) = _
    rw [row _ _ hit,row _ _ hit,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact dy i j
  change i ∈ Set.range r ∧ j ∈ Set.range s at hit
  obtain ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩ := hit
  change u (r p,s q) = z (.inr (r p,s q))
  rw [col _ _ (Set.mem_range_self q),(sampled p q).1,sub_self,zero_add,(sampled p q).2.2]

end GroupOptimization.GeneralDeltaIP.Prune
