import GeneralDeltaChallenges.InteriorStars
import GeneralDeltaIP.Grid.Color

/-! # A common color outside a deep vertex star -/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Grid

variable {n : ℕ} {S : Set (Edge n)}

/-- A coordinate different from the center borders a unit interval
which avoids the center, even at the two ends of the grid. -/
private theorem away {v x : Fin (n+1)} (lo : 2 ≤ v.val) (hi : v.val + 2 ≤ n)
    (ne : x ≠ v) : ∃ k : Fin n, near k x ∧ ¬ near k v := by
  by_cases h : x.val < v.val
  · refine ⟨⟨x.val - 1,by omega⟩,?_⟩
    simp only [near,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    omega
  refine ⟨⟨min x.val (n-1),by omega⟩,?_⟩
  simp only [near,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  omega

private theorem same {i j : Fin n} {e f : Edge n} (pure : ¬ Mixed S i j)
    (he : e ∈ sides i j) (hf : f ∈ sides i j) : e ∈ S ↔ f ∈ S :=
  ⟨fun h ↦ by_contra fun hn ↦ pure ⟨⟨e,he,h⟩,f,hf,hn⟩,
   fun h ↦ by_contra fun hn ↦ pure ⟨⟨f,hf,h⟩,e,he,hn⟩⟩

theorem noSplit : NoSplit := by
  intro n v S depth mixed
  obtain ⟨l₁,h₁,l₂,h₂⟩ := depth
  have row (i) (hi : i ∈ rows S) : near i v.1 := by
    obtain ⟨j,h⟩ := hi
    exact (mixed i j h).1
  have col (j) (hj : j ∈ cols S) : near j v.2 := by
    obtain ⟨i,h⟩ := hj
    exact (mixed i j h).2
  let a : Fin n := ⟨0,by omega⟩
  have ha : a ∉ rows S := by
    intro h
    have := row a h
    simp only [near,a,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at this
    omega
  have hb : a ∉ cols S := by
    intro h
    have := col a h
    simp only [near,a,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at this
    omega
  have horizontal (i : Fin n) (j : Fin (n+1)) (hi : i ∉ rows S) :
      Sum.inl (i,j) ∈ S ↔ Sum.inl (a,0) ∈ S :=
    (row_color hi j).trans ((common_color hi hb).trans (common_color ha hb).symm)
  have vertical (i : Fin (n+1)) (j : Fin n) (hj : j ∉ cols S) :
      Sum.inr (i,j) ∈ S ↔ Sum.inl (a,0) ∈ S :=
    (col_color hj i).trans (common_color ha hj).symm
  have constant (e : Edge n) (off : ¬ hits v e) : e ∈ S ↔ Sum.inl (a,0) ∈ S := by
    rcases e with ⟨i,j⟩|⟨i,j⟩
    · by_cases hi : i ∈ rows S
      · have ne : j ≠ v.2 := by
          intro eq
          apply off
          rcases row i hi with h|h
          · exact .inl (Prod.ext h.symm eq)
          exact .inr (Prod.ext h.symm eq)
        obtain ⟨k,hk,out⟩ := away l₂ h₂ ne
        have clean : k ∉ cols S := fun hit ↦ out (col k hit)
        have edge : Sum.inl (i,j) ∈ sides i k := by
          rcases hk with rfl|rfl <;> simp [sides]
        exact (same (fun h ↦ clean ⟨i,h⟩) edge (by simp [sides])).trans
          (vertical i.castSucc k clean)
      exact horizontal i j hi
    by_cases hj : j ∈ cols S
    · have ne : i ≠ v.1 := by
        intro eq
        apply off
        rcases col j hj with h|h
        · exact .inl (Prod.ext eq h.symm)
        exact .inr (Prod.ext eq h.symm)
      obtain ⟨k,hk,out⟩ := away l₁ h₁ ne
      have clean : k ∉ rows S := fun hit ↦ out (row k hit)
      have edge : Sum.inr (i,j) ∈ sides k j := by
        rcases hk with rfl|rfl <;> simp [sides]
      exact (same (fun h ↦ clean ⟨j,h⟩) edge (by simp [sides])).trans
        (horizontal k j.castSucc clean)
    exact vertical i j hj
  exact fun e f he hf ↦ (constant e he).trans (constant f hf).symm

end GroupOptimization.GeneralDeltaIP.Interior
