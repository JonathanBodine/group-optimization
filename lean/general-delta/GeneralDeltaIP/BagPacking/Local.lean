import GeneralDeltaChallenges.BagPacking

/-! # Support restrictions on a local display -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix GroupConstrainedIP Finset Gain

variable {N h b k n K : ℕ}

theorem LocalDisplay.mono {P Q : (Fin n → ℝ) → Prop}
    (d : LocalDisplay K P) (le : ∀ y, Q y → P y) : LocalDisplay K Q := by
  obtain ⟨Z,hZ,d⟩ := d
  refine ⟨Z,hZ,?_⟩
  rcases d with graph | types | order
  · obtain ⟨a,D,tag,lim,give⟩ := graph
    exact Or.inl ⟨a,D,tag,lim,fun y hy ↦ give y ⟨le _ hy.1,hy.2⟩⟩
  · obtain ⟨a,τ,R,tag,lim,move,give⟩ := types
    exact Or.inr (Or.inl ⟨a,τ,R,tag,lim,move,fun y hy ↦ give y ⟨le _ hy.1,hy.2⟩⟩)
  obtain ⟨a,b,ord,occ,tag,lim,ends,give⟩ := order
  exact Or.inr (Or.inr ⟨a,b,ord,occ,tag,lim,ends,fun y hy ↦ give y ⟨le _ hy.1,hy.2⟩⟩)

theorem void_display {P : (Fin n → ℝ) → Prop} (void : ∀ y, ¬ P y) :
    LocalDisplay K P := by
  refine ⟨∅,by simp,Or.inl ⟨0,⊥,Fin.elim0,?_,fun y hy ↦ (void y hy.1).elim⟩⟩
  intro m f live _
  by_cases h : m = 0
  · omega
  obtain ⟨i,_⟩ := (live ⟨0,by omega⟩).1
  exact Fin.elim0 i

theorem exists_home {S : SignedTree N b k} (hs : S.Valid) : ∃ home, Owns S home := by
  have ex (i) : ∃ u, (S.pos u i).isSome ∧ ∀ v, (S.pos v i).isSome → v = u := hs.owns i
  choose home present unique using ex
  exact ⟨home,fun i u ↦ ⟨fun hu ↦ (unique i u hu).symm,fun he ↦ he ▸ present i⟩⟩

theorem no_columns (T : Matrix (Fin h) (Fin 0) ℤ) (F : Finset (Fin 0))
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row) :
    ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin 0 → Fin n)
      (R : Finset (Finset (Fin 0))), Coupled T E π ∧ univ ∈ R ∧
      ∀ B ∈ R, (∃ J, J.card ≤ 3 ∧ Separated T E π B J) ∧
        LocalDisplay K (LocalCircuit T E π F R B) := by
  refine ⟨0,h,T,id,{univ},⟨tu,full,Function.injective_id,fun _ hx ↦ hx,
    fun y hy ↦ ⟨y,hy,rfl⟩,fun _ _ hx ↦ hx⟩,mem_singleton_self _,?_⟩
  intro B _
  refine ⟨⟨∅,by simp,?_⟩,void_display ?_⟩
  · intro y hy _
    convert hy using 2
  rintro _ ⟨_,_,x,hx,_⟩
  exact hx.1.2.2.2 (Subsingleton.elim _ _)

end GroupOptimization.GeneralDeltaIP.Packing
