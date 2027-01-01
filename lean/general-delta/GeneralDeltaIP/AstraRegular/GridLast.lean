import GeneralDeltaIP.AstraRegular.GridResponse

/-! # Silent sums split at the last strand -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace Last

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y W S C : Set E} {P Q : Set (Set E)}
    {t : ℕ} {f : E → ℕ} {w : E → Bits 𝕜 E}
    {v : Bits 𝕜 E}
variable [Fintype 𝕜] {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜}
    {Z : Set (RowType 𝕜 t)} {σ : Set E → ℕ}

omit [Fintype 𝕜] in
theorem split_sum (x : Bits 𝕜 E) (T R : Set E) (eq : S = T ∪ R) (off : Disjoint T R) :
    response x S = response x T + response x R := by
  have un : S.toFinset = T.toFinset ∪ R.toFinset := by ext; simp [eq]
  have dis : Disjoint T.toFinset R.toFinset := Finset.disjoint_left.mpr
    fun _ ht hr ↦ Set.disjoint_left.mp off (Set.mem_toFinset.mp ht) (Set.mem_toFinset.mp hr)
  unfold response
  rw [un,sum_union dis]

omit [Fintype 𝕜] in
theorem decompose (x : Bits 𝕜 E) (S C : Set E) :
    response x S = response x (S ∩ C) + response x (S \ C) :=
  split_sum x _ _ (Set.inter_union_sdiff S C).symm
    (Set.disjoint_left.mpr fun _ hi hj ↦ hj.2 hi.2)

omit [Fintype 𝕜] in
theorem equal (x y : Bits 𝕜 E) (T : Set E) (same : ∀ i ∈ T, x i = y i) :
    response x T = response y T :=
  sum_congr rfl (fun i hi ↦ same i (Set.mem_toFinset.mp hi))

omit [Fintype 𝕜] in
theorem vanish (x : Bits 𝕜 E) (T : Set E) (zero : ∀ i ∈ T, x i = 0) :
    response x T = 0 :=
  sum_eq_zero (fun i hi ↦ zero i (Set.mem_toFinset.mp hi))

omit [Fintype 𝕜] in
theorem restrict (x : Bits 𝕜 E) (zero : ∀ e ∈ S \ C, x e = 0) :
    response x (S ∩ C) = response x S := by
  rw [decompose x S C,vanish x _ zero,add_zero]

omit [Fintype 𝕜] in
theorem remove (a : quiet w W v S) (b : quiet w W v (S ∩ C)) : quiet w W v (S \ C) := by
  intro r hr
  have x := a r hr
  rwa [decompose _ S C,b r hr,zero_add] at x

/-- A row that still sees any earlier strand reads the last strand exactly
as does a row of the same type in the gap preceding that strand. -/
theorem final_sum (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ Q)
    (last : ∀ D ∈ Q, σ D ≤ σ C) (sub : S ⊆ ⋃₀ Q) (zero : quiet w W v S) :
    quiet w W v (S ∩ C) := by
  have prev (e : E) (he : e ∈ S \ C) : ∃ D ∈ Q, e ∈ D ∧ σ D < σ C := by
    obtain ⟨D,d,ed⟩ := sub he.1
    exact ⟨D,d,ed,lt_of_le_of_ne (last D d) fun eq ↦ he.2 ((win.inj d c eq) ▸ ed)⟩
  have inside := sub.trans (Set.sUnion_mono win.sub)
  intro r hr
  by_cases late : ∃ e ∈ S \ C, f r < f e
  · obtain ⟨e,he,after⟩ := late
    obtain ⟨D,d,ed,lt⟩ := prev e he
    have typ : z r ∈ Z := win.types.subset ⟨r,hr,rfl⟩
    obtain ⟨s,hs,same,atGap⟩ := win.gap C c _ typ
    have agree : response (w r * v) (S ∩ C) = response (w s * v) (S ∩ C) := by
      apply equal
      rintro i ⟨is',ic⟩
      have ri := after.trans (win.order D d C c lt e ed i ic)
      have si := (atGap C c i ic).mpr le_rfl
      rw [Pi.mul_apply,tab.bit r (win.rows hr) i (inside is'),Pi.mul_apply,tab.bit s (win.rows hs) i (inside is'),same]
      simp [ri,si]
    refine agree.trans ((restrict _ ?_).trans (zero s hs))
    intro i hi
    obtain ⟨B,b,ib,lt'⟩ := prev i hi
    rw [Pi.mul_apply,tab.bit s (win.rows hs) i (inside hi.1)]
    simp [(atGap B b i ib),lt'.not_ge]
  refine (restrict _ ?_).trans (zero r hr)
  intro i hi
  have miss : ¬ f r < f i := fun lt ↦ late ⟨i,hi,lt⟩
  rw [Pi.mul_apply,tab.bit r (win.rows hr) i (inside hi.1)]
  simp [miss]

theorem all (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ)
    (minimal : ∀ C ∈ Q, MinimalSum w W C) (n : ℕ) (size : Q.ncard ≤ n) :
    FullSums w W Q := by
  induction n generalizing Q with
  | zero =>
    intro S _ _ D d
    have pos := (Set.ncard_pos Q.toFinite).mpr ⟨D,d⟩
    omega
  | succ n ih =>
    rintro S sub ⟨v,nz,zero⟩ D d
    obtain ⟨C,c,last⟩ := Set.exists_max_image Q σ Q.toFinite ⟨D,d⟩
    have final := final_sum tab win c last sub zero
    by_cases eq : D = C
    · subst D
      rcases (S ∩ C).eq_empty_or_nonempty with empty|ne
      · exact .inl empty
      right
      by_contra miss
      have proper : S ∩ C ⊂ C :=
        ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
      exact (minimal C c).2 _ proper ne ⟨v,fun i hi ↦ nz i hi.1,final⟩
    have smaller : (Q \ {C}).ncard ≤ n := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    have rest := ih (win.subset Set.sdiff_subset) (fun T h ↦ minimal T h.1) smaller
    have incl : S \ C ⊆ ⋃₀ (Q \ {C}) := by
      rintro i ⟨hi,miss⟩
      obtain ⟨T,h,it⟩ := sub hi
      exact ⟨T,⟨h,fun same ↦ miss ((show T = C from same) ▸ it)⟩,it⟩
    rcases rest _ incl ⟨v,fun i hi ↦ nz i hi.1,remove zero final⟩ D ⟨d,eq⟩ with empty|full
    · have dis := tab.bundle.apart D (win.sub d) C (win.sub c) eq
      left
      apply Set.eq_empty_of_subset_empty
      rintro i ⟨hi,id⟩
      exact empty.subset ⟨⟨hi,Set.disjoint_left.mp dis id⟩,id⟩
    exact .inr (full.trans Set.sdiff_subset)

end Last

theorem lastStrand [Fintype 𝕜] : LastStrand 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ tab win minimal
  exact Last.all tab win minimal _ le_rfl

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
