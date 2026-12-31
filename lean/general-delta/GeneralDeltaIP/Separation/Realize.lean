import GeneralDeltaIP.Separation.Side

/-! # Realizing a panel from a private basis and a shared display -/

namespace GroupOptimization.GeneralDeltaIP.Separation

open Matrix Module Replication Saturation

variable {X E : Type} {p t : ℕ}

theorem realize (S : Submodule ℚ (X → ℚ)) (T : Submodule ℚ (E → ℚ))
    (I : Fin p → X) (f : X → E) (H : Fin t → E) (D : Matrix (Fin t) E ℚ)
    (hI : OddChart.At S I) (hf : Set.InjOn (read (ZMod 2) f) (↑(modTwo T)))
    (hz : ∀ z ∈ T, read ℚ I (read ℚ f z) = 0)
    (hu : ∀ z ∈ modTwo T, read (ZMod 2) I (read (ZMod 2) f z) = 0)
    (he : Display.space D = T)
    (hd : ∀ i, ∃ x ∈ modTwo T, OddLift (D.row i) x ∧
      ∀ j, x (H j) = if i = j then 1 else 0)
    (hh : Set.InjOn (read (ZMod 2) H) (↑(modTwo T))) :
    ∃ P : Panel X t, Display.space P.A = S ∧ P.B = D.submatrix id f := by
  obtain ⟨A,ha,hs,_,_,hi⟩ := hI
  have ho : (modTwo T).map (read (ZMod 2) H) = ⊤ := by
    apply OddChart.read_onto_of_rows
    intro i
    obtain ⟨x,hx,_,hr⟩ := hd i
    exact ⟨x,hx,hr⟩
  obtain ⟨U,hU,hf'⟩ := side_of_sum _ _ _ _ _ hi hf hu hh ho
  have hclear : (D.submatrix id f).submatrix id I = 0 := by
    ext i j
    have hd : D.row i ∈ T := he ▸ Submodule.subset_span ⟨i,rfl⟩
    exact congrFun (hz _ hd) j
  refine ⟨⟨p,A,D.submatrix id f,I,ha,hclear,U,by rw [hs,hU],?_⟩,hs,rfl⟩
  intro i
  obtain ⟨x,hx,hl,hr⟩ := hd i
  obtain ⟨hu,ht⟩ := hf' x hx
  refine ⟨_,hu,ht.trans ?_,hl.read f⟩
  funext j
  simp [hr,Pi.single_apply,eq_comm]

/-- Dimension and generators determine the displayed space. -/
theorem join_eq {Y : Type} [Fintype X] [Fintype Y] (P : Panel X t) (Q : Panel Y t)
    (L : Submodule ℚ (X ⊕ Y → ℚ)) (hP : Display.space P.A = left L)
    (hQ : Display.space Q.A = right L) (h : ∀ i, Sum.elim (P.B.row i) (Q.B.row i) ∈ L)
    (ht : finrank ℚ L = finrank ℚ (left L) + finrank ℚ (right L) + t) : P.join Q = L := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (P.matrix Q).row i ∈ L
    rcases i with i | (i | i)
    · have hr : P.A.row i ∈ left L := hP ▸ Submodule.subset_span ⟨i,rfl⟩
      convert (show leftIn ℚ X Y (P.A.row i) ∈ L from hr) using 1
      funext j
      cases j <;> rfl
    · convert h i using 1
      funext j
      cases j <;> rfl
    · have hr : Q.A.row i ∈ right L := hQ ▸ Submodule.subset_span ⟨i,rfl⟩
      convert (show rightIn ℚ X Y (Q.A.row i) ∈ L from hr) using 1
      funext j
      cases j <;> rfl
  · rw [← finrank_modTwo (P.join Q),Panel.modTwo_join,Trace.finrank_glue,
      P.section_eq,Q.section_eq,hP,hQ,finrank_modTwo,finrank_modTwo,ht,
      Nat.card_eq_fintype_card,Fintype.card_fin]

end GroupOptimization.GeneralDeltaIP.Separation
