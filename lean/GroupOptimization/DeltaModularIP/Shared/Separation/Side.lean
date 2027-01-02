import GroupOptimization.DeltaModularIP.Shared.Panel.Profile
import GroupOptimization.DeltaModularIP.Shared.Separation.Clear

/-!
# Linear readings of cleared words

The private coordinates separate the private summand. Either projection
is injective on the cleared words. Consequently the public readings
extend linearly to all words on either shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Binary Replication Trace

variable {X Z E K : Type} [Field K] {n : ℕ}

/-- The linear trace on the image of the two independent summands. -/
theorem side_of_sum (S : Submodule K (X → K)) (T : Submodule K (E → K))
    (I : Fin n → X) (f : X → E) (H : Z → E)
    (hs : Set.InjOn (read K I) (↑S)) (ht : Set.InjOn (read K f) (↑T))
    (hz : ∀ z ∈ T, read K I (read K f z) = 0)
    (hh : Set.InjOn (read K H) (↑T)) (ho : T.map (read K H) = ⊤) :
    ∃ U : Side K X Z, U.privateSpace = S ∧
      ∀ z ∈ T, read K f z ∈ U.space ∧ U.trace (read K f z) = read K H z := by
  let F : S × T →ₗ[K] (X → K) := S.subtype.coprod ((read K f).comp T.subtype)
  have hF : LinearMap.ker F = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,z⟩ (he : x.val + read K f z.val = 0)
    have hX : x.val = 0 := by
      apply hs x.property S.zero_mem
      simpa [hz z.val z.property] using congrArg (read K I) he
    have hZ : z.val = 0 := by
      apply ht z.property T.zero_mem
      simpa [hX] using he
    exact Prod.ext (Subtype.ext hX) (Subtype.ext hZ)
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective hF
  let g := (read K H).comp (T.subtype.comp ((LinearMap.snd K S T).comp G))
  have hg (p : S × T) : g (F p) = read K H p.2.val := by
    change read K H (G (F p)).2.val = _
    rw [show G (F p) = p from DFunLike.congr_fun hG p]
  have htop : F.range.map g = ⊤ := by
    apply top_unique
    intro y hy
    obtain ⟨z,hz,hzy⟩ := show y ∈ T.map (read K H) by rwa [ho]
    exact ⟨_,⟨(0,⟨z,hz⟩),rfl⟩,(hg _).trans hzy⟩
  refine ⟨⟨F.range,g,htop⟩,?_,?_⟩
  · apply le_antisymm
    · intro v hv
      obtain ⟨⟨x,z⟩,rfl⟩ := hv.1
      have h : read K H z.val = 0 := (hg (x,z)).symm.trans hv.2
      have he : z.val = 0 := hh z.property T.zero_mem (by rwa [map_zero])
      change x.val + read K f z.val ∈ S
      simp [he]
    · intro v hv
      let p : S × T := (⟨v,hv⟩,0)
      have he : F p = v := by
        change v + read K f 0 = v
        simp
      exact ⟨⟨p,he⟩,LinearMap.mem_ker.mpr (show g v = 0 from
        he ▸ (hg p).trans (map_zero _))⟩
  · intro z hz
    let p : S × T := (0,⟨z,hz⟩)
    have he : F p = read K f z := zero_add _
    exact ⟨⟨p,he⟩,show g (read K f z) = _ from he ▸ hg p⟩

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Realizing a panel from a private basis and a shared display -/

namespace GroupOptimization.DeltaModularIP.Shared.Separation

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

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Simultaneous rational and binary panels for an exact cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Binary Replication Saturation

private theorem clear_left {X Y K : Type} [Field K] {p q : ℕ}
    (L : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y) :
    ∀ z ∈ cleared L I J, read K I (read K Sum.inl z) = 0 :=
  fun _ hz ↦ funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz.2) (.inl i)

private theorem clear_right {X Y K : Type} [Field K] {p q : ℕ}
    (L : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y) :
    ∀ z ∈ cleared L I J, read K J (read K Sum.inr z) = 0 :=
  fun _ hz ↦ funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz.2) (.inr i)

/-- All rational and binary private rows and shared lifts can be chosen at
once. Only the section identities are assumed. -/
theorem coordinates :
    open Module in
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (L : Submodule ℚ (X ⊕ Y → ℚ)) (t : ℕ),
      Exact L → finrank ℚ L = finrank ℚ (left L) + finrank ℚ (right L) + t →
      ∃ (P : Panel X t) (Q : Panel Y t), Q.Exterior ∧ P.join Q = L ∧
        Display.space P.A = left L ∧ Display.space Q.A = right L ∧
        P.side.space = copies (modTwo L) Sum.inl ∧ Q.side.space = copies (modTwo L) Sum.inr := by
  intro X Y _ _ L t h ht
  obtain ⟨I,hI⟩ := OddChart.choose (left L) rfl
  obtain ⟨J,hJ⟩ := OddChart.choose (right L) rfl
  obtain ⟨_,he,H,D,hD,hd,hx,_,hh⟩ := select L I J h rfl rfl ht hI hJ
  obtain ⟨P,hP,hB⟩ := realize _ _ I Sum.inl _ D hI
    (by rw [he]; exact injOn_inl L I J h hJ) (clear_left L I J)
    (by rw [he]; exact clear_left _ _ _) hd hx hh
  obtain ⟨Q,hQ,hF⟩ := realize _ _ J Sum.inr _ D hJ
    (by rw [he]; exact injOn_inr L I J h hI) (clear_right L I J)
    (by rw [he]; exact clear_right _ _ _) hd hx hh
  have hrow (i : Fin t) : Sum.elim (P.B.row i) (Q.B.row i) ∈ L := by
    have hl : D.row i ∈ cleared L I J := hd ▸ Submodule.subset_span ⟨i,rfl⟩
    rw [hB,hF]
    convert (show D.row i ∈ L from hl.1) using 1
    funext j
    cases j <;> rfl
  have hL := join_eq P Q L hP hQ hrow ht
  refine ⟨P,Q,⟨H,by rw [hF]; exact hD⟩,hL,hP,hQ,?_,?_⟩
  · rw [← hL,Panel.modTwo_join,Trace.copies_glue_inl]
  · rw [← hL,Panel.modTwo_join,Trace.copies_glue_inr]

end GroupOptimization.DeltaModularIP.Shared.Separation
