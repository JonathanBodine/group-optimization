import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRegionSupports

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

private theorem apexBandSeparation_aux_star {W E : Type} [Fintype E]
    (G : PlaneWall.Graph W E) (simple : ∀ j, G j false ≠ G j true) (nc : NoCut G Set.univ)
    (I O B : Set E) (cover : ∀ e, e ∉ B → e ∈ I ∪ O) (dis : Disjoint I O)
    (split : Splits (sect (cut G) (I ∪ O)) (Subtype.val ⁻¹' I)) :
    ends G I ∩ ends G O ⊆ ends G B := by
  intro v hv
  by_contra out
  obtain ⟨i,hi,b,rfl⟩ := Set.mem_iUnion₂.mp hv.1
  obtain ⟨j,hj,c,hc⟩ := Set.mem_iUnion₂.mp hv.2
  let v := G i b
  let a : W → ZMod 2 := Pi.single v 1
  have other (e : E) (d : Bool) : G e (!d) ≠ G e d := by
    cases d
    · exact (simple e).symm
    exact simple e
  have zero (e) (h₀ : G e false ≠ v) (h₁ : G e true ≠ v) :
      PlaneWall.gradient G a e = 0 := by
    change a (G e true) - a (G e false) = 0
    simp [a,Pi.single_eq_of_ne h₀,Pi.single_eq_of_ne h₁]
  have star : (I ∪ O).indicator (PlaneWall.gradient G a) ∈ cut G := by
    refine ⟨a,funext fun e ↦ ?_⟩
    by_cases he : e ∈ I ∪ O
    · exact (Set.indicator_of_mem he _).symm
    have hm : e ∈ B := by_contra fun h ↦ he (cover e h)
    have far (d : Bool) : G e d ≠ v :=
      fun hd ↦ out (Set.mem_iUnion₂.mpr ⟨e,hm,d,hd⟩)
    rw [Set.indicator_of_notMem he,zero e (far _) (far _)]
  obtain ⟨f,hf⟩ := (independenceAcrossAnnulus_aux_closed (cut G)
    (show I ⊆ I ∪ O from Set.subset_union_left)).mp
    ((exposedLinearForms_aux_split _ _).mp split) _ star
  have ends' (e) (d : Bool) : G e d ∈ ends G Set.univ :=
    Set.mem_iUnion₂.mpr ⟨e,trivial,d,rfl⟩
  have path := nc.2 v (ends' i b) (G i (!b)) ⟨ends' i _,other i b⟩
    (G j (!c)) ⟨ends' j _,fun h ↦ other j c ((show G j (!c) = v from h).trans hc.symm)⟩
  have same := independenceAcrossAnnulus_aux_constant G f (fun e _ h₀ h₁ ↦ by
    rw [hf]
    by_cases h : e ∈ I
    · rw [Set.indicator_of_mem h,zero e h₀.2 h₁.2]
    exact Set.indicator_of_notMem h _) path
  have fj : f (G j true) = f (G j false) :=
    sub_eq_zero.mp (show PlaneWall.gradient G f j = 0 by
      rw [hf,Set.indicator_of_notMem (Set.disjoint_right.mp dis hj)])
  have same' : f (G i (!b)) = f (G i b) := by
    rw [same,← hc]
    cases c
    · exact fj
    exact fj.symm
  have fi : f (G i true) = f (G i false) := by
    cases b
    · exact same'
    exact same'.symm
  have ai : a (G i true) = a (G i false) := sub_eq_zero.mp
    (show PlaneWall.gradient G a i = 0 by
      rw [← Set.indicator_of_mem hi (PlaneWall.gradient G a),← hf]
      exact sub_eq_zero.mpr fi)
  have bad : a (G i (!b)) = a (G i b) := by
    cases b
    · exact ai
    exact ai.symm
  simp [a,v,Pi.single_eq_of_ne (other i b)] at bad

variable {p b α p' : ℕ} {A : Central p b α}

private theorem apexBandSeparation_aux_split (P : Pieces A) (U : Region)
    (ann : U.middle.inner.isSome) (adm : Admissible A U.middle)
    (sep : Disjoint (inside A U.middle) (outside A U.middle))
    (dis : Disjoint (P.inner U) (P.outer U)) :
    Splits (sect P.bar (P.exposed (P.inner U) ∪ P.exposed (P.outer U)))
      (Subtype.val ⁻¹' P.exposed (P.inner U)) := by
  have pol : dual P.U = A.checkV ∨ dual P.U = dual A.checkV := by
    rcases P.polarity with h | h
    · exact .inr (congrArg dual h)
    rw [h,dual_eq,dual_eq,Shared.Binary.dual_dual]
    exact .inl rfl
  have cut := independenceAcrossAnnulus A U.middle ann adm _ pol
  have si : ⋃₀ P.inner U ⊆ inside A U.middle := by
    rintro _ ⟨Y,hY,he⟩
    exact hY.2 he
  have so : ⋃₀ P.outer U ⊆ outside A U.middle := by
    rintro _ ⟨Y,hY,he⟩
    exact hY.2 he
  have split := apexPieceDiameter_aux_project _ si Set.subset_union_left
    (so.trans Set.subset_union_right) (sep.symm.mono_left so) cut
  rw [← Set.sUnion_union] at split
  have transfer := (apexRankTransfer P).2 (P.inner U) (fun _ h ↦ h.1.1)
    (P.outer U) (fun _ h ↦ h.1.1) dis
  have h := (splitsAndComponents _).1 _ (transfer.2.1.mp split) |>.1
  rw [(dualProjectionRank (dual P.bar) _).1,dual_eq,dual_eq,Shared.Binary.dual_dual] at h
  exact h

end

/-- Theorem 8.14, Claim 9 (Inner and outer pieces). Under the standing
assumptions of Step 12, off the chosen band all pieces are inner or outer,
the disk pieces are inner and fringe pieces outer. The section splits and
no vertex off the band is incident with edges of both kinds. -/
theorem apexBandSeparation (p b α p' : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A)
      (S : Supports P p') (F : FlatWalls S),
      let U := F.bandA
      let Jin := P.exposed (P.inner U)
      let Jout := P.exposed (P.outer U)
      (P.family \ P.regionPieces U ⊆ P.inner U ∪ P.outer U) ∧
      P.regionPieces (diskB h) ⊆ P.inner U ∧
      (∀ Y ∈ P.family, (Y ∩ A.fringe).Nonempty → Y ∈ P.outer U) ∧
      Splits (sect P.bar (Jin ∪ Jout)) (Subtype.val ⁻¹' Jin) ∧
      ends S.Γ Jin ∩ ends S.Γ Jout ⊆ ends S.Γ (P.supportEdges U) := by
  by_cases ha : 1 ≤ α
  swap
  · exact Filter.Eventually.of_forall fun _ A ↦ False.elim (ha A.parameters.2.2)
  filter_upwards [apexPieceDiameter p b α,apexRegionSupports p b α p',
    apexRegionSupports_aux_bands α p' ha] with h hd hs large
  intro A he P S F
  subst h
  specialize hd A rfl P
  obtain ⟨_,nc,separate⟩ := hs A rfl P S
  let U := F.bandA
  have mem : U ∈ insert (diskB A.Hc.h) (bands A.Hc.h α p') :=
    Set.mem_insert_of_mem _ F.chosen
  have disk := Set.mem_insert (diskB A.Hc.h) (bands A.Hc.h α p')
  have adm := (S.fit U mem).2
  obtain ⟨centerEq,ne,c,⟨r,hr,lo,gap,wide,thick⟩,ho,fit⟩ := large U F.chosen
  have hn : 0 ≤ theta α := by unfold theta scale; positivity
  have rle : r ≤ U.middle.outer := by linarith
  have adm' : Admissible A U.middle := by
    refine ⟨?_,fun x hx ↦ adm.2 x ?_⟩
    · rw [hr]
      exact ⟨lo,thick⟩
    rw [c] at hx
    exact hx.trans (add_le_add_left ho _)
  have sep : Disjoint (inside A U.middle) (outside A U.middle) := by
    apply Set.disjoint_left.mpr
    rintro e ⟨s,he,sub⟩ out
    obtain rfl := Option.some.inj (he.symm.trans hr)
    obtain ⟨u,hu⟩ := (independenceAcrossAnnulus_aux_sites A e).1
    exact Set.disjoint_left.mp out hu ⟨(sub hu).1,(sub hu).2.trans rle⟩
  have dis : Disjoint (P.inner U) (P.outer U) := by
    apply Set.disjoint_left.mpr
    intro Y h₁ h₂
    have nonempty : Y.Nonempty := by
      rcases show Y ∈ PiecesOf P.U P.groups from h₁.1.1 with ⟨_,_,_,hc⟩|⟨e,_,rfl⟩
      · obtain ⟨e,he⟩ := hc.1
        exact ⟨e.val,he⟩
      exact Set.singleton_nonempty _
    obtain ⟨e,he⟩ := nonempty
    exact Set.disjoint_left.mp sep (h₁.2 he) (h₂.2 he)
  have near {Y} (hy : Y ∈ P.family) {e} (he : e ∈ Y) {u} (hu : u ∈ A.loc e)
      (hq : u ∈ box A.Hc.h (1/4)) {f} (hf : f ∈ Y) {v} (hv : v ∈ A.loc f) :
      ‖coord v - U.c‖ ≤ theta α + ‖coord u - U.c‖ := by
    have a : u ∈ A.locations Y := Set.mem_iUnion₂.mpr ⟨e,he,hu⟩
    have b : v ∈ A.locations Y := Set.mem_iUnion₂.mpr ⟨f,hf,hv⟩
    have t := dist_triangle (coord v) (coord u) U.c
    simp only [dist_eq_norm] at t
    exact t.trans (add_le_add ((hd Y hy u hq a).2 v b u a) le_rfl)
  have route : P.family \ P.regionPieces U ⊆ P.inner U ∪ P.outer U := by
    intro Y hy
    by_cases out : Y ⊆ outside A U.middle
    · exact .inr ⟨hy,out⟩
    obtain ⟨e,he,h⟩ := Set.not_subset.mp out
    obtain ⟨u,hu,hu'⟩ := Set.not_disjoint_iff.mp h
    have avoid (f) (hf : f ∈ Y) (v) (hv : v ∈ A.loc f)
        (inside : v ∈ ballSites A.Hc.h U.middle.c U.middle.outer) :
        v ∈ ballSites A.Hc.h U.middle.c r := by
      by_contra off
      apply hy.2
      apply (apexRegionSupports_aux_meets P U adm).1 Y hy.1
      refine ⟨f,hf,v,hv,inside,?_⟩
      rw [hr]
      exact off
    have small := (avoid e he u hu hu').2
    rw [c] at small
    have q : u ∈ box A.Hc.h (1/4) := fit ⟨hu'.1,by linarith⟩
    refine .inl ⟨hy,fun f hf ↦ ⟨r,hr,fun v hv ↦ avoid f hf v hv ⟨
      (independenceAcrossAnnulus_aux_sites A f).2 hv,?_⟩⟩⟩
    rw [c]
    linarith only [near hy.1 he hu q hf hv,small,wide]
  have split := apexBandSeparation_aux_split P U (by rw [hr]; rfl) adm' sep dis
  refine ⟨route,?_,?_,split,?_⟩
  · intro Y hy
    have off := Set.disjoint_left.mp (separate _ disk U mem ne.symm).1 hy
    obtain ⟨e,he,u,hu,hb⟩ := (apexRegionSupports_aux_meets P _ (S.fit _ disk).2).2 Y hy
    have q := (S.fit _ disk).1 hb
    have small : ‖coord u - U.c‖ ≤ (diskB A.Hc.h).outer := by rw [centerEq]; exact hb.1.2
    refine ⟨⟨hy.1,off⟩,fun f hf ↦ ⟨r,hr,fun v hv ↦ ⟨
      (independenceAcrossAnnulus_aux_sites A f).2 hv,?_⟩⟩⟩
    rw [c]
    linarith only [near hy.1 he hu q hf hv,small,gap]
  · rintro Y hy ⟨e,he,_,fringe⟩
    obtain ⟨v,hv⟩ := (independenceAcrossAnnulus_aux_sites A e).1
    have far : ¬ ‖coord v - U.c‖ ≤ U.outer + theta α := by
      intro close
      have q := fit ⟨(independenceAcrossAnnulus_aux_sites A e).2 hv,close⟩
      apply Set.disjoint_left.mp fringe hv
      have ord : (2 : ℝ) ≤ A.Hc.h := by exact_mod_cast A.Hc.order
      exact ⟨q.1,by linarith [q.2.1],by linarith [q.2.2]⟩
    have off : Y ∉ P.regionPieces U := by
      intro hh
      obtain ⟨f,hf,u,hu,hb⟩ := (apexRegionSupports_aux_meets P U adm).2 Y hh
      apply far
      linarith only [near hy hf hu ((S.fit U mem).1 hb) he hv,hb.1.2]
    rcases route (show Y ∈ P.family \ P.regionPieces U from ⟨hy,off⟩) with inner|outer
    · obtain ⟨s,eq,sub⟩ := inner.2 he
      obtain rfl := Option.some.inj (eq.symm.trans hr)
      have b := (sub hv).2
      rw [c] at b
      exact False.elim (far (by linarith))
    exact outer
  apply apexBandSeparation_aux_star S.Γ S.loopless nc _ _ _
    (fun e he ↦ route ⟨apexRankTransfer_aux_member P e,he⟩)
    (Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp dis a b)
  rwa [S.represents] at split

end GroupOptimization.DeltaModularIP
end
