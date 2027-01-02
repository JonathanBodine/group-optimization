import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SignedSumTreesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section SideLemmas

omit [Fintype E]

variable {b l : ℕ} (T : SumTree E b l)

private abbrev sidesOfSumTree_aux_Family := ∀ u, Fin (T.cols u) → ZMod 2

private def sidesOfSumTree_aux_real (y : sidesOfSumTree_aux_Family T) (e : E) :=
  y (T.real e).1 (T.real e).2

private def sidesOfSumTree_aux_valid (y : sidesOfSumTree_aux_Family T) :=
  ∀ u, y u ∈ T.cycles u

private def sidesOfSumTree_aux_agree (y : sidesOfSumTree_aux_Family T) (k : Fin l) :=
  T.trace y k false = T.trace y k true

private def sidesOfSumTree_aux_mix (j : Fin l) (s : Bool)
    (y z : sidesOfSumTree_aux_Family T) : sidesOfSumTree_aux_Family T :=
  fun u ↦ if u ∈ T.subtree j s then y u else z u

private theorem sidesOfSumTree_aux_endpoint (j : Fin l) (s t : Bool) :
    endpoint T.tree j t ∈ T.subtree j s ↔ t = s := by
  cases s <;> cases t <;> simp [SumTree.subtree, endpoint, T.tree.inside, T.tree.outside]

private theorem sidesOfSumTree_aux_trace (j : Fin l) (s : Bool)
    (y z : sidesOfSumTree_aux_Family T) (k : Fin l) (t : Bool) :
    T.trace (sidesOfSumTree_aux_mix T j s y z) k t =
      if endpoint T.tree k t ∈ T.subtree j s then T.trace y k t else T.trace z k t := by
  unfold SumTree.trace sidesOfSumTree_aux_mix
  split <;> rfl

private theorem sidesOfSumTree_aux_join (j : Fin l) (s : Bool)
    (y z : sidesOfSumTree_aux_Family T) {k : Fin l} (ne : j ≠ k)
    (hy : sidesOfSumTree_aux_agree T y k) (hz : sidesOfSumTree_aux_agree T z k) :
    sidesOfSumTree_aux_agree T (sidesOfSumTree_aux_mix T j s y z) k := by
  unfold sidesOfSumTree_aux_agree at *
  rw [sidesOfSumTree_aux_trace, sidesOfSumTree_aux_trace, hy, hz]
  simp only [endpoint, Bool.false_eq_true, ↓reduceIte, signedSumTrees_aux_equal T j s ne]

private theorem sidesOfSumTree_aux_glue (M : BinarySpace E) (rep : T.Represents M)
    (j : Fin l) (x : E → ZMod 2) :
    x ∈ M ↔ ∃ d, T.SideCycle j false x d ∧ T.SideCycle j true x d := by
  rw [rep]
  constructor
  · rintro ⟨y, localMem, real, agree⟩
    have sub (s) : T.MatchedOn (T.subtree j s) x y :=
      ⟨fun u _ ↦ localMem u trivial, fun e _ ↦ real e trivial, fun k _ _ ↦ agree k trivial trivial⟩
    exact ⟨_, ⟨y, sub false, rfl⟩, y, sub true, (agree j trivial trivial).symm⟩
  rintro ⟨d, ⟨y, hy, ey⟩, z, hz, ez⟩
  refine ⟨sidesOfSumTree_aux_mix T j true z y, ?_, ?_, ?_⟩
  · intro u _
    unfold sidesOfSumTree_aux_mix
    split
    · exact hz.1 u ‹_›
    · exact hy.1 u ‹_›
  · intro e _
    unfold sidesOfSumTree_aux_mix
    split
    · exact hz.2.1 e ‹_›
    · exact hy.2.1 e ‹_›
  · intro k _ _
    rw [sidesOfSumTree_aux_trace, sidesOfSumTree_aux_trace]
    by_cases ne : j = k
    · subst k
      simp [sidesOfSumTree_aux_endpoint, ey, ez]
    · have cut := signedSumTrees_aux_equal T j true ne
      change (if T.tree.parent k ∈ T.subtree j true then _ else _) =
        (if T.tree.child k ∈ T.subtree j true then _ else _)
      by_cases h : T.tree.parent k ∈ T.subtree j true
      · rw [ite_eq_left h, ite_eq_left (cut.mp h)]
        exact hz.2.2 _ h (cut.mp h)
      · have h' := mt cut.mpr h
        rw [ite_eq_right h, ite_eq_right h']
        exact hy.2.2 _ h h'

/-- Given the word at one bag, extend across an arbitrary set of edges. -/
private theorem sidesOfSumTree_aux_extend (copies : T.ValidCopies) (J : Finset (Fin l))
    (u : Fin b) (v : Fin (T.cols u) → ZMod 2) (hv : v ∈ T.cycles u) :
    ∃ y : sidesOfSumTree_aux_Family T, sidesOfSumTree_aux_valid T y ∧
      (∀ k ∈ J, sidesOfSumTree_aux_agree T y k) ∧ y u = v := by
  induction J using Finset.induction_on generalizing u with
  | empty =>
    refine ⟨Pi.single u v, ?_, by simp, Pi.single_eq_same _ _⟩
    intro a
    by_cases h : a = u
    · subst a
      simpa using hv
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  | @insert j J hj ih =>
    obtain ⟨y, hy, agree, eq⟩ := ih u v hv
    obtain ⟨s, hs⟩ : ∃ s, u ∈ T.subtree j s := by
      by_cases inT : u ∈ T.subtree j true
      · exact ⟨true, inT⟩
      · exact ⟨false, inT⟩
    obtain ⟨w, hw, ew⟩ := (copies j (!s)).1 (T.trace y j s)
    obtain ⟨z, hz, ag, ze⟩ := ih _ w hw
    have eqz : T.trace z j (!s) = T.trace y j s := by rw [SumTree.trace, ze]; exact ew
    refine ⟨sidesOfSumTree_aux_mix T j s y z, ?_, ?_, (ite_eq_left hs).trans eq⟩
    · intro a
      unfold sidesOfSumTree_aux_mix
      split
      · exact hy _
      · exact hz _
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · unfold sidesOfSumTree_aux_agree
        rw [sidesOfSumTree_aux_trace, sidesOfSumTree_aux_trace]
        cases s <;> simp [sidesOfSumTree_aux_endpoint] at eqz ⊢ <;> first | exact eqz.symm | exact eqz
      · exact sidesOfSumTree_aux_join T j s y z (fun e ↦ hj (e.symm ▸ h)) (agree k h) (ag k h)

private theorem sidesOfSumTree_aux_full (copies : T.ValidCopies) (j : Fin l)
    (s : Bool) (d : Fin (T.size j) → ZMod 2) : ∃ x, T.SideCycle j s x d := by
  obtain ⟨v, hv, eq⟩ := (copies j s).1 d
  obtain ⟨y, good, ag, matchV⟩ :=
    sidesOfSumTree_aux_extend T copies Finset.univ _ v hv
  exact ⟨sidesOfSumTree_aux_real T y, y,
    ⟨fun u _ ↦ good u, fun _ _ ↦ rfl, fun k _ _ ↦ ag k (Finset.mem_univ _)⟩,
    by rw [SumTree.trace, matchV]; exact eq⟩

/-- A family supported on one copy, with zero trace at every other copy. -/
private theorem sidesOfSumTree_aux_one (copies : T.ValidCopies) (j : Fin l) (s : Bool)
    (d : Fin (T.size j) → ZMod 2) (hd : d ∈ T.separatorLine j) :
    ∃ y : sidesOfSumTree_aux_Family T, sidesOfSumTree_aux_valid T y ∧
      sidesOfSumTree_aux_real T y = 0 ∧ T.trace y j s = d ∧
      (∀ t, t ≠ s → T.trace y j t = 0) ∧
      ∀ k, k ≠ j → ∀ t, T.trace y k t = 0 := by
  obtain ⟨v, hv, sub, eq⟩ := ((copies j s).2 d).mp hd
  let u := endpoint T.tree j s
  let y : sidesOfSumTree_aux_Family T := Pi.single u v
  have atU : y u = v := Pi.single_eq_same _ _
  have off (a) (ne : a ≠ u) : y a = 0 := Pi.single_eq_of_ne ne _
  have hit (p : Σ u, Fin (T.cols u)) (nz : y p.1 p.2 ≠ 0) :
      ∃ i, p = ⟨u, T.copy j s i⟩ := by
    rcases p with ⟨a, c⟩
    change y a c ≠ 0 at nz
    by_cases h : a = u
    · subst a
      rw [atU] at nz
      obtain ⟨i, rfl⟩ := sub nz
      exact ⟨i, rfl⟩
    · exact (nz (congrFun (off a h) c)).elim
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a = u
    · subst a
      rw [atU]
      exact hv
    · rw [off _ h]
      exact Submodule.zero_mem _
  · funext e
    by_contra h
    obtain ⟨i, loc⟩ := hit (T.real e) h
    have clash := T.placement.1 (a₁ := .inl e) (a₂ := .inr ⟨j, s, i⟩) loc
    cases clash
  · change y u ∘ _ = _
    rw [atU]
    exact eq
  · intro t ne
    have diff : endpoint T.tree j t ≠ u := fun h ↦ ne
      ((sidesOfSumTree_aux_endpoint T j s t).mp
        (h.symm ▸ (sidesOfSumTree_aux_endpoint T j s s).mpr rfl))
    unfold SumTree.trace
    rw [off _ diff]
    rfl
  · intro k ne t
    funext i
    by_contra h
    obtain ⟨a, loc⟩ := hit ⟨endpoint T.tree k t, T.copy k t i⟩ h
    have clash := T.placement.1 (a₁ := .inr ⟨k, t, i⟩) (a₂ := .inr ⟨j, s, a⟩) loc
    exact ne (congrArg Sigma.fst (Sum.inr.inj clash))

private theorem sidesOfSumTree_aux_restrict (j : Fin l) (s : Bool)
    (y : sidesOfSumTree_aux_Family T) (good : sidesOfSumTree_aux_valid T y)
    (real : sidesOfSumTree_aux_real T y = 0) :
    sidesOfSumTree_aux_valid T (sidesOfSumTree_aux_mix T j s y 0) ∧
    sidesOfSumTree_aux_real T (sidesOfSumTree_aux_mix T j s y 0) = 0 := by
  constructor
  · intro a
    unfold sidesOfSumTree_aux_mix
    split
    · exact good _
    · exact Submodule.zero_mem _
  · funext e
    unfold sidesOfSumTree_aux_real sidesOfSumTree_aux_mix
    split
    · exact congrFun real e
    · rfl

private theorem sidesOfSumTree_aux_sub (y z : sidesOfSumTree_aux_Family T)
    (k : Fin l) (t : Bool) :
    T.trace (y-z) k t = T.trace y k t - T.trace z k t := rfl

/-- With all real elements zero and one separator exposed, the boundary word
belongs to the supported line. Remove an internal edge and clear its trace
using a cycle supported on the copy facing the exposed separator. -/
private theorem sidesOfSumTree_aux_clear (copies : T.ValidCopies) (J : Finset (Fin l))
    (j : Fin l) (outside : j ∉ J) (s : Bool) (y : sidesOfSumTree_aux_Family T)
    (good : sidesOfSumTree_aux_valid T y) (real : sidesOfSumTree_aux_real T y = 0)
    (ag : ∀ k ∈ J, sidesOfSumTree_aux_agree T y k)
    (off : ∀ k ∉ J, k ≠ j → ∀ t, T.trace y k t = 0) :
    T.trace y j s ∈ T.separatorLine j := by
  induction J using Finset.induction_on generalizing j y s with
  | empty =>
    refine ((copies j s).2 _).mpr ⟨_, good _, ?_, rfl⟩
    let u := endpoint T.tree j s
    intro a hit
    let eval := fun p : Σ v, Fin (T.cols v) ↦ y p.1 p.2
    obtain ⟨e | ⟨k, t, i⟩, h⟩ := T.placement.2 ⟨u, a⟩
    · exact (hit ((congrArg eval h.symm).trans (congrFun real e))).elim
    · by_cases kj : k = j
      · subst k
        have eq : endpoint T.tree j t = u := congrArg Sigma.fst h
        have ts : t = s := (sidesOfSumTree_aux_endpoint T j s t).mp
          (eq.symm ▸ (sidesOfSumTree_aux_endpoint T j s s).mpr rfl)
        subst t
        exact ⟨i, eq_of_heq (Sigma.mk.inj h).2⟩
      · exact (hit ((congrArg eval h.symm).trans (congrFun (off k (by simp) kj t) i))).elim
  | @insert k J hk ih =>
    obtain ⟨jk, hj⟩ := not_or.mp (mt Finset.mem_insert.mpr outside)
    obtain ⟨t, ht⟩ : ∃ t, endpoint T.tree j s ∈ T.subtree k t := by
      by_cases inT : endpoint T.tree j s ∈ T.subtree k true
      · exact ⟨true, inT⟩
      · exact ⟨false, inT⟩
    let piece (a : Bool) := sidesOfSumTree_aux_mix T k a y 0
    have restrict (a) := sidesOfSumTree_aux_restrict T k a y good real
    have matched (a) (i) (hi : i ∈ J) : sidesOfSumTree_aux_agree T (piece a) i := by
      have ne : k ≠ i := fun e ↦ hk (e.symm ▸ hi)
      exact sidesOfSumTree_aux_join T k a y 0 ne (ag _ (Finset.mem_insert_of_mem hi)) rfl
    have vanish (a) (i) (hi : i ∉ J) (ik : i ≠ k) (ij : i ≠ j) (b) :
        T.trace (piece a) i b = 0 := by
      unfold piece
      rw [sidesOfSumTree_aux_trace, off i (mt Finset.mem_insert.mp (not_or.mpr ⟨ik, hi⟩)) ij]
      split <;> rfl
    have line : T.trace (piece (!t)) k (!t) ∈ T.separatorLine k := by
      refine ih k hk (!t) _ (restrict _).1 (restrict _).2 (matched _) ?_
      intro i hi ik a
      by_cases ij : i = j
      · subst i
        have other : endpoint T.tree j s ∉ T.subtree k (!t) := by
          cases t <;> simp [SumTree.subtree] at ht ⊢ <;> exact ht
        have no : endpoint T.tree j a ∉ T.subtree k (!t) := by
          have same := signedSumTrees_aux_equal T k (!t) (Ne.symm jk)
          cases a <;> cases s <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte, same]
            at other ⊢ <;> exact other
        unfold piece
        rw [sidesOfSumTree_aux_trace, ite_eq_right no]
        rfl
      exact vanish _ _ hi ik ij _
    have agree := ag k (Finset.mem_insert_self _ _)
    have transfer : T.trace (piece t) k t ∈ T.separatorLine k := by
      unfold piece at line ⊢
      simp only [sidesOfSumTree_aux_trace, sidesOfSumTree_aux_endpoint, ↓reduceIte] at line ⊢
      unfold sidesOfSumTree_aux_agree at agree
      cases t <;> simp only [Bool.not_true, Bool.not_false, agree] at line ⊢ <;> exact line
    obtain ⟨z, hz, zr, zt, za, zo⟩ := sidesOfSumTree_aux_one T copies k t _ transfer
    have cleared : T.trace (piece t - z) j s ∈ T.separatorLine j := by
      refine ih j hj s _ (fun u ↦ (T.cycles u).sub_mem ((restrict t).1 u) (hz u)) ?_ ?_ ?_
      · change sidesOfSumTree_aux_real T (piece t) - sidesOfSumTree_aux_real T z = 0
        rw [(restrict t).2, zr, sub_zero]
      · intro i hi
        have ne : i ≠ k := fun e ↦ hk (e ▸ hi)
        unfold sidesOfSumTree_aux_agree
        rw [sidesOfSumTree_aux_sub, sidesOfSumTree_aux_sub, zo i ne, zo i ne, matched t i hi]
      · intro i hi ij a
        rw [sidesOfSumTree_aux_sub]
        by_cases ik : i = k
        · subst i
          by_cases h : a = t
          · subst a
            rw [zt, sub_self]
          have h₁ : T.trace (piece t) k a = 0 := by
            unfold piece
            rw [sidesOfSumTree_aux_trace, sidesOfSumTree_aux_endpoint, ite_eq_right h]
            rfl
          rw [h₁, za a h, sub_zero]
        rw [vanish t i hi ik ij, zo i ik, sub_zero]
    rw [sidesOfSumTree_aux_sub, zo j jk, sub_zero] at cleared
    unfold piece at cleared
    rw [sidesOfSumTree_aux_trace, ite_eq_left ht] at cleared
    exact cleared

private theorem sidesOfSumTree_aux_line (copies : T.ValidCopies) (j : Fin l)
    (s : Bool) (d : Fin (T.size j) → ZMod 2) :
    T.SideCycle j s 0 d ↔ d ∈ T.separatorLine j := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    let z := sidesOfSumTree_aux_mix T j s y 0
    have eq : T.trace z j s = T.trace y j s := by
      unfold z
      rw [sidesOfSumTree_aux_trace, ite_eq_left ((sidesOfSumTree_aux_endpoint T j s s).mpr rfl)]
    rw [← eq]
    refine sidesOfSumTree_aux_clear T copies (Finset.univ.erase j) j (by simp) s z ?_ ?_ ?_ ?_
    · intro a
      unfold z sidesOfSumTree_aux_mix
      split
      · exact hy.1 _ ‹_›
      · exact Submodule.zero_mem _
    · funext e
      unfold sidesOfSumTree_aux_real z sidesOfSumTree_aux_mix
      split
      · exact hy.2.1 e ‹_›
      · rfl
    · intro k hk
      have cut := signedSumTrees_aux_equal T j s (Finset.mem_erase.mp hk).1.symm
      unfold sidesOfSumTree_aux_agree z
      rw [sidesOfSumTree_aux_trace, sidesOfSumTree_aux_trace]
      change (if T.tree.parent k ∈ T.subtree j s then _ else _) =
        (if T.tree.child k ∈ T.subtree j s then _ else _)
      rw [cut]
      split
      · exact hy.2.2 _ (cut.mpr ‹_›) ‹_›
      · rfl
    · intro k hk ne
      exact (hk (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩)).elim
  · intro h
    obtain ⟨y, good, zero, eq, _, off⟩ := sidesOfSumTree_aux_one T copies j s d h
    refine ⟨y, ⟨fun u _ ↦ good u, fun e _ ↦ congrFun zero e, ?_⟩, eq⟩
    intro k hp hc
    have ne : k ≠ j := by
      rintro rfl
      have a := (sidesOfSumTree_aux_endpoint T k s false).mp hp
      have b := (sidesOfSumTree_aux_endpoint T k s true).mp hc
      exact Bool.false_ne_true (a.trans b.symm)
    rw [off k ne, off k ne]

private theorem sidesOfSumTree_aux_change (j : Fin l) (s : Bool)
    {x x' : E → ZMod 2} {d : Fin (T.size j) → ZMod 2} (h : T.SideCycle j s x d)
    (same : ∀ e ∈ T.shore j s, x e = x' e) : T.SideCycle j s x' d := by
  obtain ⟨y, ⟨good, real, ag⟩, eq⟩ := h
  exact ⟨y, ⟨good, fun e he ↦ (real e he).trans (same e he), ag⟩, eq⟩

private def sidesOfSumTree_aux_relation (j : Fin l) (s : Bool) :
    Submodule (ZMod 2) ((E → ZMod 2) × (Fin (T.size j) → ZMod 2)) where
  carrier := {p | T.SideCycle j s p.1 p.2}
  zero_mem' := ⟨0, ⟨fun _ _ ↦ Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, rfl⟩
  add_mem' := by
    rintro a b ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
    refine ⟨y+z, ⟨fun u hu ↦ (T.cycles u).add_mem (hy.1 u hu) (hz.1 u hu),
      fun e he ↦ congrArg₂ (· + ·) (hy.2.1 e he) (hz.2.1 e he), ?_⟩, congrArg₂ (· + ·) ey ez⟩
    exact fun k hp hc ↦ congrArg₂ (· + ·) (hy.2.2 k hp hc) (hz.2.2 k hp hc)
  smul_mem' := by
    rintro c a ⟨y, hy, ey⟩
    exact ⟨c • y, ⟨fun u hu ↦ (T.cycles u).smul_mem c (hy.1 u hu),
      fun e he ↦ congrArg (c • ·) (hy.2.1 e he),
      fun k hp hc ↦ congrArg (c • ·) (hy.2.2 k hp hc)⟩, congrArg (c • ·) ey⟩

end SideLemmas

/-- Count the projections and kernels of the same side relation in both orders. -/
private theorem sidesOfSumTree_aux_conn {b l : ℕ} (T : SumTree E b l) (M : BinarySpace E) (rep : T.Represents M)
    (copies : T.ValidCopies) (j : Fin l) :
    conn (dual M) (T.shore j true) = T.size j - finrank (ZMod 2) (T.separatorLine j) := by
  let S := T.shore j true
  let A := sidesOfSumTree_aux_relation T j true
  let p := (Binary.restrictCoords (ZMod 2) S).comp
    (LinearMap.fst (ZMod 2) (E → ZMod 2) (Fin (T.size j) → ZMod 2))
  let q := LinearMap.snd (ZMod 2) (E → ZMod 2) (Fin (T.size j) → ZMod 2)
  have line := sidesOfSumTree_aux_line T copies j
  have glue := sidesOfSumTree_aux_glue T M rep j
  have full := sidesOfSumTree_aux_full T copies j
  have hp : A.map p = Binary.project M S := by
    ext v
    constructor
    · rintro ⟨⟨x, d⟩, hx, rfl⟩
      obtain ⟨w, hw⟩ := full false d
      let y := fun e ↦ if e ∈ S then x e else w e
      refine ⟨y, (glue _).mpr ⟨d, ?_, ?_⟩, funext fun i ↦ ite_eq_left i.property⟩
      · exact sidesOfSumTree_aux_change T _ _ hw fun _ he ↦ (ite_eq_right he).symm
      · exact sidesOfSumTree_aux_change T _ _ hx fun _ he ↦ (ite_eq_left he).symm
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, _, h⟩ := (glue _).mp hx
      exact ⟨(x, d), h, rfl⟩
  have hq : A.map q = ⊤ := by
    refine eq_top_iff.mpr fun d _ ↦ ?_
    obtain ⟨x, h⟩ := full true d
    exact ⟨(x, d), h, rfl⟩
  have lineImage : (A ⊓ LinearMap.ker p).map q = T.separatorLine j := by
    ext d
    constructor
    · rintro ⟨⟨x, d⟩, ⟨hx, hz⟩, rfl⟩
      exact (line true d).mp (sidesOfSumTree_aux_change T _ _ hx
        (fun e he ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨e, he⟩))
    · intro h
      exact ⟨(0, d), ⟨(line true d).mpr h, LinearMap.mem_ker.mpr rfl⟩, rfl⟩
  have sectionImage : (A ⊓ LinearMap.ker q).map p = Binary.sectionSpace M S := by
    ext v
    constructor
    · rintro ⟨⟨x, d⟩, ⟨hx, hz⟩, rfl⟩
      have zero : d = 0 := LinearMap.mem_ker.mp hz
      subst d
      let y := S.indicator x
      have hy : y ∈ M := by
        apply (glue y).mpr
        refine ⟨0, sidesOfSumTree_aux_change T _ _
          ((line false 0).mpr (Submodule.zero_mem _)) ?_,
          sidesOfSumTree_aux_change T _ _ hx ?_⟩
        · exact fun e he ↦ (Set.indicator_of_notMem (show e ∉ S from he) x).symm
        · exact fun e he ↦ (Set.indicator_of_mem (show e ∈ S from he) x).symm
      exact Binary.mem_sectionSpace.mpr ⟨y, hy,
        funext fun i ↦ Set.indicator_of_notMem i.property _,
        funext fun i ↦ Set.indicator_of_mem i.property _⟩
    · intro h
      obtain ⟨x, hx, zero, rfl⟩ := Binary.mem_sectionSpace.mp h
      obtain ⟨d, left, right⟩ := (glue _).mp hx
      have hd := (line false d).mp (sidesOfSumTree_aux_change T _ _ left
        (fun e he ↦ congrFun zero ⟨e, he⟩))
      have diff := A.sub_mem (show (x, d) ∈ A from right)
        (show (0, d) ∈ A from (line true d).mpr hd)
      rw [Prod.mk_sub_mk, sub_zero, sub_self] at diff
      exact ⟨(x, 0), ⟨diff, LinearMap.mem_ker.mpr rfl⟩, rfl⟩
  have a := Binary.finrank_map_add_finrank_inf_ker A p
  have b := Binary.finrank_map_add_finrank_inf_ker A q
  have c := Binary.finrank_map_add_finrank_inf_ker (A ⊓ LinearMap.ker p) q
  have d := Binary.finrank_map_add_finrank_inf_ker (A ⊓ LinearMap.ker q) p
  rw [hp] at a
  rw [hq, finrank_top, finrank_pi, Fintype.card_fin] at b
  rw [lineImage, inf_assoc, inf_comm (LinearMap.ker p)] at c
  rw [sectionImage, inf_assoc] at d
  rw [conn_eq, dual_eq, Binary.cutOrder_dual]
  have := Binary.cutOrder_add_finrank_sectionSpace M S
  change Binary.cutOrder M S = _
  omega

/-- Corollary 6.5 (Sides of a sum tree). Cycles are precisely the gluings across j.
Each side has full separator projection and the specified supported cycles. The
connectivity of the column matroid, represented by the dual of its cycle space M,
equals the separator size less the dimension of the supported line. -/
theorem sidesOfSumTree {b l : ℕ} (T : SumTree E b l) (M : BinarySpace E)
    (represents : T.Represents M) (copies : T.ValidCopies) (j : Fin l) :
    (∀ x, x ∈ M ↔ ∃ d, T.SideCycle j false x d ∧ T.SideCycle j true x d) ∧
    (∀ s, (∀ d, ∃ x, T.SideCycle j s x d) ∧
      (∀ d, T.SideCycle j s 0 d ↔ d ∈ T.separatorLine j)) ∧
    (let c := conn (dual M) (T.shore j true)
     c = T.size j - finrank (ZMod 2) (T.separatorLine j) ∧
       (T.size j = 0 → c = 0) ∧ (T.size j = 1 → c = 1) ∧ (T.size j = 3 → c = 2)) := by
  refine ⟨sidesOfSumTree_aux_glue T M represents j, fun s ↦
    ⟨sidesOfSumTree_aux_full T copies j s, sidesOfSumTree_aux_line T copies j s⟩, ?_⟩
  have h := sidesOfSumTree_aux_conn T M represents copies j
  refine ⟨h, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · omega
  · rw [h, SumTree.separatorLine, ite_eq_right (show T.size j ≠ 3 by omega), finrank_bot,
      Nat.sub_zero, e]
  · have nz : (1 : Fin (T.size j) → ZMod 2) ≠ 0 :=
      fun eq ↦ one_ne_zero (congrFun eq ⟨0, by omega⟩)
    rw [h, SumTree.separatorLine, ite_eq_left e, finrank_span_singleton nz, e]

end GroupOptimization.DeltaModularIP
end
