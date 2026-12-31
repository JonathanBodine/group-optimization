import GeneralDeltaChallenges.RepairCopies
import GeneralDeltaIP.RepairBasics.Results

/-! # Identifying the blocks of a sparse parity section -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Function
open scoped Classical

variable {I : Type} [Fintype I] {U V : Space I} {O D T : Set I} {f : I → Bits I}

private theorem third (large : 3 ≤ T.ncard) (i j : I) :
    ∃ k ∈ T, i ≠ k ∧ j ≠ k := by
  by_contra! bad
  have sub : T ⊆ {i,j} := by
    intro k hk
    by_cases eq : i = k
    · exact Or.inl eq.symm
    exact Or.inr (bad k hk eq).symm
  have bound := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at bound
  omega

/-- A physical reading with at most one deviation from a constant is either
zero on the parity section or agrees with its exceptional coordinate. -/
private theorem readSparse (pr : ParityRead) (ident : IdentityRows V D f)
    (sub : T ⊆ D) (p : I) (one : ∀ i ∈ T, f i p = 1) (thin : sparse f O T)
    (e : I) (he : e ∉ O) (x : Bits I) (hx : x ∈ parityCut f T p) (nz : x e ≠ 0) :
    ∃ i : T, ∀ y ∈ parityCut f T p, y e = y i.val := by
  obtain ⟨c, small⟩ := thin e he
  by_cases all : ∀ i ∈ T, f i e = c
  · have same := pr f T p one e p (c - 1)
      (fun i hi ↦ by rw [all i hi, one i hi]; abel) x hx
    exact (nz (same.trans ((mem_cut.mp hx).2 p rfl))).elim
  push Not at all
  obtain ⟨i, hi, diff⟩ := all
  refine ⟨⟨i,hi⟩, pr f T p one e i c ?_⟩
  intro j hj
  rw [(ident.2 j (sub hj)).2 i (sub hi)]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (by decide : ∀ a b : ZMod 2, a ≠ b → a = 1 + b) _ _ diff
  rw [ite_eq_right eq, zero_add]
  exact by_contra fun ne ↦ eq (Set.ncard_le_one_iff_subsingleton.mp small ⟨hi,diff⟩ ⟨hj,ne⟩)

theorem identifyBlocks_of_rows (sec : RowsSection) (pr : ParityRead) : IdentifyBlocks := by
  intro I _ U V O D S T f p g sectionV ident dbl sub large thin clean
  let W := parityCut f T p
  let P (i : T) := {e | ∀ x ∈ W, x e = x i.val}
  have td := sub.trans dbl.sub
  have rowEq := (sec V D f ident T td).1
  have within : W ≤ V := (cut_le _ _).trans (rowEq.le.trans (cut_le _ _))
  have sectionW : Section U W := by
    unfold W parityCut
    rw [rowEq]
    exact section_cut (section_cut sectionV _) _
  have smaller : W ≤ parityCut f S p :=
    cut_sub (Submodule.span_mono (Set.image_mono sub)) le_rfl
  have unit (i : T) (j : I) (hj : j ∈ T) :
      f i.val j = if j = i.val then 1 else 0 :=
    (ident.2 i.val (td i.property)).2 j (td hj)
  have pairWord (i j : T) : f i.val + f j.val ∈ W := by
    have row (k : T) : f k.val ∈ rows f T := Submodule.subset_span ⟨_,k.property,rfl⟩
    refine mem_cut.mpr ⟨(rows f T).add_mem (row i) (row j), ?_⟩
    rintro _ rfl
    rw [Pi.add_apply, dbl.one _ (sub i.property), dbl.one _ (sub j.property)]
    decide
  have test (i j : T) : ∃ x ∈ W, x i.val = 1 ∧ (i ≠ j → x j.val = 0) := by
    obtain ⟨k, hk, ik, jk⟩ := third large i.val j.val
    let t : T := ⟨k,hk⟩
    refine ⟨_, pairWord i t, ?_, ?_⟩
    · rw [Pi.add_apply, unit i _ i.property, unit t _ i.property]
      simp [t, ik]
    intro ne
    have ji : j.val ≠ i.val := fun h ↦ ne (Subtype.ext h.symm)
    rw [Pi.add_apply, unit i _ j.property, unit t _ j.property]
    simp [t, ji, jk]
  have apart : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := by
    intro i j ne
    obtain ⟨x, hx, one, zero⟩ := test i j
    refine Set.disjoint_left.mpr fun e hi hj ↦ ?_
    exact one_ne_zero (one.symm.trans (((hi x hx).symm.trans (hj x hx)).trans (zero ne)))
  have self (i : T) : i.val ∈ P i := fun _ _ ↦ rfl
  have copy (i : T) : g i.val ∈ P i := fun x hx ↦ dbl.copy _ (smaller hx) _ (sub i.property)
  have marked (e : I) (he : e ∈ O) (x : Bits I) (hx : x ∈ W) (nz : x e ≠ 0) :
      ∃ i : T, e = i.val ∨ e = g i.val := by
    have hit : e ∈ S ∪ g '' S := by_contra fun off ↦ nz (dbl.rest _ (smaller hx) e ⟨he, off⟩)
    have keep (k : I) (hk : k ∈ S) (live : x k ≠ 0) : k ∈ T := by
      have mem := (mem_cut.mp hx).1
      rw [rowEq] at mem
      exact by_contra fun off ↦ live ((mem_cut.mp mem).2 k ⟨dbl.sub hk, off⟩)
    rcases hit with es | ⟨k, hk, rfl⟩
    · exact ⟨⟨e, keep e es nz⟩, .inl rfl⟩
    rw [dbl.copy x (smaller hx) k hk] at nz
    exact ⟨⟨k, keep k hk nz⟩, .inr rfl⟩
  have pairs (i : T) : (P i ∩ O).ncard = 2 := by
    have eq : P i ∩ O = {i.val, g i.val} := by
      ext e
      constructor
      · rintro ⟨ei, eo⟩
        obtain ⟨x,hx,one,_⟩ := test i i
        obtain ⟨j, h⟩ := marked e eo x hx (by rw [ei x hx, one]; exact one_ne_zero)
        have ej : e ∈ P j := h.elim (fun eq ↦ eq.symm ▸ self j) (fun eq ↦ eq.symm ▸ copy j)
        have same : i = j := by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) ei ej
        subst j
        exact h
      rintro (rfl | h)
      · exact ⟨self i, dbl.marked (td i.property)⟩
      change e = g i.val at h
      subst e
      exact ⟨copy i, (dbl.other _ (sub i.property)).1⟩
    rw [eq]
    exact Set.ncard_pair fun h ↦ (dbl.other _ (sub i.property)).2 (h ▸ td i.property)
  have supported : center U (exterior P) ≤ W := by
    obtain ⟨K, eq⟩ := sectionW
    have out : K ⊆ exterior P := by
      intro e he mem
      obtain ⟨i, ei⟩ := Set.mem_iUnion.mp mem
      obtain ⟨x, hx, one, _⟩ := test i i
      have zero := (mem_cut.mp (eq ▸ hx : x ∈ center U K)).2 e he
      exact one_ne_zero (one.symm.trans ((ei x hx).symm.trans zero))
    exact (cut_sub le_rfl out).trans eq.ge
  refine ⟨P, ⟨apart, pairs⟩, ?_, ?_, ?_⟩
  · intro i mem
    have pin : zeroOn (exterior P) (flag (P i)) := fun e he ↦
      Set.indicator_of_notMem (fun h ↦ he (Set.mem_iUnion.mpr ⟨i,h⟩)) _
    have nz : flag (P i) ≠ 0 := fun eq ↦ by
      have h := congrFun eq i.val
      simp [flag, self i] at h
    have big := clean _ (within (supported (mem_cut.mpr ⟨mem,pin⟩))) nz
    have incl : support (flag (P i)) ∩ O ⊆ P i ∩ O := by
      rintro e ⟨live, eo⟩
      exact ⟨by_contra fun off ↦ live (Set.indicator_of_notMem off _), eo⟩
    exact (by decide : ¬ 3 < 2) (big.trans_le ((Set.ncard_le_ncard incl).trans_eq (pairs i)))
  · intro i j
    have eq : flag (P i) + flag (P j) = f i.val + f j.val := by
      funext e
      by_cases active : ∃ k, e ∈ P k
      · obtain ⟨k, hk⟩ := active
        have bit (s : T) : flag (P s) e = f s.val k.val := by
          rw [unit s _ k.property]
          by_cases same : k = s
          · subst s
            simp [flag, hk]
          have ne : k.val ≠ s.val := fun h ↦ same (Subtype.ext h)
          simp [flag, Set.disjoint_left.mp (apart same) hk, ne]
        exact (congrArg₂ (· + ·) (bit i) (bit j)).trans (hk _ (pairWord i j)).symm
      push Not at active
      have zero : (f i.val + f j.val) e = 0 := by
        by_contra nz
        by_cases eo : e ∈ O
        · obtain ⟨k, rfl | rfl⟩ := marked e eo _ (pairWord i j) nz
          · exact active k (self k)
          exact active k (copy k)
        obtain ⟨k, live⟩ := readSparse pr ident td p (fun s hs ↦ dbl.one _ (sub hs))
          thin e eo _ (pairWord i j) nz
        exact active k live
      rw [zero]
      simp [flag, active]
    rw [eq]
    exact section_le sectionW (pairWord i j)
  intro x hx i a ha b hb
  exact (ha x (supported hx)).trans (hb x (supported hx)).symm

end GroupOptimization.GeneralDeltaIP.PairRepair
