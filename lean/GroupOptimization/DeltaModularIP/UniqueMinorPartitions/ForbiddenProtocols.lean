import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.ForbiddenProtocolsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

variable {R C S T : Type} [Fintype R] [Fintype T] {P : Data R C S T}
    {p : BottomEnds R T} {m : ℕ}

private def forbiddenProtocols_aux_at (L : List (Step P p)) (j : ℕ) (e : R ⊕ C) :=
  ∃ h : j < L.length, e ∈ L[j].determining ∪ L[j].tests

private def forbiddenProtocols_aux_shore (L : List (Step P p))
    (x : R → ZMod 2) (z : T → ZMod 2) (w : ℕ → R → ZMod 2) :=
  ∀ j e, forbiddenProtocols_aux_at L j e →
    Sum.elim (fun i ↦ w (j+1) i = w j i)
      (fun c ↦ ϑ P p x z c + (w (j+1) ᵥ* P.jump) c = 0) e

private theorem forbiddenProtocols_aux_cons (s : Step P p) (L : List (Step P p))
    (x : R → ZMod 2) (z : T → ZMod 2) (w : ℕ → R → ZMod 2) :
    forbiddenProtocols_aux_shore (s :: L) x z w ↔
      StepEquations P p s.determining x z (w 0) (w 1) ∧
      StepEquations P p s.tests x z (w 0) (w 1) ∧
      forbiddenProtocols_aux_shore L x z (fun j ↦ w (j+1)) := by
  constructor
  · intro h
    refine ⟨fun e he ↦ h 0 e ⟨by simp,Finset.mem_union_left _ he⟩,
      fun e he ↦ h 0 e ⟨by simp,Finset.mem_union_right _ he⟩, ?_⟩
    rintro j e ⟨hj,he⟩
    exact h (j+1) e ⟨by simpa,he⟩
  rintro ⟨d,t,r⟩ (_|j) e ⟨hj,he⟩
  · exact (Finset.mem_union.mp he).elim (d e) (t e)
  exact r j e ⟨by simpa using hj, he⟩

private theorem forbiddenProtocols_aux_run (L : List (Step P p)) (x : R → ZMod 2)
    (z : T → ZMod 2) (w : ℕ → R → ZMod 2) (a : R → ZMod 2) (start : w 0 = a) :
    forbiddenProtocols_aux_shore L x z w ↔ StepTests x z a L ∧
      ∀ j ≤ L.length, w j = runSteps (L.take j) x z a := by
  induction L generalizing w a with
  | nil =>
    simp [forbiddenProtocols_aux_shore, forbiddenProtocols_aux_at, StepTests, runSteps, start]
  | cons s L ih =>
    have chosen : StepEquations P p s.determining x z a (s.next x z a) :=
      Classical.choose_spec (s.unique x z a).exists
    rw [forbiddenProtocols_aux_cons, start, StepTests]
    constructor
    · rintro ⟨d,t,r⟩
      have first := (s.unique x z a).unique d chosen
      obtain ⟨test,run⟩ := (ih (fun j ↦ w (j+1)) _ first).mp r
      refine ⟨⟨first ▸ t,test⟩,?_⟩
      rintro (_|j) hj
      · exact start
      exact run j (Nat.le_of_succ_le_succ hj)
    rintro ⟨⟨t,test⟩,run⟩
    have first : w 1 = s.next x z a := run 1 (by simp)
    refine ⟨first.symm ▸ chosen,first.symm ▸ t,?_⟩
    exact (ih (fun j ↦ w (j+1)) _ first).mpr
      ⟨test,fun j hj ↦ run (j+1) (Nat.succ_le_succ hj)⟩

private def forbiddenProtocols_aux_vert (F : Protocol P p) (i : R) (u : Fin m) :=
  forbiddenProtocols_aux_at F.bottom u.val (.inl i) ∨
  forbiddenProtocols_aux_at F.top (m-1-u.val) (.inl i) ∨
  (u.val = F.bottom.length ∧ i ∈ F.middle)

private def forbiddenProtocols_aux_horiz (F : Protocol P p) (m : ℕ) (c : C) (l : Fin (m+1)) :=
  (0 < l.val ∧ forbiddenProtocols_aux_at F.bottom (l.val-1) (.inr c)) ∨
  (l.val < m ∧ forbiddenProtocols_aux_at F.top (m-1-l.val) (.inr c))

private theorem forbiddenProtocols_aux_free (F : Protocol P p)
    (levels : F.bottom.length + F.top.length + 1 = m)
    (used : F.UsesReading) (count : F.testCount = Fintype.card R) :
    ∃ i, ∃ u : Fin m, ¬forbiddenProtocols_aux_vert F i u := by
  by_contra! all
  have mid : F.middle = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rcases all i ⟨F.bottom.length,by omega⟩ with ⟨lt,_⟩ | ⟨lt,_⟩ | h
    · exact (lt_irrefl _ lt).elim
    · dsimp only at lt
      omega
    exact h.2
  obtain ⟨s,hs,c,hc⟩ := used
  have empty : s.tests.card = 0 := by
    obtain ⟨L,K,e⟩ := List.mem_iff_append.mp hs
    simp only [Protocol.testCount,e,mid,Finset.card_univ,List.map_append,List.map_cons,
      List.sum_append,List.sum_cons] at count
    omega
  have rows (i) : Sum.inl i ∈ s.determining ∪ s.tests := by
    rcases List.mem_append.mp hs with bot | top
    · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp bot
      rcases all i ⟨j,by omega⟩ with ⟨_,h⟩ | ⟨lt,_⟩ | h
      · exact h
      · dsimp only at lt
        omega
      · simp [hj.ne] at h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp top
    rcases all i ⟨m-1-j,by omega⟩ with ⟨lt,_⟩ | h | h
    · dsimp only at lt
      omega
    · change forbiddenProtocols_aux_at F.top (m-1-(m-1-j)) _ at h
      rw [show m-1-(m-1-j) = j by omega] at h
      exact h.choose_spec
    · have := h.1
      dsimp only at this
      omega
  let e : R ↪ R ⊕ C := ⟨Sum.inl,Sum.inl_injective⟩
  have sub : Finset.univ.map e ⊆ s.determining ∪ s.tests := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact rows i
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_union_of_disjoint s.separate,s.count,empty,Finset.card_map,Finset.card_univ,add_zero])
  rw [← eq] at hc
  simp [e] at hc

private theorem forbiddenProtocols_aux_match (F : Protocol P p)
    (levels : F.bottom.length + F.top.length + 1 = m)
    (x : R → ZMod 2) (z : T → ZMod 2) (w : ℕ → R → ZMod 2)
    (lo : w 0 = p (x,z)) (hi : w m = p (x,z) + x) :
    forbiddenSystems_aux_fields P p (forbiddenProtocols_aux_vert F) (forbiddenProtocols_aux_horiz F m) x z w ↔
      forbiddenProtocols_aux_shore F.bottom x z w ∧
      forbiddenProtocols_aux_shore F.top x z (fun j ↦ w (m-j)) ∧
      ∀ i ∈ F.middle, w F.bottom.length i = w (m-F.top.length) i := by
  constructor
  · rintro ⟨_,_,v,h⟩
    refine ⟨?_,?_,?_⟩
    · rintro j (i|c) ⟨hj,e⟩
      · exact (v i ⟨j,by omega⟩ (.inl ⟨hj,e⟩)).symm
      exact h c ⟨j+1,by omega⟩ (.inl ⟨by simp,hj,e⟩)
    · rintro j (i|c) hj
      have lt := hj.1
      have eq : m-1-(m-(j+1)) = j := by omega
      · have u := v i ⟨m-(j+1),by omega⟩ (.inr (.inl (by simpa only [eq] using hj)))
        dsimp only at u
        rw [show m-(j+1)+1 = m-j by omega] at u
        exact u
      have lt := hj.1
      have eq : m-1-(m-(j+1)) = j := by omega
      exact h c ⟨m-(j+1),by omega⟩ (.inr ⟨by dsimp; omega,by simpa only [eq] using hj⟩)
    intro i h
    rw [show m-F.top.length = F.bottom.length+1 by omega]
    exact v i ⟨_,by omega⟩ (.inr (.inr ⟨rfl,h⟩))
  rintro ⟨bot,top,mid⟩
  refine ⟨lo,hi,?_,?_⟩
  · rintro i u (e|e|⟨eq,h⟩)
    · exact (show w (u.val+1) i = w u.val i from bot _ _ e).symm
    · have a : w (m-(m-1-u.val+1)) i = w (m-(m-1-u.val)) i := top _ _ e
      rwa [show m-(m-1-u.val+1) = u.val by omega,show m-(m-1-u.val) = u.val+1 by omega] at a
    rw [eq, show F.bottom.length+1 = m-F.top.length by omega]
    exact mid i h
  rintro c l (⟨pos,e⟩|⟨lt,e⟩)
  · rw [← Nat.sub_add_cancel pos]
    exact bot _ _ e
  rw [← show m-(m-1-l.val+1) = l.val by omega]
  exact top _ _ e

private theorem forbiddenProtocols_aux_solve (F : Protocol P p)
    (levels : F.bottom.length + F.top.length + 1 = m)
    (x : R → ZMod 2) (z : T → ZMod 2) (w : ℕ → R → ZMod 2) :
    forbiddenSystems_aux_fields P p (forbiddenProtocols_aux_vert F) (forbiddenProtocols_aux_horiz F m) x z w ↔
      F.Tests x z ∧
      (∀ j ≤ F.bottom.length, w j = runSteps (F.bottom.take j) x z (p (x,z))) ∧
      ∀ j ≤ F.top.length, w (m-j) = runSteps (F.top.take j) x z (p (x,z) + x) := by
  have eq (lo : w 0 = p (x,z)) (hi : w m = p (x,z) + x) :=
    (forbiddenProtocols_aux_match F levels x z w lo hi).trans
      (and_congr (forbiddenProtocols_aux_run _ _ _ _ _ lo)
        (and_congr (forbiddenProtocols_aux_run _ _ _ (fun j ↦ w (m-j)) _ hi) Iff.rfl))
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,⟨c,d⟩,e⟩ := (eq h.1 h.2.1).mp h
    refine ⟨⟨a,c,?_⟩,b,d⟩
    have u := b _ le_rfl
    have v := d _ le_rfl
    rw [List.take_length] at u v
    rw [← u, ← v]
    exact e
  rintro ⟨⟨a,c,e⟩,b,d⟩
  apply (eq (b 0 (by omega)) (d 0 (by omega))).mpr
  refine ⟨⟨a,b⟩,⟨c,d⟩,?_⟩
  rw [b _ le_rfl,d _ le_rfl,List.take_length,List.take_length]
  exact e

end

/-- Corollary D.31 (Forbidden protocols). A protocol using a reading and having |R₀|
tests cannot reduce to a linear system with a unique solution of zero output for every
z. A submodule is the solution space of homogeneous linear equations in (x,z). -/
theorem forbiddenProtocols {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) (R₀ : Finset R) (C₀ : Finset C)
    (m : ℕ) (_hm : 1 ≤ m) (p : BottomEnds R₀ T) (F : Protocol (P.restrict R₀ C₀) p)
    (levels : F.bottom.length + F.top.length + 1 = m) :
    ¬ (F.UsesReading ∧ F.testCount = R₀.card ∧
      ∃ W : Submodule (ZMod 2) ((R₀ → ZMod 2) × (T → ZMod 2)),
        (∀ x z, F.Tests x z ↔ (x, z) ∈ W) ∧
        UniqueZeroOutput (P.restrict R₀ C₀) (fun x z ↦ (x, z) ∈ W)) := by
  rintro ⟨used,count,W,eq,unique⟩
  have free := forbiddenProtocols_aux_free F levels used (by simpa using count)
  apply forbiddenSystems_aux_potentials (P.restrict R₀ C₀)
    (fun i j x y ↦ hP (Subtype.val ∘ i) (Subtype.val ∘ j) x y)
    p _ (forbiddenProtocols_aux_horiz F m) free
  intro z
  obtain ⟨x,hx,only,out⟩ := unique z
  let w := fun k ↦ if k ≤ F.bottom.length then
      runSteps (F.bottom.take k) x z (p (x,z))
    else runSteps (F.top.take (m-k)) x z (p (x,z) + x)
  have lo (j) (hj : j ≤ F.bottom.length) :
      w j = runSteps (F.bottom.take j) x z (p (x,z)) := ite_eq_left hj
  have hi (j) (hj : j ≤ F.top.length) :
      w (m-j) = runSteps (F.top.take j) x z (p (x,z) + x) := by
    simp [w,show ¬m-j ≤ F.bottom.length by omega,show m-(m-j) = j by omega]
  refine ⟨x,w,(forbiddenProtocols_aux_solve F levels x z w).mpr
    ⟨(eq x z).mpr hx,lo,hi⟩,out,?_⟩
  intro y v hy k hk
  obtain ⟨tests,bot,top⟩ := (forbiddenProtocols_aux_solve F levels y z v).mp hy
  obtain rfl := only y ((eq y z).mp tests)
  by_cases le : k ≤ F.bottom.length
  · exact (bot k le).trans (lo k le).symm
  have bound : m-k ≤ F.top.length := by omega
  simpa only [Nat.sub_sub_self hk] using (top _ bound).trans (hi _ bound).symm

end GroupOptimization.DeltaModularIP
end
