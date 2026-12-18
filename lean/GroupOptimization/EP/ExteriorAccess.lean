module

public import GroupOptimization.EP.WallReturns

@[expose] public section

noncomputable section

namespace GroupOptimization.WallAccess

open GroupOptimization.GainGraphs
open scoped Classical BigOperators

variable {V E G : Type*} {D : GainMultidigraph V E G} {w : ℕ}

variable [AddCommGroup G]

theorem surviving_of_cycleAccess (W : InteriorWall D w) (M : AddSubgroup G) (N : ℕ)
    (h : NailCycleAccess W M N) : SurvivingNailWalks W M N := by
  intro X hx
  obtain ⟨n, C, hc, hgain, P, Q, hp, hp', hpX, hq, hq', hqX⟩ := h X hx
  let R := joinWalks P Q (hp'.trans hq.symm)
  by_cases hR : R.gain ∈ M
  · let PC := joinWalks P C.toWalk hp'
    let T := joinWalks PC Q (C.closed.trans hq.symm)
    refine ⟨T, ⟨n, hp.symm⟩, ⟨n, hq'.symm⟩, joinWalks_avoids _ _ _
      (joinWalks_avoids _ _ _ hpX hc) hqX, ?_⟩
    intro ht
    rw [show T.gain = C.gain + R.gain by
      simp [T, PC, R, SimpleCycle.gain, Walk.gain, joinWalks, add_left_comm]] at ht
    exact hgain ((M.add_mem_cancel_right hR).mp ht)
  · exact ⟨R, ⟨n, hp.symm⟩, ⟨n, hq'.symm⟩, joinWalks_avoids _ _ _ hpX hqX, hR⟩

variable (M : AddSubgroup G)

def liftArcs (z : G ⧸ M) : List E → List (E × (G ⧸ M))
  | [] => []
  | e :: es => (e, z) :: liftArcs (z + QuotientAddGroup.mk' M (D.gain e)) es

private theorem liftArcs_fst (es : List E) (z : G ⧸ M) :
    (liftArcs (D := D) M z es).map Prod.fst = es := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih => simp [liftArcs, ih]

theorem liftArcs_follows {u v : V} {es : List E} (h : Follows D u es v) (z : G ⧸ M) :
    Follows (quotientLift D M) (u,z) (liftArcs (D := D) M z es)
      (v,z + QuotientAddGroup.mk' M (es.map D.gain).sum) := by
  induction es generalizing u z with
  | nil => simpa [liftArcs, Follows] using h
  | cons e es ih =>
    refine ⟨Prod.ext h.1 rfl, ?_⟩
    simpa [quotientLift, add_assoc] using ih h.2 (z + QuotientAddGroup.mk' M (D.gain e))

def liftWalk (P : Walk D) (z : G ⧸ M) : Walk (quotientLift D M) :=
  ⟨(P.start,z), (P.finish, z + QuotientAddGroup.mk' M P.gain), _, liftArcs_follows M P.follows z⟩

theorem project_follows {u v : V × (G ⧸ M)} {es : List (E × (G ⧸ M))}
    (h : Follows (quotientLift D M) u es v) : Follows D u.1 (es.map Prod.fst) v.1 ∧
    v.2 = u.2 + QuotientAddGroup.mk' M ((es.map Prod.fst).map D.gain).sum := by
  induction es generalizing u with
  | nil =>
    obtain rfl : u = v := h
    simp [Follows]
  | cons e es ih =>
    obtain ⟨hs, ht⟩ := ih h.2
    refine ⟨⟨congrArg Prod.fst h.1, hs⟩, ?_⟩
    have hz : e.2 = u.2 := congrArg Prod.snd h.1
    simpa [quotientLift, hz, add_assoc] using ht

def projectWalk (P : Walk (quotientLift D M)) : Walk D :=
  ⟨P.start.1, P.finish.1, P.arcs.map Prod.fst, (project_follows M P.follows).1⟩

theorem projectWalk_verts (P : Walk (quotientLift D M)) :
    (projectWalk M P).verts = P.verts.map Prod.fst := by
  simp [projectWalk, Walk.verts, List.map_map, quotientLift, Function.comp_def]

theorem liftWalk_verts (P : Walk D) (z : G ⧸ M) :
    (liftWalk M P z).verts.map Prod.fst = P.verts := by
  rw [← projectWalk_verts]
  simp [projectWalk, liftWalk, Walk.verts, liftArcs_fst]

theorem projected_congestion [Fintype G] {N : ℕ} (U : ArcLinkage (quotientLift D M) N) :
    Congestion (fun i ↦ projectWalk M (U.path i).toWalk) (Fintype.card (G ⧸ M)) := by
  classical
  intro x
  let I := Finset.univ.filter fun i ↦ x ∈ (projectWalk M (U.path i).toWalk).verts
  have each (i : I) : ∃ z : G ⧸ M, (x,z) ∈ (U.path i.val).toWalk.verts := by
    have hi := (Finset.mem_filter.mp i.property).2
    rw [projectWalk_verts] at hi
    obtain ⟨⟨_,z⟩, hz, rfl⟩ := List.mem_map.mp hi
    exact ⟨z, hz⟩
  choose z hz using each
  have inj : Function.Injective z := by
    intro i j he
    by_contra hne
    have hij : i.val ≠ j.val := fun h ↦ hne (Subtype.ext h)
    exact U.disjoint hij (hz i) (he ▸ hz j)
  change I.card ≤ _
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective z inj

theorem lifted_of_surviving [Fintype G] [Fintype V] (W : InteriorWall D w) {N : ℕ}
    (h : SurvivingNailWalks W M N) : ∃ P : Fin N → Walk D, LiftedFamily W M P := by
  classical
  let S := Finset.univ.filter fun p : V × (G ⧸ M) ↦ isNail W p.1 ∧ p.2 = 0
  let T := Finset.univ.filter fun p : V × (G ⧸ M) ↦ isNail W p.1 ∧ p.2 ≠ 0
  obtain ⟨U, hs, ht⟩ := arcMenger (D := quotientLift D M) S T N (by
    intro X hx
    obtain ⟨P, hp, hq, hX, hM⟩ := h (X.image Prod.fst) (lt_of_le_of_lt Finset.card_image_le hx)
    refine ⟨liftWalk M P 0, by simpa [S, liftWalk] using hp, ?_, ?_⟩
    · simp [T, liftWalk, hq, QuotientAddGroup.mk'_apply, hM]
    · intro v hv hmem
      have hv' := List.mem_map_of_mem (f := Prod.fst) hv
      rw [liftWalk_verts] at hv'
      exact hX _ hv' (Finset.mem_image_of_mem _ hmem))
  let P := fun i ↦ projectWalk M (U.path i).toWalk
  have h₁ (i : Fin N) : isNail W (U.path i).start.1 ∧ (U.path i).start.2 = 0 :=
    (Finset.mem_filter.mp (hs (by simp [ArcLinkage.starts]))).2
  have h₂ (i : Fin N) : isNail W (U.path i).finish.1 ∧ (U.path i).finish.2 ≠ 0 :=
    (Finset.mem_filter.mp (ht (by simp [ArcLinkage.ends]))).2
  refine ⟨P, ⟨U, fun i ↦ ⟨Prod.ext rfl (h₁ i).2, rfl, (h₂ i).2, rfl⟩⟩,
    fun i ↦ ⟨(h₁ i).1, (h₂ i).1, ?_⟩, projected_congestion M U, ?_⟩
  · intro hg
    apply (h₂ i).2
    have hz := (project_follows M (U.path i).follows).2
    change (U.path i).finish.2 = (U.path i).start.2 + QuotientAddGroup.mk' M (P i).gain at hz
    simpa [(h₁ i).2, QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff _).mpr hg] using hz
  · intro x
    exact (projected_congestion M U x).trans
      (Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective M))

omit [AddCommGroup G] in
/-- Split an arc list at a vertex different from the two endpoints. The two
resulting walks are strictly shorter, even when the original walk repeats vertices. -/
theorem split_inside (P : Walk D) {x : V} (hx : x ∈ P.verts)
    (hs : x ≠ P.start) (ht : x ≠ P.finish) :
    ∃ A B : Walk D, A.start = P.start ∧ A.finish = x ∧ B.start = x ∧ B.finish = P.finish ∧
      P.arcs = A.arcs ++ B.arcs ∧ A.arcs.length < P.arcs.length ∧ B.arcs.length < P.arcs.length := by
  obtain ⟨e, he, hend⟩ := List.mem_map.mp ((List.mem_cons.mp hx).resolve_left hs)
  obtain ⟨l,r,hlist⟩ := List.append_of_mem he
  have hl : P.arcs = (l ++ [e]) ++ r := by simpa using hlist
  have hf := P.follows
  rw [hl, follows_append] at hf
  obtain ⟨v, h₁, h₂⟩ := hf
  have hv : v = x := by
    obtain ⟨_, _, hlast⟩ := (follows_append l [e]).mp h₁
    exact hlast.2.symm.trans hend
  subst v
  have hr : r ≠ [] := by
    rintro rfl
    exact ht h₂
  exact ⟨⟨P.start,x,_,h₁⟩, ⟨x,P.finish,_,h₂⟩, rfl, rfl, rfl, rfl, hl,
    by simp [hl, List.length_pos_iff.mpr hr], by simp [hl]; omega⟩

/-- One step of marking: split at fresh wall visits until the only fresh
atoms visited are the two endpoint atoms of the selected infix. -/
theorem fresh_piece (W : InteriorWall D w) (H : Finset (Atom w)) (P : Walk D)
    (hg : P.gain ∉ M) {a b : Atom w} (ha : inAtom W P.start a) (hb : inAtom W P.finish b)
    (han : a ∉ H) (hbn : b ∉ H) :
    ∃ (Q : Walk D) (c d : Atom w), Q.arcs.IsInfix P.arcs ∧ Q.gain ∉ M ∧
      inAtom W Q.start c ∧ inAtom W Q.finish d ∧ c ∉ H ∧ d ∉ H ∧
      ∀ v ∈ Q.verts, ∀ t, inAtom W v t → t ∈ H ∨ t = c ∨ t = d := by
  classical
  by_cases hall : ∀ v ∈ P.verts, ∀ t, inAtom W v t → t ∈ H ∨ t = a ∨ t = b
  · exact ⟨P, a, b, ⟨[],[],by simp⟩, hg, ha, hb, han, hbn, hall⟩
  push Not at hall
  obtain ⟨x, hx, t, hxt, htn, hta, htb⟩ := hall
  obtain ⟨A, B, hAs, hAt, hBs, hBt, hab, hA, hB⟩ := split_inside P hx
    (fun he ↦ hta (atom_unique W hxt (he ▸ ha)))
    (fun he ↦ htb (atom_unique W hxt (he ▸ hb)))
  have gain : P.gain = A.gain + B.gain := by simp [Walk.gain, hab]
  by_cases hga : A.gain ∈ M
  · have hgb : B.gain ∉ M := fun hm ↦ hg (gain ▸ M.add_mem hga hm)
    obtain ⟨Q,c,d,hi,hQ⟩ := fresh_piece W H B hgb (hBs ▸ hxt) (hBt ▸ hb) htn hbn
    exact ⟨Q,c,d,hi.trans ⟨A.arcs, [], by simpa using hab.symm⟩, hQ⟩
  · obtain ⟨Q,c,d,hi,hQ⟩ := fresh_piece W H A hga (hAs ▸ ha) (hAt ▸ hxt) han htn
    exact ⟨Q,c,d,hi.trans ⟨[], B.arcs, by simpa using hab.symm⟩, hQ⟩
termination_by P.arcs.length

omit [AddCommGroup G] in
/-- A marked nail atom forbids at most the congestion many parents, since
it represents a single vertex. Interior atoms can never be nail endpoints. -/
theorem parents_at_marks {N : ℕ} (W : InteriorWall D w) (P : Fin N → Walk D) (m : ℕ)
    (hc : Congestion P m) (H : Finset (Atom w)) :
    ∃ B : Finset (Fin N), B.card ≤ H.card * m ∧
      ∀ i ∉ B, ∀ n, W.nail n ∈ (P i).verts → nailAtom n ∉ H := by
  classical
  let hit (a : Atom w) := Finset.univ.filter fun i ↦
    ∃ n, nailAtom n = a ∧ W.nail n ∈ (P i).verts
  have hinj : Function.Injective (nailAtom (w := w)) := by
    rintro ⟨a,t⟩ ⟨b,s⟩ he
    cases t <;> cases s <;> simp_all [nailAtom]
  refine ⟨H.biUnion hit, Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ ?_), ?_⟩
  · by_cases h : ∃ n, nailAtom n = a
    · obtain ⟨n,rfl⟩ := h
      apply (Finset.card_le_card _).trans (hc (W.nail n))
      intro i hi
      obtain ⟨b,hb,hp⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj hb ▸ hp⟩
    · suffices hit a = ∅ by simp [this]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        let ⟨n,hn,_⟩ := (Finset.mem_filter.mp hi).2
        h ⟨n,hn⟩
  · intro i hi n hn hmark
    exact hi (Finset.mem_biUnion.mpr ⟨_, hmark, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n,rfl,hn⟩⟩)

private structure PieceChoice (D : GainMultidigraph V E G) (w N : ℕ) where
  parent : Fin N
  walk : Walk D
  firstAtom : Atom w
  lastAtom : Atom w

private def PieceChoice.atoms {N : ℕ} (q : PieceChoice D w N) : Finset (Atom w) :=
  {q.firstAtom, q.lastAtom}

omit [AddCommGroup G] in
private theorem PieceChoice.card_atoms {N : ℕ} (q : PieceChoice D w N) : q.atoms.card ≤ 2 :=
  (Finset.card_insert_le _ _).trans_eq (by simp)

private def partialMarks {ι : Type*} {N : ℕ} (U : Finset ι) (f : ι → PieceChoice D w N) :=
  U.biUnion fun i ↦ (f i).atoms

private def PieceValid {N : ℕ} (W : InteriorWall D w) (M : AddSubgroup G)
    (P : Fin N → Walk D) (q : PieceChoice D w N) (H : Finset (Atom w)) : Prop :=
  q.walk.arcs.IsInfix (P q.parent).arcs ∧ q.walk.gain ∉ M ∧
  inAtom W q.walk.start q.firstAtom ∧ inAtom W q.walk.finish q.lastAtom ∧
  ∀ v ∈ q.walk.verts, ∀ a, inAtom W v a → a ∈ H

private theorem PieceValid.mono {N : ℕ} {W : InteriorWall D w} {M : AddSubgroup G}
    {P : Fin N → Walk D} {q : PieceChoice D w N} {H H' : Finset (Atom w)}
    (h : PieceValid W M P q H) (hsub : H ⊆ H') : PieceValid W M P q H' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun v hv a ha ↦ hsub (h.2.2.2.2 v hv a ha)⟩

/-- Fill a finite set of slots. Earlier slots keep their pieces, while their
coverage condition is monotone as new endpoint atoms are marked. -/
private theorem partial_marking {ι : Type*} [Fintype ι] [DecidableEq ι] {N m : ℕ}
    (W : InteriorWall D w) (M : ι → AddSubgroup G) (P : ι → Fin N → Walk D)
    (hp : ∀ i, (∀ j, isNail W (P i j).start ∧ isNail W (P i j).finish ∧
      (P i j).gain ∉ M i) ∧ Congestion (P i) m)
    (hN : (2*m+1) * Fintype.card ι < N) (U : Finset ι) :
    ∃ f : ι → PieceChoice D w N,
      (∀ i ∈ U, PieceValid W (M i) (P i) (f i) (partialMarks U f)) ∧
      (U : Set ι).InjOn (fun i ↦ (f i).parent) ∧
      (U : Set ι).Pairwise (fun i j ↦ Disjoint (f i).atoms (f j).atoms) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    let j : Fin N := ⟨0, by omega⟩
    have init (i : ι) : Nonempty (PieceChoice D w N) := by
      obtain ⟨n, _⟩ := ((hp i).1 j).1
      exact ⟨⟨j, P i j, nailAtom n, nailAtom n⟩⟩
    exact ⟨fun i ↦ (init i).some, by simp, by simp, by simp⟩
  | @insert i U hi ih =>
    obtain ⟨f, hvalid, hinj, hdis⟩ := ih
    let H := partialMarks U f
    have hH : H.card ≤ U.card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun j _ ↦ (f j).card_atoms)
    obtain ⟨B, hB, hgood⟩ := parents_at_marks W (P i) m (hp i).2 H
    let olds := U.image fun j ↦ (f j).parent
    have hcr : (B ∪ olds).card < N := calc
      (B ∪ olds).card ≤ B.card + olds.card := Finset.card_union_le _ _
      _ ≤ (U.card * 2) * m + U.card := Nat.add_le_add (hB.trans (Nat.mul_le_mul_right _ hH))
        Finset.card_image_le
      _ = (2*m+1) * U.card := by ring
      _ ≤ (2*m+1) * Fintype.card ι := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
      _ < N := hN
    obtain ⟨j,hj⟩ : ∃ j : Fin N, j ∉ B ∪ olds := by
      by_contra! hall
      have he : B ∪ olds = Finset.univ := Finset.eq_univ_of_forall hall
      simp [he] at hcr
    have hjB := (Finset.notMem_union.mp hj).1
    have hjO := (Finset.notMem_union.mp hj).2
    obtain ⟨⟨n,hn⟩,⟨n',hn'⟩,hg⟩ := (hp i).1 j
    have as := hn ▸ nail_inAtom W n
    have at' := hn' ▸ nail_inAtom W n'
    obtain ⟨Q,c,d,hsub,hg',hc,hd,hcn,hdn,hcover⟩ :=
      fresh_piece (M i) W H _ hg as at'
        (hgood j hjB n (hn ▸ start_mem_verts _))
        (hgood j hjB n' (hn' ▸ finish_mem_verts _))
    let q : PieceChoice D w N := ⟨j,Q,c,d⟩
    let g := Function.update f i q
    have gi : g i = q := Function.update_self ..
    have gu {k : ι} (hk : k ∈ U) : g k = f k :=
      Function.update_of_ne (show k ≠ i from fun e ↦ hi (e ▸ hk)) ..
    have marks_eq : partialMarks (insert i U) g = q.atoms ∪ H := by
      rw [partialMarks, Finset.biUnion_insert, gi]
      exact congrArg _ (Finset.biUnion_congr rfl (fun k hk ↦ congrArg PieceChoice.atoms (gu hk)))
    have disj : Disjoint q.atoms H := by
      rw [Finset.disjoint_left]
      intro a ha
      have hor : a = c ∨ a = d := by simpa [q, PieceChoice.atoms] using ha
      rcases hor with rfl | rfl
      · exact hcn
      · exact hdn
    have subH {k : ι} (hk : k ∈ U) : (f k).atoms ⊆ H :=
      fun _ ha ↦ Finset.mem_biUnion.mpr ⟨k,hk,ha⟩
    have hne {k : ι} (hk : k ∈ U) : j ≠ (f k).parent :=
      fun h ↦ hjO (h ▸ Finset.mem_image_of_mem _ hk)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro k hk
      rw [marks_eq]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [gi]
        refine ⟨hsub,hg',hc,hd,fun x hx a ha ↦ ?_⟩
        rcases hcover _ hx _ ha with h | rfl | rfl
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (by simp [q, PieceChoice.atoms])
        · exact Finset.mem_union_left _ (by simp [q, PieceChoice.atoms])
      · rw [gu hk]
        exact (hvalid k hk).mono Finset.subset_union_right
    · intro k hk0 l hl0 he
      change (g k).parent = (g l).parent at he
      rcases Finset.mem_insert.mp hk0 with rfl | hk <;> rcases Finset.mem_insert.mp hl0 with rfl | hl
      · rfl
      · rw [gi, gu hl] at he
        exact (hne hl he).elim
      · rw [gu hk, gi] at he
        exact (hne hk he.symm).elim
      · rw [gu hk, gu hl] at he
        exact hinj hk hl he
    · intro k hk0 l hl0 hkl
      rcases Finset.mem_insert.mp hk0 with rfl | hk <;> rcases Finset.mem_insert.mp hl0 with rfl | hl
      · contradiction
      · rw [gi, gu hl]
        exact disj.mono_right (subH hl)
      · rw [gu hk, gi]
        exact (disj.mono_right (subH hk)).symm
      · rw [gu hk, gu hl]
        exact hdis hk hl hkl

omit [AddCommGroup G] in
private theorem near_rows (a : Fin w) :
    (Finset.univ.filter (fun r : Fin w ↦ a.val ≤ r.val+2 ∧ r.val ≤ a.val+2)).card ≤ 5 := by
  classical
  let S := Finset.univ.filter (fun r : Fin w ↦ a.val ≤ r.val+2 ∧ r.val ≤ a.val+2)
  let f (r : S) : Fin 5 := ⟨r.val.val+2-a.val, by
    have h := (Finset.mem_filter.mp r.property).2
    omega⟩
  have hf : Function.Injective f := by
    intro r s he
    obtain ⟨hr,_⟩ := (Finset.mem_filter.mp r.property).2
    obtain ⟨hs,_⟩ := (Finset.mem_filter.mp s.property).2
    have eq := congrArg Fin.val he
    apply Subtype.ext
    apply Fin.ext
    change r.val.val+2-a.val = s.val.val+2-a.val at eq
    omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

private def nearCols (a j : Col w) : Prop :=
  ∃ k ≤ 3, (a.val+k)%(2*w) = j.val ∨ (j.val+k)%(2*w) = a.val

private theorem near_cols (a : Col w) : (Finset.univ.filter (nearCols a)).card ≤ 7 := by
  classical
  have : NeZero (2*w) := a.neZero
  let f (i : Fin 7) : Col w :=
    if i.val ≤ 3 then a + Fin.ofNat (2*w) i.val else a - Fin.ofNat (2*w) (i.val-3)
  have forward (j : Col w) (k : ℕ) : (j+Fin.ofNat (2*w) k).val = (j.val+k)%(2*w) := by
    simp [Fin.val_add,Fin.ofNat, Nat.add_mod_mod]
  suffices Finset.univ.filter (nearCols a) ⊆ Finset.univ.image f from
    (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  intro j hj
  obtain ⟨k,hk, h | h⟩ := (Finset.mem_filter.mp hj).2
  · refine Finset.mem_image.mpr ⟨⟨k,by omega⟩,Finset.mem_univ _,?_⟩
    simpa [f,hk] using Fin.ext ((forward a k).trans h)
  · have he : j + Fin.ofNat (2*w) k = a := Fin.ext ((forward j k).trans h)
    by_cases hz : k = 0
    · subst k
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simpa [f] using he.symm⟩
    · refine Finset.mem_image.mpr ⟨⟨k+3,by omega⟩,Finset.mem_univ _,?_⟩
      simp [f,show ¬ k+3 ≤ 3 by omega,← he]

omit [AddCommGroup G] in
theorem badAtoms_bound (W : InteriorWall D w) (X : Finset V) :
    (badAtoms W X).card ≤ 5 * (5*X.card) * (7*X.card) := by
  classical
  let H := hitAtoms W X
  let rows := H.biUnion fun a ↦ Finset.univ.filter fun r : Fin w ↦
    a.1.1.val ≤ r.val+2 ∧ r.val ≤ a.1.1.val+2
  let cols := H.biUnion fun a ↦ Finset.univ.filter (nearCols a.1.2)
  have hr : rows.card ≤ X.card*5 :=
    (Finset.card_biUnion_le_card_mul H _ 5 (fun a _ ↦ near_rows a.1.1)).trans
      (Nat.mul_le_mul_right _ (card_hitAtoms W X))
  have hc : cols.card ≤ X.card*7 :=
    (Finset.card_biUnion_le_card_mul H _ 7 (fun a _ ↦ near_cols a.1.2)).trans
      (Nat.mul_le_mul_right _ (card_hitAtoms W X))
  have sub : badAtoms W X ⊆ (rows ×ˢ cols) ×ˢ Finset.univ := by
    intro a ha
    obtain ⟨⟨t,ht,hrow⟩,u,hu,hcol⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨t,(mem_hitAtoms W).mpr ht,Finset.mem_filter.mpr ⟨by simp,hrow⟩⟩,
       Finset.mem_biUnion.mpr ⟨u,(mem_hitAtoms W).mpr hu,Finset.mem_filter.mpr ⟨by simp,hcol⟩⟩⟩,
      Finset.mem_univ _⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ = rows.card*cols.card*5 := by simp
    _ ≤ (X.card*5)*(X.card*7)*5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hc)
    _ = _ := by ring

private theorem visits_parent {P Q : Walk D} (hi : P.arcs.IsInfix Q.arcs)
    (hP : P.arcs ≠ []) {v : V} (hv : v ∈ P.verts) : v ∈ Q.verts := by
  obtain ⟨e,he, hs | ht⟩ := positive_walk_incidence P hP hv
  · exact hs ▸ tail_mem_verts Q (hi.sublist.subset he)
  · exact ht ▸ head_mem_verts Q (hi.sublist.subset he)

theorem pieces_hit_bound [Fintype G] {K : AddSubgroup G} {p N : ℕ} (W : InteriorWall D w)
    {P : Overgroup K → Fin N → Walk D} {S : Selection D w K p N}
    (hs : MarkedPieces W P S) (m : ℕ) (M : Overgroup K) (hc : Congestion (P M) m)
    (X : Finset V) :
    (Finset.univ.filter fun i : Fin p ↦ ¬(S.piece (M,i)).Avoids X).card ≤ m*X.card := by
  classical
  let hit (x : V) := Finset.univ.filter fun i : Fin N ↦ x ∈ (P M i).verts
  let T := Finset.univ.filter fun i : Fin p ↦ ¬(S.piece (M,i)).Avoids X
  have sub : T.image (S.parent M) ⊆ X.biUnion hit := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have bad := (Finset.mem_filter.mp hi).2
    unfold Walk.Avoids at bad
    push Not at bad
    obtain ⟨v,hv,hX⟩ := bad
    obtain ⟨hi,hg,_⟩ := hs.1 (M,i)
    have hne : (S.piece (M,i)).arcs ≠ [] := by
      intro he
      exact hg (by simp [Walk.gain,he])
    exact Finset.mem_biUnion.mpr ⟨v,hX,Finset.mem_filter.mpr ⟨Finset.mem_univ _,visits_parent hi hne hv⟩⟩
  calc
    T.card = (T.image (S.parent M)).card := (Finset.card_image_of_injective _ (S.parent M).injective).symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ X.card*m := Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ hc x
    _ = _ := Nat.mul_comm ..

theorem exists_good_piece [Fintype G] {K : AddSubgroup G} {N : ℕ} (W : InteriorWall D w)
    {P : Overgroup K → Fin N → Walk D}
    {S : Selection D w K (pieceCount (Fintype.card G)) N} (hs : MarkedPieces W P S)
    (M : Overgroup K) (hc : Congestion (P M) (Fintype.card G))
    (X : Finset V) (hX : X.card ≤ 2*(Fintype.card G-2)) :
    ∃ i, Disjoint (endpointAtoms S (M,i)) (badAtoms W X) ∧ (S.piece (M,i)).Avoids X := by
  classical
  let m := Fintype.card G
  let p := pieceCount m
  let hit := Finset.univ.filter fun i : Fin p ↦ ¬(S.piece (M,i)).Avoids X
  let bad := Finset.univ.filter fun i : Fin p ↦ ¬ Disjoint (endpointAtoms S (M,i)) (badAtoms W X)
  have witnesses (i : bad) : ∃ a ∈ badAtoms W X, a ∈ endpointAtoms S (M,i.val) := by
    have h := (Finset.mem_filter.mp i.property).2
    obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨a,hb,ha⟩
  choose a ha hb using witnesses
  let f (i : bad) : badAtoms W X := ⟨a i,ha i⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra h
    have hn : (M,i.val) ≠ (M,j.val) := fun h' ↦ h (Subtype.ext (congrArg Prod.snd h'))
    have he' : a i = a j := congrArg Subtype.val he
    exact (Finset.disjoint_left.mp (hs.2.1 hn)) (hb i) (he' ▸ hb j)
  have hbad : bad.card ≤ (badAtoms W X).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hm : 0 < m := Fintype.card_pos
  have hx : X.card ≤ 2*m := hX.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hlt : (bad ∪ hit).card < p := calc
    _ ≤ bad.card + hit.card := Finset.card_union_le _ _
    _ ≤ 5*(5*X.card)*(7*X.card) + m*X.card :=
      Nat.add_le_add (hbad.trans (badAtoms_bound W X)) (pieces_hit_bound W hs m M hc X)
    _ ≤ 5*(5*(2*m))*(7*(2*m)) + m*(2*m) := by gcongr
    _ < p := by dsimp [p,pieceCount]; nlinarith [Nat.mul_pos hm hm]
  by_contra! hn
  have he : bad ∪ hit = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases h : Disjoint (endpointAtoms S (M,i)) (badAtoms W X)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn i h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp [he] at hlt

theorem returnHeight_pos [Fintype G] {K : AddSubgroup G} (hK : K ≠ ⊤) (h : ℕ) :
    0 < returnHeight K h := by
  have hq := quotient_card_gt_one hK
  dsimp only [returnHeight]
  split <;> omega

theorem combine_spectrum_subset [Fintype E] (S T : Finset E) :
    gainSpectrum (combineArcs (onArcs D S) (onArcs D T)) ⊆ gainSpectrum D := by
  apply spectrum_subset_of_embedding (f := id) Function.injective_id (g := Sum.elim Subtype.val Subtype.val)
  all_goals intro e; cases e <;> rfl

theorem mem_outsideWall [Fintype E] (W : InteriorWall D w) (b n : ℕ) {e : E} :
    e ∈ outsideWall W b n ↔ ∃ s, ¬ s.inBand b n ∧ e ∈ (W.path s).arcs := by
  rw [outsideWall, Finset.mem_sdiff,mem_wallArcs,mem_bandArcs]
  constructor
  · rintro ⟨⟨s,hs⟩,h⟩
    exact ⟨s,fun hb ↦ h ⟨s,hb,hs⟩,hs⟩
  · rintro ⟨s,hb,hs⟩
    refine ⟨⟨s,hs⟩,?_⟩
    rintro ⟨t,ht,he⟩
    exact hb (segment_arc_unique W hs he ▸ ht)

omit [AddCommGroup G] in
private theorem port_row [Fintype V] (W : InteriorWall D w) {b n : ℕ} (hn : 0 < n)
    {t : Bool} {v : V} (hv : v ∈ ports W b n t Finset.univ) :
    ∃ (r : Fin w) (j : Col w), inRows b n r.val ∧ v = W.nail ((r,j),t) := by
  obtain ⟨r,j,_,hr,he⟩ := (Finset.mem_filter.mp hv).2
  exact ⟨r,j,by unfold inRows; split at hr <;> omega,he⟩

private theorem port_incident [Fintype V] [Fintype E] (W : InteriorWall D w)
    {b n : ℕ} (hn : 0 < n) {t : Bool} {v : V} (hv : v ∈ ports W b n t Finset.univ) :
    v ∈ incidentVerts (onArcs D (bandArcs W b n)) := by
  obtain ⟨r,j,hr,rfl⟩ := port_row W hn hv
  apply (incident_band W b n).mpr
  refine ⟨.split r j,hr,?_⟩
  cases t
  · exact (W.ends (.split r j)).1 ▸ start_mem_verts _
  · exact (W.ends (.split r j)).2 ▸ finish_mem_verts _

private theorem marked_avoids_band [Fintype E] [Fintype G] {K : AddSubgroup G} {p N : ℕ}
    (W : InteriorWall D w) {P : Overgroup K → Fin N → Walk D} {S : Selection D w K p N}
    (hs : MarkedPieces W P S) {b n : ℕ} (hc : CleanBand S b n)
    (i : Overgroup K × Fin p) {x : V} (hx : x ∈ (S.piece i).verts) :
    x ∉ incidentVerts (onArcs D (bandArcs W b n)) := by
  intro h
  obtain ⟨a,ha,hrow⟩ := band_vertex_atom W b n h
  have hm := hs.1 i |>.2.2.2.2 x hx a ha
  have hfar := hc.2.2.2 a hm
  unfold inRows at hrow
  omega

omit [AddCommGroup G] in
/-- A segment outside the band with an endpoint on a band row is a spoke
gap crossing its boundary. Its inner nail is the corresponding port. -/
private theorem boundary_port [Fintype V] (W : InteriorWall D w) {b n : ℕ}
    {s : Segment w} (hs : ¬ s.inBand b n) {a : Nail w}
    (ha : a = s.ends.1 ∨ a = s.ends.2) (hr : inRows b n a.1.1.val) :
    W.nail a ∈ ports W b n a.2 Finset.univ := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,a.1.1,a.1.2,Finset.mem_univ _,?_,rfl⟩
  cases s with
  | split _ _ | ring _ _ =>
    rcases ha with rfl | rfl <;> exact (hs hr).elim
  | spoke t j =>
    rcases ha with rfl | rfl <;> cases hd : downward j <;>
      simp [Segment.ends,hd,Segment.inBand,nextRow,inRows] at hs hr ⊢ <;> omega

private theorem nail_contact (W : InteriorWall D w) {s : Segment w} {a : Nail w}
    (hx : W.nail a ∈ (W.path s).toWalk.verts) : a = s.ends.1 ∨ a = s.ends.2 := by
  rcases segment_vertex_cases _ (W.positive s) hx with h | h | h
  · exact Or.inl (W.nail.injective (h.trans (W.ends s).1))
  · exact Or.inr (W.nail.injective (h.trans (W.ends s).2))
  · exact (W.avoidsNails s a h).elim

theorem exterior_geometry [Fintype V] [Fintype E] [Fintype G] {K : AddSubgroup G} {p N : ℕ}
    (W : InteriorWall D w) {P : Overgroup K → Fin N → Walk D} {S : Selection D w K p N}
    (hs : MarkedPieces W P S) {b n : ℕ} (hc : CleanBand S b n) :
    let A := ports W b n true Finset.univ
    let B := ports W b n false Finset.univ
    let F := onArcs D (exteriorArcs W S b n)
    let R := onArcs D (bandArcs W b n)
    ExteriorPorts F A B ∧ incidentVerts F ∩ incidentVerts R ⊆ (↑A : Set V) ∪ ↑B := by
  classical
  dsimp only
  have classify {e : E} (he : e ∈ exteriorArcs W S b n) :
      (∃ s, ¬ s.inBand b n ∧ e ∈ (W.path s).arcs) ∨ ∃ i, e ∈ (S.piece i).arcs := by
    simpa [exteriorArcs,mem_outsideWall] using he
  have clean := marked_avoids_band W hs hc
  have contact {x : V} (hb : x ∈ incidentVerts (onArcs D (bandArcs W b n)))
      {s : Segment w} (hno : ¬s.inBand b n) (hx : x ∈ (W.path s).toWalk.verts) :
      ∃ a : Nail w, x = W.nail a ∧ inRows b n a.1.1.val ∧ (a = s.ends.1 ∨ a = s.ends.2) := by
    obtain ⟨t,ht,hv⟩ := (incident_band W b n).mp hb
    have hne : s ≠ t := fun h ↦ hno (h ▸ ht)
    rcases (segment_contacts W hne hx hv).2 with he | he
    · have he' := he.trans (W.ends t).1
      exact ⟨_,he',(band_rows ht).1,nail_contact W (he' ▸ hx)⟩
    · have he' := he.trans (W.ends t).2
      exact ⟨_,he',(band_rows ht).2.1,nail_contact W (he' ▸ hx)⟩
  constructor
  · constructor
    · apply Finset.disjoint_left.mpr
      intro v hA hB
      obtain ⟨r,j,_,hv⟩ := port_row W hc.2.1 hA
      obtain ⟨s,k,_,hv'⟩ := port_row W hc.2.1 hB
      exact Bool.noConfusion (congrArg Prod.snd (W.nail.injective (hv.symm.trans hv')))
    · rintro ⟨e,he⟩
      constructor
      · intro hd
        have hb := port_incident W hc.2.1 hd
        rcases classify he with ⟨s,hno,hmem⟩ | ⟨i,hmem⟩
        · obtain ⟨r,j,hr,heq⟩ := port_row W hc.2.1 hd
          change D.dst e = W.nail ((r,j),true) at heq
          obtain ⟨a,ha,_,h₁ | h₂⟩ := contact hb hno (head_mem_verts _ hmem)
          · exact head_ne_start _ hmem (ha.trans (h₁ ▸ (W.ends s).1.symm))
          · have h : ((r,j),true) = s.ends.2 := (W.nail.injective (heq.symm.trans ha)).trans h₂
            cases s with
            | split r' j' => exact hno ((show r = r' from congrArg (fun z : Nail w ↦ z.1.1) h) ▸ hr)
            | ring _ _ => cases h
            | spoke _ k => cases hk : downward k <;> simp [Segment.ends,hk] at h
        · exact clean i (head_mem_verts _ hmem) hb
      · intro hs'
        have hb := port_incident W hc.2.1 hs'
        rcases classify he with ⟨s,hno,hmem⟩ | ⟨i,hmem⟩
        · obtain ⟨r,j,hr,heq⟩ := port_row W hc.2.1 hs'
          change D.src e = W.nail ((r,j),false) at heq
          obtain ⟨a,ha,_,h₁ | h₂⟩ := contact hb hno (tail_mem_verts _ hmem)
          · have h : ((r,j),false) = s.ends.1 := (W.nail.injective (heq.symm.trans ha)).trans h₁
            cases s with
            | split r' j' => exact hno ((show r = r' from congrArg (fun z : Nail w ↦ z.1.1) h) ▸ hr)
            | ring _ _ => cases h
            | spoke _ k => cases hk : downward k <;> simp [Segment.ends,hk] at h
          · exact tail_ne_finish _ hmem (ha.trans (h₂ ▸ (W.ends s).2.symm))
        · exact clean i (tail_mem_verts _ hmem) hb
  · rintro x ⟨hout,hb⟩
    have visited {e : E} (he : e ∈ exteriorArcs W S b n) (hv : ∀ P : Walk D, e ∈ P.arcs → x ∈ P.verts) :
        ∃ s, ¬s.inBand b n ∧ x ∈ (W.path s).toWalk.verts := by
      rcases classify he with ⟨s,hno,hs⟩ | ⟨i,hp⟩
      · exact ⟨s,hno,hv _ hs⟩
      · exact (clean i (hv _ hp) hb).elim
    obtain ⟨s,hno,hv⟩ : ∃ s, ¬s.inBand b n ∧ x ∈ (W.path s).toWalk.verts := by
      rcases hout with ⟨⟨e,he⟩,rfl⟩ | ⟨⟨e,he⟩,rfl⟩
      · exact visited he (fun P hp ↦ tail_mem_verts P hp)
      · exact visited he (fun P hp ↦ head_mem_verts P hp)
    obtain ⟨a,rfl,hr,he⟩ := contact hb hno hv
    have hp := boundary_port W hno he hr
    cases h : a.2
    · exact Or.inr (h ▸ hp)
    · exact Or.inl (h ▸ hp)

structure BandFrame (w : ℕ) where
  b : ℕ
  n : ℕ
  hb : 0 < b
  hn : 0 < n
  hw : b+n < w

namespace BandFrame

variable (F : BandFrame w) (W : InteriorWall D w) (X : Finset V) [Fintype V] [Fintype E]

private abbrev extGraph := onArcs D (outsideWall W F.b F.n)
private abbrev entry (x : V) := ∃ a ∈ ports W F.b F.n true Finset.univ, CanReach (F.extGraph W) X a x
private abbrev exit (x : V) := ∃ b ∈ ports W F.b F.n false Finset.univ, CanReach (F.extGraph W) X x b

private def rim (d : Bool) : Fin w := ⟨if d then F.b+F.n-1 else F.b,
  by have := F.hw; cases d <;> simp <;> omega⟩
private def beyond (d : Bool) (r : Fin w) := if d then F.b+F.n ≤ r.val else r.val < F.b
private def cleanCol (j : Col w) := j ∉ (hitAtoms W X).image (·.1.2)
private def cleanRow (r : Fin w) := r ∉ (hitAtoms W X).image (·.1.1)
private def safeSegment (s : Segment w) :=
  nailAtom s.ends.1 ∉ hitAtoms W X ∧ nailAtom s.ends.2 ∉ hitAtoms W X ∧ s.atom ∉ hitAtoms W X

omit [AddCommGroup G] [Fintype E] [Fintype V] in
private theorem clean_coord {α : Type*} [DecidableEq α] (f : Atom w → α) {a : Atom w}
    (hc : f a ∉ (hitAtoms W X).image f) : a ∉ hitAtoms W X :=
  fun h ↦ hc (Finset.mem_image_of_mem _ h)

omit [Fintype V] in
private theorem step {s : Segment w} (hn : ¬s.inBand F.b F.n) (hs : safeSegment W X s) :
    CanReach (F.extGraph W) X (W.nail s.ends.1) (W.nail s.ends.2) := by
  apply segment_reaches W _ (fun _ he ↦ (mem_outsideWall W _ _).mpr ⟨s,hn,he⟩)
  intro _ ha
  exact ⟨fun h ↦ hs.1 (h ▸ ha),fun h ↦ hs.2.1 (h ▸ ha),fun h ↦ hs.2.2 (h ▸ ha)⟩

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem safe_split (r : Fin w) (j : Col w) (hj : cleanCol W X j) :
    safeSegment W X (.split r j) :=
  ⟨clean_coord W X (·.1.2) hj,clean_coord W X (·.1.2) hj,clean_coord W X (·.1.2) hj⟩

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem safe_ring (r : Fin w) (j : Col w)
    (hj : cleanCol W X j) (hk : cleanCol W X (nextCol j)) : safeSegment W X (.ring r j) :=
  ⟨clean_coord W X (·.1.2) hj,clean_coord W X (·.1.2) hk,clean_coord W X (·.1.2) hj⟩

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem safe_gap (r : RowGap w) (j : Col w) (hj : cleanCol W X j) :
    safeSegment W X (.spoke r j) := by
  have h (a : Atom w) (ha : a.1.2 = j) := clean_coord W X (·.1.2) (a := a) (ha ▸ hj)
  cases hd : downward j <;> exact ⟨h _ (by simp [Segment.ends,hd,nailAtom]),
    h _ (by simp [Segment.ends,hd,nailAtom]),h _ rfl⟩

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem outside {d : Bool} {r : Fin w} (h : F.beyond d r) : ¬inRows F.b F.n r.val := by
  cases d <;> simp [beyond,inRows] at * <;> omega

omit [Fintype V] in
/-- Travel on one intact spoke between two distinct rows. The two endpoint
splits are excluded. Crossing the edge of the band therefore uses only its
outgoing port when leaving, and only its incoming port when entering. -/
private theorem channel (j : Col w) (hc : cleanCol W X j) (l u : Fin w) (hlu : l.val < u.val)
    (hext : u.val ≤ F.b ∨ F.b+F.n-1 ≤ l.val) :
    let a (r : Fin w) := W.nail ((r,j),false)
    let z (r : Fin w) := W.nail ((r,j),true)
    if downward j then CanReach (F.extGraph W) X (z l) (a u)
      else CanReach (F.extGraph W) X (z u) (a l) := by
  dsimp only
  let a (r : Fin w) := W.nail ((r,j),false)
  let z (r : Fin w) := W.nail ((r,j),true)
  let R := CanReach (F.extGraph W) X
  have gap (t : RowGap w) (hₗ : l.val ≤ t.val.val) (hᵤ : (nextRow t).val ≤ u.val) :
      if downward j then R (z t.val) (a (nextRow t)) else R (z (nextRow t)) (a t.val) := by
    have hno : ¬(Segment.spoke t j).inBand F.b F.n := by
      simp only [Segment.inBand,nextRow,inRows] at *
      omega
    have h := F.step W X hno (safe_gap W X t j hc)
    cases hd : downward j <;> simpa [R,z,a,Segment.ends,hd] using h
  have sp (r : Fin w) (hₗ : l.val < r.val) (hᵤ : r.val < u.val) : R (a r) (z r) := by
    have hno : ¬(Segment.split r j).inBand F.b F.n := by simp only [Segment.inBand,inRows]; omega
    exact F.step W X hno (safe_split W X r j hc)
  have go (k : ℕ) : ∀ r : Fin w, r.val=l.val+k+1 → r.val ≤ u.val →
      if downward j then R (z l) (a r) else R (z r) (a l) := by
    induction k with
    | zero =>
      intro r he hu
      let t : RowGap w := ⟨l,by have := r.isLt; omega⟩
      have h : nextRow t = r := Fin.ext (by change l.val+1=r.val; omega)
      exact h ▸ gap t le_rfl (h ▸ hu)
    | succ k ih =>
      intro r he hu
      let t : RowGap w := ⟨⟨l.val+k+1,by omega⟩,by change l.val+k+1+1 < w; omega⟩
      have h : nextRow t = r := Fin.ext (by change l.val+k+1+1=r.val; omega)
      have lo : l.val < t.val.val := by dsimp [t]; omega
      have up : t.val.val < u.val := by dsimp [t]; omega
      have g := h ▸ gap t lo.le (h ▸ hu)
      have old := ih t.val rfl up.le
      have s := sp t.val lo up
      cases hd : downward j <;> simp only [hd,Bool.false_eq_true,ite_false,ite_true] at g old ⊢
      · exact g.trans (s.trans old)
      · exact old.trans (s.trans g)
  exact go (u.val-l.val-1) u (by omega) le_rfl

private theorem arrive (d : Bool) (r : Fin w) (j : Col w) (hr : F.beyond d r)
    (hc : cleanCol W X j) (hj : downward j = d) : F.entry W X (W.nail ((r,j),false)) := by
  let p := F.rim d
  refine ⟨W.nail ((p,j),true),Finset.mem_filter.mpr ⟨by simp,p,j,by simp,?_,rfl⟩,?_⟩
  · cases d <;> simp [p,rim,hj]
  · cases d
    · have h := F.channel W X j hc r p hr (Or.inl le_rfl)
      simpa [hj] using h
    · have := F.hn
      have h := F.channel W X j hc p r (by change F.b+F.n-1 < r.val; change F.b+F.n ≤ r.val at hr; omega)
        (Or.inr le_rfl)
      simpa [hj] using h

private theorem depart (d : Bool) (r : Fin w) (j : Col w) (hr : F.beyond d r)
    (hc : cleanCol W X j) (hj : downward j = !d) : F.exit W X (W.nail ((r,j),true)) := by
  let p := F.rim d
  refine ⟨W.nail ((p,j),false),Finset.mem_filter.mpr ⟨by simp,p,j,by simp,?_,rfl⟩,?_⟩
  · cases d <;> simp [p,rim,hj]
  · cases d
    · have h := F.channel W X j hc r p hr (Or.inl le_rfl)
      simpa [hj] using h
    · have := F.hn
      have h := F.channel W X j hc p r (by change F.b+F.n-1 < r.val; change F.b+F.n ≤ r.val at hr; omega)
        (Or.inr le_rfl)
      simpa [hj] using h

omit [AddCommGroup G] in
private theorem append_entry {x y : V} (ha : F.entry W X x) (h : CanReach (F.extGraph W) X x y) :
    F.entry W X y := by
  obtain ⟨x',hx,h'⟩ := ha
  exact ⟨x',hx,h'.trans h⟩

omit [AddCommGroup G] in
private theorem prepend_exit {x y : V} (h : CanReach (F.extGraph W) X x y) (hb : F.exit W X y) :
    F.exit W X x := by
  obtain ⟨y',hy,h'⟩ := hb
  exact ⟨y',hy,h.trans h'⟩

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem spare_col (d : Bool) (hlt : X.card < w) : ∃ j, downward j = d ∧ cleanCol W X j := by
  classical
  let f (i : Fin w) : Col w := ⟨2*i.val + (!d).toNat,by cases d <;> simp <;> omega⟩
  have hd (i : Fin w) : downward (f i) = d := by cases d <;> simp [downward,f]
  let T := (hitAtoms W X).image (·.1.2)
  have hsize : T.card < w := (Finset.card_image_le.trans (card_hitAtoms W X)).trans_lt hlt
  by_contra! h
  have mem (i : Fin w) : f i ∈ T := by simpa [cleanCol,T] using h _ (hd i)
  let g (i : Fin w) : T := ⟨f i,mem i⟩
  have inj : Function.Injective g := by
    intro i j he
    have h := congrArg (fun a : T ↦ a.val.val) he
    change 2*i.val+(!d).toNat=2*j.val+(!d).toNat at h
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Fintype.card_coe] at this
  omega

omit [Fintype V] in
private theorem ring_move (r : Fin w) (hout : ¬inRows F.b F.n r.val) (hr : cleanRow W X r)
    (u v : Col w) (t t' : Bool) :
    CanReach (F.extGraph W) X (W.nail ((r,u),t)) (W.nail ((r,v),t')) := by
  have hsub : bandArcs W r.val 1 ⊆ outsideWall W F.b F.n := by
    intro e he
    obtain ⟨s,hs,hmem⟩ := (mem_bandArcs W).mp he
    apply (mem_outsideWall W _ _).mpr
    refine ⟨s,?_,hmem⟩
    intro hb
    have ha := (band_rows hs).2.2
    have ha' := (band_rows hb).2.2
    unfold inRows at *
    omega
  let R := CanReach (F.extGraph W) X
  have stepS (j : Col w) : R (W.nail ((r,j),false)) (W.nail ((r,j),true)) :=
    F.step W X hout ⟨clean_coord W X (·.1.1) hr,clean_coord W X (·.1.1) hr,clean_coord W X (·.1.1) hr⟩
      (s := .split r j)
  have stepR (j : Col w) : R (W.nail ((r,j),true)) (W.nail ((r,nextCol j),false)) :=
    F.step W X hout ⟨clean_coord W X (·.1.1) hr,clean_coord W X (·.1.1) hr,clean_coord W X (·.1.1) hr⟩
      (s := .ring r j)
  have across (j k : Col w) : R (W.nail ((r,j),false)) (W.nail ((r,k),false)) :=
    (ring_reaches W r (by simp [inRows]) hr j k).mono hsub
  cases t <;> cases t'
  · exact across _ _
  · exact (across _ _).trans (stepS _)
  · exact (stepR _).trans (across _ _)
  · exact (stepR _).trans ((across _ _).trans (stepS _))

private theorem row_access (d : Bool) (r : Fin w) (j : Col w) (t : Bool) (h : F.beyond d r)
    (hr : cleanRow W X r) (hsize : X.card < w) :
    F.entry W X (W.nail ((r,j),t)) ∧ F.exit W X (W.nail ((r,j),t)) := by
  obtain ⟨u,hu,hcu⟩ := spare_col W X d hsize
  obtain ⟨v,hv,hcv⟩ := spare_col W X (!d) hsize
  exact ⟨F.append_entry W X (F.arrive W X d r u h hcu hu)
    (F.ring_move W X r (F.outside h) hr u j false t),
    F.prepend_exit W X (F.ring_move W X r (F.outside h) hr j v t true)
      (F.depart W X d r v h hcv hv)⟩

private def prev (j : Col w) := (finRotate (2*w)).symm j

private theorem next_prev (j : Col w) : nextCol (prev j) = j := (finRotate _).apply_symm_apply _
private theorem prev_next (j : Col w) : prev (nextCol j) = j := (finRotate _).symm_apply_apply _

private theorem flip_col (j : Col w) : downward (nextCol j) = !downward j := by
  have hp := CropWindow.nextCol_val j
  by_cases h : j.val%2=0
  · have hn : (nextCol j).val%2 ≠ 0 := by split at hp <;> omega
    simp [downward,h,hn]
  · have hn : (nextCol j).val%2 = 0 := by split at hp <;> omega
    simp [downward,h,hn]

private theorem column_access (d : Bool) (r : Fin w) (j : Col w) (t : Bool) (h : F.beyond d r)
    (hc : cleanCol W X j) (hl : cleanCol W X (prev j)) (hr : cleanCol W X (nextCol j)) :
    F.entry W X (W.nail ((r,j),t)) ∧ F.exit W X (W.nail ((r,j),t)) := by
  let R := CanReach (F.extGraph W) X
  have stepS (a : Col w) (hc : cleanCol W X a) :
      R (W.nail ((r,a),false)) (W.nail ((r,a),true)) :=
    F.step W X (s := .split r a) (F.outside h) (safe_split W X r a hc)
  have stepR (a : Col w) (hc : cleanCol W X a) (hc' : cleanCol W X (nextCol a)) :
      R (W.nail ((r,a),true)) (W.nail ((r,nextCol a),false)) :=
    F.step W X (s := .ring r a) (F.outside h) (safe_ring W X r a hc hc')
  have arr : F.entry W X (W.nail ((r,j),false)) := by
    by_cases hd : downward j = d
    · exact F.arrive W X d r j h hc hd
    · have hflip := flip_col (prev j)
      rw [next_prev] at hflip
      have hp : downward (prev j) = d := by cases d <;> cases h₁ : downward j <;> cases h₂ : downward (prev j) <;> simp_all
      have move := stepR (prev j) hl (by rwa [next_prev])
      rw [next_prev] at move
      exact F.append_entry W X (F.arrive W X d r _ h hl hp) ((stepS _ hl).trans move)
  have dep : F.exit W X (W.nail ((r,j),true)) := by
    by_cases hd : downward j = !d
    · exact F.depart W X d r j h hc hd
    · have hn : downward (nextCol j) = !d := by
        rw [flip_col]
        cases d <;> cases h₁ : downward j <;> simp_all
      exact F.prepend_exit W X ((stepR j hc hr).trans (stepS _ hr)) (F.depart W X d r _ h hr hn)
  cases t
  · exact ⟨arr,F.prepend_exit W X (stepS j hc) dep⟩
  · exact ⟨F.append_entry W X arr (stepS j hc),dep⟩

private theorem next_mod (j : Col w) : (nextCol j).val = (j.val+1)%(2*w) := by
  rw [CropWindow.nextCol_val]
  split
  · rename_i h
    simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem col_neighbors (j : Col w)
    (hn : ¬∃ a ∈ hitAtoms W X, nearCols a.1.2 j) (u : Col w) (hu : u = j ∨ u = nextCol j) :
    cleanCol W X u ∧ cleanCol W X (prev u) ∧ cleanCol W X (nextCol u) := by
  have clear (y : Col w) (h : nearCols y j) : cleanCol W X y := by
    intro hmem
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hmem
    exact hn ⟨a,ha,he ▸ h⟩
  have h₀ := clear j ⟨0,by decide,Or.inl (by simp [Nat.mod_eq_of_lt j.isLt])⟩
  have h₁ := clear (nextCol j) ⟨1,by decide,Or.inr (next_mod j).symm⟩
  rcases hu with rfl | rfl
  · refine ⟨h₀,clear (prev u) ⟨1,by decide,Or.inl ?_⟩,h₁⟩
    rw [← next_mod,next_prev]
  · refine ⟨h₁,by rwa [prev_next],clear _ ⟨2,by decide,Or.inr ?_⟩⟩
    rw [next_mod,next_mod,Nat.mod_add_mod,Nat.add_assoc]

omit [AddCommGroup G] [Fintype V] [Fintype E] in
private theorem row_near (r : Fin w)
    (hn : ¬∃ a ∈ hitAtoms W X, a.1.1.val ≤ r.val+2 ∧ r.val ≤ a.1.1.val+2)
    {u : Fin w} (h₁ : r.val ≤ u.val) (h₂ : u.val ≤ r.val+1) : cleanRow W X u := by
  intro hm
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
  exact hn ⟨a,ha,by rw [he]; omega,by rw [he]; omega⟩

private theorem nail_location (s : Segment w) (n : Nail w) (hn : n = s.ends.1 ∨ n = s.ends.2) :
    s.cell.1.val ≤ n.1.1.val ∧ n.1.1.val ≤ s.cell.1.val+1 ∧
      (n.1.2 = s.cell.2 ∨ n.1.2 = nextCol s.cell.2) := by
  cases s with
  | split r j | ring r j =>
    rcases hn with rfl | rfl <;> simp [Segment.ends,Segment.cell]
  | spoke r j =>
    rcases hn with rfl | rfl <;> cases hd : downward j <;> simp [Segment.ends,Segment.cell,hd,nextRow]

omit [Fintype V] [Fintype E] in
private theorem cell_of_atom (x : V) (a : Atom w) (ha : inAtom W x a) :
    ∃ s : Segment w, s.cell = a.1 ∧ x ∈ (W.path s).toWalk.verts := by
  rcases (inAtom_iff W _ _).mp ha with ⟨⟨⟨r,j⟩,t⟩,rfl,rfl⟩ | ⟨s,rfl,hs⟩
  · refine ⟨.split r j,rfl,?_⟩
    cases t
    · exact (W.ends (.split r j)).1 ▸ start_mem_verts _
    · exact (W.ends (.split r j)).2 ▸ finish_mem_verts _
  · exact ⟨s,by cases s <;> rfl,List.mem_of_mem_tail (List.mem_of_mem_dropLast hs)⟩

/-- A marked endpoint in a non-bad atom can be reached in both directions
after deletion, using the exterior wall alone. -/
private theorem access_atom (x : V) (a : Atom w) (ha : inAtom W x a)
    (hfar : a.1.1.val+2 < F.b ∨ F.b+F.n-1+2 < a.1.1.val)
    (hgood : a ∉ badAtoms W X) (hsize : X.card < w) :
    F.entry W X x ∧ F.exit W X x := by
  obtain ⟨s,hs,hx⟩ := cell_of_atom W x a ha
  let d : Bool := decide (F.b+F.n-1+2 < a.1.1.val)
  have beyond_row (r : Fin w) (h₁ : s.cell.1.val ≤ r.val) (h₂ : r.val ≤ s.cell.1.val+1) :
      F.beyond d r := by
    rw [hs] at h₁ h₂
    by_cases h : F.b+F.n-1+2 < a.1.1.val
    · simp only [beyond,d,decide_eq_true h,ite_true]; omega
    · simp only [beyond,d,decide_eq_false h,Bool.false_eq_true,ite_false]; omega
  have hno : ¬s.inBand F.b F.n := fun h ↦
    F.outside (beyond_row _ le_rfl (Nat.le_succ _)) (band_rows h).2.2
  have deal (safe : safeSegment W X s)
      (inout : ∀ n : Nail w, n = s.ends.1 ∨ n = s.ends.2 →
        F.entry W X (W.nail n) ∧ F.exit W X (W.nail n)) : F.entry W X x ∧ F.exit W X x := by
    obtain ⟨Q, hstart,hend,_,hverts⟩ := restrictWalk (outsideWall W F.b F.n) (W.path s).toWalk
      (fun e he ↦ (mem_outsideWall W _ _).mpr ⟨s,hno,he⟩)
    have avoids : Q.Avoids X := by
      intro y hy hyX
      obtain ⟨α,hα,hkind⟩ := atom_on_segment W s (hverts ▸ hy)
      have hit := (mem_hitAtoms W).mpr ⟨y,hyX,hα⟩
      rcases hkind with rfl | rfl | rfl
      exacts [safe.1 hit,safe.2.1 hit,safe.2.2 hit]
    obtain ⟨P,T,hP,hPx,hTx,hT,hPX,hTX⟩ := Q.split_avoiding avoids (hverts ▸ hx)
    exact ⟨F.append_entry W X (inout _ (Or.inl rfl)).1
      ⟨P,hP.trans (hstart.trans (W.ends s).1),hPx,hPX⟩,
      F.prepend_exit W X ⟨T,hTx,hT.trans (hend.trans (W.ends s).2),hTX⟩ (inout _ (Or.inr rfl)).2⟩
  by_cases hrow : ∃ z ∈ hitAtoms W X, z.1.1.val ≤ a.1.1.val+2 ∧ a.1.1.val ≤ z.1.1.val+2
  · have hcol : ¬ ∃ z ∈ hitAtoms W X, nearCols z.1.2 a.1.2 := by
      rintro ⟨c,hc,hc'⟩
      obtain ⟨r,hr,hr'⟩ := hrow
      exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,(mem_hitAtoms W).mp hr,hr'⟩,
        ⟨c,(mem_hitAtoms W).mp hc,hc'⟩⟩)
    have cls (n : Nail w) (hn : n=s.ends.1 ∨ n=s.ends.2) :=
      col_neighbors W X a.1.2 hcol n.1.2 (hs ▸ (nail_location s n hn).2.2)
    have cellFresh : s.atom ∉ hitAtoms W X := by
      have he : s.atom.1 = s.cell := by cases s <;> rfl
      apply clean_coord W X (·.1.2)
      rw [he,hs]
      exact (col_neighbors W X _ hcol _ (Or.inl rfl)).1
    apply deal ⟨clean_coord W X (·.1.2) (cls _ (Or.inl rfl)).1,
      clean_coord W X (·.1.2) (cls _ (Or.inr rfl)).1,cellFresh⟩
    intro n hn
    obtain ⟨lo,hi,_⟩ := nail_location s n hn
    obtain ⟨hc,hl,hr⟩ := cls n hn
    exact F.column_access W X d _ _ _ (beyond_row _ lo hi) hc hl hr
  · have fresh {r : Fin w} (h₁ : s.cell.1.val ≤ r.val) (h₂ : r.val ≤ s.cell.1.val+1) :
        cleanRow W X r := row_near W X _ hrow (hs ▸ h₁) (hs ▸ h₂)
    have cls (n : Nail w) (hn : n=s.ends.1 ∨ n=s.ends.2) : cleanRow W X n.1.1 :=
      fresh (nail_location s n hn).1 (nail_location s n hn).2.1
    have cellFresh : s.atom ∉ hitAtoms W X := by
      apply clean_coord W X (·.1.1)
      have he : s.atom.1 = s.cell := by cases s <;> rfl
      rw [he]
      exact fresh le_rfl (Nat.le_succ _)
    apply deal ⟨clean_coord W X (·.1.1) (cls _ (Or.inl rfl)),
      clean_coord W X (·.1.1) (cls _ (Or.inr rfl)),cellFresh⟩
    intro n hn
    obtain ⟨lo,hi,_⟩ := nail_location s n hn
    exact F.row_access W X d _ _ _ (beyond_row _ lo hi) (cls _ hn) hsize

end BandFrame

theorem survivingPiece [Fintype V] [Fintype E] [Fintype G] {K : AddSubgroup G} {N : ℕ}
    (W : InteriorWall D w) {P : Overgroup K → Fin N → Walk D}
    {S : Selection D w K (pieceCount (Fintype.card G)) N} {b n : ℕ}
    (hs : MarkedPieces W P S) (hclean : CleanBand S b n) (hall : ∀ e ∈ wallArcs W, D.gain e ∈ K)
    (M : Overgroup K) (hc : Congestion (P M) (Fintype.card G))
    (X : Finset V) (hX : X.card ≤ 2*(Fintype.card G-2)) (hsize : X.card < w) :
    SurvivingPiece W S b n (ports W b n true Finset.univ) (ports W b n false Finset.univ) X M := by
  classical
  obtain ⟨i,hd,hi⟩ := exists_good_piece W hs M hc X hX
  let t := (M,i)
  let F : BandFrame w := ⟨b,n,hclean.1,hclean.2.1,hclean.2.2.1⟩
  have good (a : Atom w) (ha : a ∈ endpointAtoms S t) :
      a.1.1.val+2 < b ∨ b+n-1+2 < a.1.1.val :=
    hclean.2.2.2 a (by simp only [marks,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨t,ha⟩)
  have first : S.firstAtom t ∈ endpointAtoms S t := by simp [endpointAtoms]
  have last : S.lastAtom t ∈ endpointAtoms S t := by simp [endpointAtoms]
  have ht := hs.1 t
  obtain ⟨a,ha,L,hL,hL',hLX⟩ := (F.access_atom W X _ _ ht.2.2.1 (good _ first)
    (Finset.disjoint_left.mp hd first) hsize).1
  obtain ⟨a',ha',R,hR,hR',hRX⟩ := (F.access_atom W X _ _ ht.2.2.2.1 (good _ last)
    (Finset.disjoint_left.mp hd last) hsize).2
  let T := S.piece t
  let LT := joinWalks (forgetWalk L) T hL'
  let Z := joinWalks LT (forgetWalk R) hR.symm
  have inOutside (U : Walk (F.extGraph W)) {e : E} (h : e ∈ (forgetWalk U).arcs) :
      e ∈ outsideWall W b n := by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
    exact f.property
  have wallGain (U : Walk (F.extGraph W)) : (forgetWalk U).gain ∈ M.val := by
    apply list_sum_mem
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact M.property.1 (hall e (Finset.mem_sdiff.mp (inOutside U he)).1)
  have hZ : ∀ e ∈ Z.arcs, e ∈ exteriorArcs W S b n := by
    intro e he
    change e ∈ ((forgetWalk L).arcs ++ T.arcs) ++ (forgetWalk R).arcs at he
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Finset.mem_union_left _ (inOutside L h)
      · simp only [exteriorArcs,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
        exact Or.inr ⟨t,h⟩
    · exact Finset.mem_union_left _ (inOutside R h)
  obtain ⟨Z',h₁,h₂,h₃,h₄⟩ := restrictWalk (exteriorArcs W S b n) Z hZ
  refine ⟨i,hd,hi,L,R,Z',hL ▸ ha,hL',hLX,hR,hR' ▸ ha',hRX,h₁,h₂,?_,?_,h₃⟩
  · have forget_avoid (U : Walk (F.extGraph W)) (h : U.Avoids X) : (forgetWalk U).Avoids X :=
      fun x hx ↦ h x (forgetWalk_verts U ▸ hx)
    have hz := joinWalks_avoids LT (forgetWalk R) hR.symm
      (joinWalks_avoids _ _ hL' (forget_avoid L hLX) hi) (forget_avoid R hRX)
    exact fun v hv ↦ hz v (h₄ ▸ hv)
  · have he : Z'.gain = Z.gain := by
      change (Z'.arcs.map (fun e ↦ D.gain e.val)).sum = (Z.arcs.map D.gain).sum
      rw [←h₃,List.map_map]
      rfl
    rw [he,show Z.gain = LT.gain + (forgetWalk R).gain from joinWalks_gain ..,
      M.val.add_mem_cancel_right (wallGain R),
      show LT.gain = (forgetWalk L).gain + T.gain from joinWalks_gain ..,
      M.val.add_mem_cancel_left (wallGain L)]
    exact ht.2.1

universe u v z

end GroupOptimization.WallAccess
end
