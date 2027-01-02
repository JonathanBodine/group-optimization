-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.SpecsCrossingRec
public import GraphMinor.Compute.TwoPathsSep
public import GraphMinor.Compute.Restrict
public import GraphMinor.Crossing.Statements
import GraphMinor.Crossing.CutSec3

/-!
# Auxiliary lemmas for initial cleaning and restoration (Sections 4 and 9.2)

This file provides combinatorial and Word RAM helper lemmas used by the initial cleaning
(`GraphMinor.Compute.CrossingCleanInit`) and restoration (`GraphMinor.Compute.CrossingCleanRestore`)
subprograms of `docs/crossing/crossing_extractor.tex`:

* Frame and instance preservation helpers (`KeepsBelow`, `IsInstanceAt`, `IsSetListAt`,
  `IsRecordsAt`, `IsHistoryFin`, `ContractionsLong`).
* Direct proofs of `Sec4CleanStatement`, `Sec4EdgeCountStatement`, `Sec92ValueStatement`, and
  `Lemma2ApexStatement` (from `Lemma2Statement`), together with preservation of `RootedConn`
  across valid replacements (`rootedConn_newGraph_of_lemma2`).
* Validity of discarding an off-cycle connected component (`replRecord_isValid_of_unreach`) and
  characterization of the neighbourhood of a separator component (`nbhd_eq_sep_filter`).
* Monotonicity of `K.edgeSet.ncard + 3 * S.card` and of the record-length potential
  `(s.arrs a_rec).length + 51 * S.card + 4 * K.edgeSet.ncard` across valid replacements.
-/

@[expose] public section

namespace GraphMinor.Compute.Crossing

open SimpleGraph GraphMinor.Crossing

universe u

/-! ### Basic arithmetic on `instSize` and `ArrsOk` -/

theorem instSize_pos (N : ℕ) (G : SimpleGraph (Fin N)) : 0 < instSize N G := by
  unfold instSize; omega

theorem le_instSize_self (N : ℕ) (G : SimpleGraph (Fin N)) : N < instSize N G := by
  unfold instSize; omega

/-! ### `KeepsBelow` and `TwoPaths.Keeps` -/

theorem KeepsBelow.trans {r_base a_base : ℕ} {R A R' A' : List ℕ} {s₀ s₁ s₂ : State}
    (h₁ : KeepsBelow r_base a_base R A s₀ s₁) (h₂ : KeepsBelow r_base a_base R' A' s₁ s₂)
    (hR : ∀ r ∈ R', r < r_base → r ∈ R) (hA : ∀ a ∈ A', a < a_base → a ∈ A) :
    KeepsBelow r_base a_base R A s₀ s₂ :=
  ⟨fun r hr hnr => by
    rw [h₂.1 r hr (fun h => hnr (hR r h hr)), h₁.1 r hr hnr],
   fun a ha hna => by
    rw [h₂.2 a ha (fun h => hna (hA a h ha)), h₁.2 a ha hna]⟩

theorem KeepsBelow.setReg_ge {r_base a_base : ℕ} {R A : List ℕ} {s₀ s : State}
    (h : KeepsBelow r_base a_base R A s₀ s) {r : Reg} (hr : r_base ≤ r) (v : ℕ) :
    KeepsBelow r_base a_base R A s₀ (s.setReg r v) :=
  ⟨fun r' hr' hnr' => by
    have hne : r' ≠ r := by omega
    rw [State.setReg_regs_ne _ _ hne]
    exact h.1 r' hr' hnr',
   fun a ha hna => h.2 a ha hna⟩

/-! ### `IsInstanceAt`, `IsSetListAt`, and `IsRecordsAt` preservation -/

theorem IsInstanceAt.of_arrs_eq_five {N : ℕ} {a : InstArrs} {G : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} {D : List (Fin N)} {s s' : State}
    (h : IsInstanceAt a G S D s)
    (halive : s'.arrs a.alive = s.arrs a.alive)
    (hst : s'.arrs a.st = s.arrs a.st)
    (hen : s'.arrs a.en = s.arrs a.en)
    (hent : s'.arrs a.ent = s.arrs a.ent)
    (hcyc : s'.arrs a.cyc = s.arrs a.cyc) :
    IsInstanceAt a G S D s' := by
  obtain ⟨hsupp, ha, ⟨lists, hadj⟩, hlen, hc⟩ := h
  exact ⟨hsupp, halive.trans ha, ⟨lists, hadj.of_arrs_eq hst hen hent⟩,
    by rw [hent, hlen], hcyc.trans hc⟩

theorem IsInstanceAt.of_keeps_disjoint {N : ℕ} {a : InstArrs} {G : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} {D : List (Fin N)} {s s' : State}
    (h : IsInstanceAt a G S D s)
    (heq : ∀ x ∈ a.list, s'.arrs x = s.arrs x) :
    IsInstanceAt a G S D s' :=
  h.of_arrs_eq_five
    (heq a.alive (by simp [InstArrs.list]))
    (heq a.st (by simp [InstArrs.list]))
    (heq a.en (by simp [InstArrs.list]))
    (heq a.ent (by simp [InstArrs.list]))
    (heq a.cyc (by simp [InstArrs.list]))

theorem IsInstanceAt.length_alive {N : ℕ} {a : InstArrs} {G : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} {D : List (Fin N)} {s : State}
    (h : IsInstanceAt a G S D s) : (s.arrs a.alive).length = N := by
  rw [h.2.1, List.length_ofFn]

theorem IsSetListAt.of_arrs_eq {N : ℕ} {x : ℕ} {X : Set (Fin N)} {s s' : State}
    (h : IsSetListAt x X s) (heq : s'.arrs x = s.arrs x) : IsSetListAt x X s' := by
  obtain ⟨l, hnd, hmem, harr⟩ := h
  exact ⟨l, hnd, hmem, heq.trans harr⟩

theorem IsRecBufAt.of_arrs_regs_eq {N : ℕ} {x r : ℕ} {recs : List (CrossRecord (Fin N))}
    {k : ℕ} {s s' : State}
    (h : IsRecBufAt x r recs k s) (harr : s'.arrs x = s.arrs x) (hreg : s'.regs r = s.regs r) :
    IsRecBufAt x r recs k s' := by
  obtain ⟨ls, hrel, ha, hr⟩ := h
  exact ⟨ls, hrel, harr.trans ha, hreg.trans hr⟩

theorem IsHistory.trans_aux {V : Type*} [DecidableEq V] :
    ∀ {recs₁ recs₂ : List (CrossRecord V)} {st₁ st₂ st₃ : SimpleGraph V × Set V × List V},
      IsHistory st₁ recs₁ st₂ → IsHistory st₂ recs₂ st₃ → IsHistory st₁ (recs₁ ++ recs₂) st₃
  | [], _, _, _, _, h₁, h₂ => by subst h₁; exact h₂
  | CrossRecord.repl r :: rs, _, (G, S, D), _, _, ⟨hg, hv, hval, hrest⟩, h₂ =>
      ⟨hg, hv, hval, IsHistory.trans_aux hrest h₂⟩
  | CrossRecord.contr r :: rs, _, (G, S, D), _, _, ⟨hg, hv, hc, hval, hrest⟩, h₂ =>
      ⟨hg, hv, hc, hval, IsHistory.trans_aux hrest h₂⟩
  | CrossRecord.del G' S' :: rs, _, (G, S, D), _, _, ⟨h1, h2, h3, h4, h5, hrest⟩, h₂ =>
      ⟨h1, h2, h3, h4, h5, IsHistory.trans_aux hrest h₂⟩

theorem IsHistoryFin.refl {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (D : List (Fin N)) : IsHistoryFin G S D [] G S D :=
  rfl

theorem IsHistoryFin.trans {N : ℕ} {G₁ G₂ G₃ : SimpleGraph (Fin N)}
    {S₁ S₂ S₃ : Finset (Fin N)} {D₁ D₂ D₃ : List (Fin N)}
    {recs₁ recs₂ : List (CrossRecord (Fin N))}
    (h₁ : IsHistoryFin G₁ S₁ D₁ recs₁ G₂ S₂ D₂)
    (h₂ : IsHistoryFin G₂ S₂ D₂ recs₂ G₃ S₃ D₃) :
    IsHistoryFin G₁ S₁ D₁ (recs₁ ++ recs₂) G₃ S₃ D₃ :=
  IsHistory.trans_aux h₁ h₂

theorem IsHistoryFin.snoc_repl {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    {S₁ S₂ S₃ : Finset (Fin N)} {D : List (Fin N)}
    {recs : List (CrossRecord (Fin N))} {r : ReplRecord (Fin N)}
    (h₁ : IsHistoryFin G₁ S₁ D recs G₂ S₂ D)
    (hg : r.graph = G₂) (hv : r.verts = (S₂ : Set (Fin N))) (hval : r.IsValid D)
    (hS₃ : (S₃ : Set (Fin N)) = r.newVerts) :
    IsHistoryFin G₁ S₁ D (recs ++ [CrossRecord.repl r]) r.newGraph S₃ D := by
  refine h₁.trans ⟨hg, hv, hval, ?_⟩
  simp [IsHistory, hS₃]

theorem ContractionsLong.nil {N : ℕ} : ContractionsLong ([] : List (CrossRecord (Fin N))) := by
  intro r hr; simp at hr

theorem ContractionsLong.append_repl {N : ℕ} {recs : List (CrossRecord (Fin N))}
    {r : ReplRecord (Fin N)} (h : ContractionsLong recs) :
    ContractionsLong (recs ++ [CrossRecord.repl r]) := by
  intro c hc
  rw [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | hc
  · exact h c hc
  · cases hc

/-! ### Cycle and replacement properties -/

theorem isCycleList_mem_supported {V : Type*} {G : SimpleGraph V} {S : Set V} {D : List V}
    (hsupp : HP25.IsSupportedOn G S) (hD : HP25.IsCycleList G D) :
    ∀ d ∈ D, d ∈ S := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hlen_rot : (D.rotate 1).length = D.length := List.length_rotate D 1
  have hlen_zip : (D.zip (D.rotate 1)).length = D.length := by simp
  have hmem_zip : (D[i], (D.rotate 1)[i]' (by omega)) ∈ D.zip (D.rotate 1) := by
    have hget : (D.zip (D.rotate 1))[i]' (by omega) = (D[i], (D.rotate 1)[i]' (by omega)) :=
      List.getElem_zip
    rw [← hget]
    exact List.getElem_mem (by omega)
  exact hsupp (hD.2.2 _ hmem_zip)

theorem isCycleList_length_le_fin {N : ℕ} {G : SimpleGraph (Fin N)} {D : List (Fin N)}
    (hD : HP25.IsCycleList G D) : D.length ≤ N := by
  have := hD.2.1.length_le_card
  simpa using this

theorem ReplRecord.isCycleList_newGraph {V : Type*} {r : ReplRecord V} {D : List V}
    (hD : HP25.IsCycleList r.graph D) (hval : r.IsValid D) :
    HP25.IsCycleList r.newGraph D := by
  obtain ⟨hlen, hnd, hzip⟩ := hD
  refine ⟨hlen, hnd, fun p hp => ?_⟩
  have hp1 : p.1 ∈ D := List.of_mem_zip hp |>.1
  have hp2 : p.2 ∈ D := by
    have := (List.of_mem_zip hp).2
    rwa [List.mem_rotate] at this
  exact Or.inl ⟨hzip p hp, fun h => hval.2.1 p.1 h hp1, fun h => hval.2.1 p.2 h hp2⟩

/-! ### `ReachIn` and `IsConnectedOn` helpers -/

theorem ReachIn.refl {W : Type*} {G : SimpleGraph W} {T : Set W} {a : W} (ha : a ∈ T) :
    ReachIn G T a a :=
  ⟨.nil, fun y hy => by simp at hy; subst hy; exact ha⟩

theorem ReachIn.symm {W : Type*} {G : SimpleGraph W} {T : Set W} {a b : W}
    (h : ReachIn G T a b) : ReachIn G T b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun y hy => hp y (by simpa using hy)⟩

theorem ReachIn.trans {W : Type*} {G : SimpleGraph W} {T : Set W} {a b c : W}
    (h₁ : ReachIn G T a b) (h₂ : ReachIn G T b c) : ReachIn G T a c := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  refine ⟨p₁.append p₂, fun y hy => ?_⟩
  rcases List.mem_append.mp (Walk.support_append p₁ p₂ ▸ hy) with h | h
  · exact hp₁ y h
  · exact hp₂ y (List.mem_of_mem_tail h)

theorem ReachIn.step_right {W : Type*} {G : SimpleGraph W} {T : Set W} {a b c : W}
    (h : ReachIn G T a b) (hadj : G.Adj b c) (hc : c ∈ T) : ReachIn G T a c :=
  ReachIn.trans h ⟨.cons hadj .nil, fun y hy => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨p, hp⟩ := h; exact hp _ p.end_mem_support
    · exact hc⟩

/-- Every vertex on the support of a walk inside `T` starting at `u` is reachable from `u`
inside `T`. -/
theorem reachIn_of_mem_walk_support {W : Type*} {G : SimpleGraph W} {T : Set W}
    {u w : W} (p : G.Walk u w) (hp : ∀ z ∈ p.support, z ∈ T) :
    ∀ y ∈ p.support, ReachIn G T u y := by
  induction p with
  | nil =>
    intro y hy
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    exact ReachIn.refl (hp _ (by simp))
  | cons hab rest ih =>
    intro y hy
    simp only [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ReachIn.refl (hp _ (by simp))
    · obtain ⟨q, hq⟩ := ih (fun z hz => hp z (by simp [hz])) y hy
      refine ⟨.cons hab q, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hp _ (by simp)
      · exact hq z hz

/-- Characterization of walks from `some a` to `none` in `apex G D` avoiding `some '' T`. -/
theorem reachIn_apex_to_cycle {V : Type*} {G : SimpleGraph V} {S : Set V} {D : List V}
    {T : Set V} {u w : Option V} (p : (apex G D).Walk u w)
    (hsupp : ∀ y ∈ p.support, y ∈ apexVerts S \ (some '' T)) :
    ∀ (a : V), u = some a → w = none →
      ∃ d ∈ D, d ∉ T ∧ ReachIn G (S \ T) a d := by
  induction p with
  | nil =>
    intro a hu hw
    cases hu.symm.trans hw
  | @cons u v w hadj rest ih =>
    intro a hu hw
    subst hu; subst hw
    have ha_mem : some a ∈ apexVerts S \ (some '' T) := hsupp (some a) (by simp)
    have haS : a ∈ S \ T := by
      rcases ha_mem with ⟨ha1, ha2⟩
      simp only [apexVerts, Set.mem_insert_iff, Set.mem_image, reduceCtorEq, false_or,
        Option.some.injEq, exists_eq_right] at ha1 ha2
      exact ⟨ha1, ha2⟩
    cases v with
    | none =>
      have hd : a ∈ D := hadj
      exact ⟨a, hd, haS.2, ReachIn.refl haS⟩
    | some b =>
      have hab : G.Adj a b := hadj
      obtain ⟨d, hdD, hdT, p', hp'⟩ :=
        ih (fun y hy => hsupp y (by simp [hy])) b rfl rfl
      refine ⟨d, hdD, hdT, ⟨.cons hab p', fun y hy => ?_⟩⟩
      simp only [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact haS
      · exact hp' y hy

theorem reachIn_apex_of_cycle {V : Type*} {G : SimpleGraph V} {S : Set V} {D : List V}
    {T : Set V} :
    ∀ {a d : V} (p : G.Walk a d),
      (∀ y ∈ p.support, y ∈ S \ T) → d ∈ D →
      ReachIn (apex G D) (apexVerts S \ (some '' T)) (some a) none
  | a, _, .nil, hp, hd => by
    have ha : a ∈ S \ T := hp a (by simp)
    have hadj : (apex G D).Adj (some a) none := hd
    refine ⟨.cons hadj .nil, fun y hy => ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨Or.inr ⟨a, ha.1, rfl⟩, fun ⟨z, hz, hzeq⟩ => ha.2 (Option.some.inj hzeq ▸ hz)⟩
    · exact ⟨Or.inl rfl, by simp⟩
  | a, d, @Walk.cons _ _ _ b _ hab rest, hp, hd => by
    have ha : a ∈ S \ T := hp a (by simp)
    obtain ⟨p', hp'⟩ := reachIn_apex_of_cycle rest (fun y hy => hp y (by simp [hy])) hd
    have hadj : (apex G D).Adj (some a) (some b) := hab
    refine ⟨.cons hadj p', fun y hy => ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨Or.inr ⟨a, ha.1, rfl⟩, fun ⟨z, hz, hzeq⟩ => ha.2 (Option.some.inj hzeq ▸ hz)⟩
    · exact hp' y hy

/-! ### Proofs of `Lemma2ApexStatement`, `RootedConn` preservation, `Sec4CleanStatement`,
`Sec4EdgeCountStatement`, and `Sec92ValueStatement` -/

/-- `Lemma2Statement` implies that valid replacements preserve `RootedConn` on
`apexVerts S \ (some '' F)` for any retained vertex subset `F ⊆ r.newVerts`. -/
theorem rootedConn_newGraph_of_lemma2
    {V : Type u} {r : ReplRecord V} {D : List V} {F : Set V} {k : ℕ}
    (hsupp : HP25.IsSupportedOn r.graph r.verts) (hD : HP25.IsCycleList r.graph D)
    (hval : r.IsValid D) (hF : F ⊆ r.newVerts)
    (hrc : RootedConn (apex r.graph D) (apexVerts r.verts \ (some '' F)) none k) :
    RootedConn (apex r.newGraph D) (apexVerts r.newVerts \ (some '' F)) none k := by
  intro X hX hXcard
  let T : Set V := F ∪ {z | some z ∈ X}
  have hT_sub : T ⊆ r.newVerts := by
    rintro z (hzF | hzX)
    · exact hF hzF
    · have hmem := (hX hzX).1.1
      simp only [apexVerts, Set.mem_insert_iff, Set.mem_image, reduceCtorEq, false_or,
        Option.some.injEq, exists_eq_right] at hmem
      exact hmem
  have hnone_not_X : none ∉ (X : Set (Option V)) := fun h => (hX h).2 rfl
  have hset_eq : ∀ S' : Set V,
      (apexVerts S' \ (some '' F)) \ (X : Set (Option V)) = apexVerts S' \ (some '' T) := by
    intro S'
    ext y
    cases y with
    | none =>
      simp [apexVerts, hnone_not_X]
    | some z =>
      simp [apexVerts, T, or_iff_not_imp_left]
      tauto
  have hX_old : (X : Set (Option V)) ⊆ (apexVerts r.verts \ (some '' F)) \ {none} := by
    intro y hy
    rcases hX hy with ⟨⟨hy1, hyF⟩, hyn⟩
    refine ⟨⟨?_, hyF⟩, hyn⟩
    rcases hy1 with rfl | ⟨z, hz, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z, hz.1, rfl⟩
  have hconn_old := hrc X hX_old hXcard
  rw [hset_eq] at hconn_old ⊢
  have hnone_mem : (none : Option V) ∈ apexVerts r.newVerts \ (some '' T) :=
    ⟨Or.inl rfl, by simp⟩
  have hreach_none : ∀ y ∈ apexVerts r.newVerts \ (some '' T),
      ReachIn (apex r.newGraph D) (apexVerts r.newVerts \ (some '' T)) y none := by
    intro y hy
    cases y with
    | none => exact ReachIn.refl hnone_mem
    | some a =>
      have ha_new : a ∈ r.newVerts := by
        rcases hy.1 with h | ⟨z, hz, hzeq⟩
        · cases h
        · exact Option.some.inj hzeq ▸ hz
      have ha_old_mem : (some a : Option V) ∈ apexVerts r.verts \ (some '' T) :=
        ⟨Or.inr ⟨a, ha_new.1, rfl⟩, hy.2⟩
      have hnone_old_mem : (none : Option V) ∈ apexVerts r.verts \ (some '' T) :=
        ⟨Or.inl rfl, by simp⟩
      obtain ⟨p, hp⟩ := hconn_old.2 (some a) ha_old_mem none hnone_old_mem
      obtain ⟨d, hdD, hdT, hreach_old⟩ := reachIn_apex_to_cycle p hp a rfl rfl
      have hd_new : d ∈ r.newVerts :=
        ⟨isCycleList_mem_supported hsupp hD d hdD, fun h => hval.2.1 d h hdD⟩
      obtain ⟨q, hq⟩ := lemma2_proved.{u} r D T a d hsupp hval hT_sub ha_new hd_new hreach_old
      exact reachIn_apex_of_cycle q hq hdD
  refine ⟨⟨none, hnone_mem⟩, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  exact ReachIn.trans (hreach_none y₁ hy₁) (ReachIn.symm (hreach_none y₂ hy₂))

/-- Any finset `B` of cardinality at most `3` spans at most `3` unordered pairs of distinct
elements, and this set of pairs is finite. -/
theorem ncard_sym2_offDiag_le_three {V : Type*} (B : Finset V) (hB : B.card ≤ 3) :
    {e : Sym2 V | ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ s(a, b) = e}.ncard ≤ 3 ∧
      {e : Sym2 V | ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ s(a, b) = e}.Finite := by
  classical
  set L := B.toList
  have hL_len : L.length ≤ 3 := by simpa [L] using hB
  have hmem : ∀ x, x ∈ B ↔ x ∈ L := fun x => (Finset.mem_toList).symm
  set S_pairs : Set (Sym2 V) := {e : Sym2 V | ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ s(a, b) = e} with hS_def
  rcases hL : L with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · have hemp : S_pairs = ∅ := by
      ext e; simp [S_pairs, hmem, hL]
    rw [hemp]; exact ⟨by simp, Set.finite_empty⟩
  · have hemp : S_pairs = ∅ := by
      ext e
      simp only [S_pairs, hmem, hL, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      rintro a rfl b rfl hne _
      exact hne rfl
    rw [hemp]; exact ⟨by simp, Set.finite_empty⟩
  · have hsub : S_pairs ⊆ (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rintro e ⟨a, ha, b, hb, hne, rfl⟩
      rw [hmem, hL] at ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
    refine ⟨?_, (Finset.finite_toSet _).subset hsub⟩
    calc S_pairs.ncard
      _ ≤ (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({s(x, y)} : Finset (Sym2 V)).card := Set.ncard_coe_finset _
      _ ≤ 3 := by simp
  · have hrest : rest = [] := by
      rw [hL] at hL_len
      simp only [List.length_cons] at hL_len
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hsub : S_pairs ⊆ (({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rintro e ⟨a, ha, b, hb, hne, rfl⟩
      rw [hmem, hL] at ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact (hne rfl).elim
    have hcard : ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    refine ⟨?_, (Finset.finite_toSet _).subset hsub⟩
    calc S_pairs.ncard
      _ ≤ (({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)).card := Set.ncard_coe_finset _
      _ ≤ 3 := hcard

/-- **Section 4 edge-count statement**: every valid replacement deletes at least one vertex and
adds at most three edges. -/
theorem sec4EdgeCountStatement_holds : Sec4EdgeCountStatement.{u} := by
  intro V r D hval
  obtain ⟨_, _, hcard, _, _, hrep⟩ := hval
  obtain ⟨z, hz⟩ := hrep.2.1.1
  have hsub : r.newGraph.edgeSet \ r.graph.edgeSet ⊆
      {e : Sym2 V | ∃ a ∈ r.boundary, ∃ b ∈ r.boundary, a ≠ b ∧ s(a, b) = e} := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with ⟨hnew, hold⟩
      simp only [SimpleGraph.mem_edgeSet] at hnew hold
      rcases hnew with ⟨hadj, _, _⟩ | ⟨ha, hb, hne⟩
      · exact (hold hadj).elim
      · exact ⟨a, ha, b, hb, hne, rfl⟩
  obtain ⟨hle3, hfin⟩ := ncard_sym2_offDiag_le_three r.boundary hcard
  exact ⟨⟨z, hrep.1 hz⟩, le_trans (Set.ncard_le_ncard hsub hfin) hle3, hfin.subset hsub⟩

/-! ### Phase 1 unreachability replacement and Phase 2 neighbourhood characterization -/

/-- When `v ∈ S` cannot reach any vertex of `D` inside `S`, its reachable component
`A = {y | ReachIn K S v y}` in `K` has empty neighbourhood and defines a valid replacement record
with empty boundary. -/
theorem replRecord_isValid_of_unreach {V : Type*} {K : SimpleGraph V} {S : Set V} {D : List V}
    {v : V} (hsupp : HP25.IsSupportedOn K S) (hv : v ∈ S)
    (hunreach : ∀ d ∈ D, ¬ ReachIn K S d v) :
    let A : Set V := {y | ReachIn K S v y}
    ({ graph := K, verts := S, deleted := A, boundary := ∅, rep := A } : ReplRecord V).IsValid D := by
  intro A
  have hvA : v ∈ A := ReachIn.refl hv
  have hA_sub : A ⊆ S := by
    intro y hy
    obtain ⟨p, hp⟩ := hy
    exact hp y p.end_mem_support
  have hA_closed : ∀ a ∈ A, ∀ b, K.Adj a b → b ∈ A := by
    intro a ha b hadj
    exact ReachIn.step_right ha hadj (hsupp hadj.symm)
  have hA_conn : IsConnectedOn K A := by
    refine ⟨⟨v, hvA⟩, fun a ha b hb => ?_⟩
    have hva : ReachIn K A v a := by
      obtain ⟨p, hp⟩ := ha
      exact ⟨p, fun y hy => reachIn_of_mem_walk_support p hp y hy⟩
    have hvb : ReachIn K A v b := by
      obtain ⟨p, hp⟩ := hb
      exact ⟨p, fun y hy => reachIn_of_mem_walk_support p hp y hy⟩
    exact ReachIn.trans (ReachIn.symm hva) hvb
  refine ⟨hA_sub, ?_, by simp, by simp, ?_, ⟨subset_rfl, hA_conn, fun a ha b _ hadj => hA_closed a ha b hadj⟩⟩
  · intro a ha hdD
    exact hunreach a hdD (ReachIn.symm ha)
  · intro C hC
    ext y
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hyC, a, haC, hadj⟩
    exact hyC (hC.2.2 a haC y (hA_closed a (hC.1 haC) y hadj) hadj)

/-- For `A = {y | ReachIn K (S \ S_sep) v y}` with `K` supported on `S`, the neighbourhood
`nbhd K A` is the set of vertices in `S_sep` that have a neighbour in `A`. -/
theorem nbhd_eq_sep_filter {V : Type*} {K : SimpleGraph V} {S S_sep : Set V} {v : V}
    (hsupp : HP25.IsSupportedOn K S) :
    let A : Set V := {y | ReachIn K (S \ S_sep) v y}
    nbhd K A = {y | y ∈ S_sep ∧ ∃ u ∈ A, K.Adj y u} := by
  intro A
  have hA_sub : A ⊆ S \ S_sep := by
    intro y hy
    obtain ⟨p, hp⟩ := hy
    exact hp y p.end_mem_support
  ext y
  simp only [nbhd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hyA, u, huA, hadj⟩
    have hyS : y ∈ S := hsupp hadj.symm
    have hy_sep : y ∈ S_sep := by
      by_contra hnot
      exact hyA (ReachIn.step_right huA hadj ⟨hyS, hnot⟩)
    exact ⟨hy_sep, u, huA, hadj.symm⟩
  · rintro ⟨hy_sep, u, huA, hadj⟩
    refine ⟨fun hyA => (hA_sub hyA).2 hy_sep, u, huA, hadj.symm⟩

/-! ### Edge count and record encoding length bounds -/

/-- For a valid replacement `r` on `Fin N`, the new edge count plus the deleted edge count is at
most the old edge count plus `3`. -/
theorem ncard_newGraph_add_sdiff_le {N : ℕ} {r : ReplRecord (Fin N)} {D : List (Fin N)}
    (hval : r.IsValid D) :
    r.newGraph.edgeSet.ncard + (r.graph.edgeSet \ r.newGraph.edgeSet).ncard ≤
      r.graph.edgeSet.ncard + 3 := by
  have hadd := (sec4EdgeCountStatement_holds r D hval).2.1
  have h1 : (r.newGraph.edgeSet ∩ r.graph.edgeSet).ncard +
      (r.graph.edgeSet \ r.newGraph.edgeSet).ncard = r.graph.edgeSet.ncard := by
    rw [Set.inter_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard r.graph.edgeSet r.newGraph.edgeSet
      (Set.toFinite _)]
  have h2 : (r.newGraph.edgeSet \ r.graph.edgeSet).ncard +
      (r.newGraph.edgeSet ∩ r.graph.edgeSet).ncard = r.newGraph.edgeSet.ncard := by
    rw [add_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard r.newGraph.edgeSet r.graph.edgeSet
      (Set.toFinite _)]
  omega

/-- Each valid replacement on `(K, S)` decreases `S.card` by `r.deleted.ncard ≥ 1` and keeps
`K'.edgeSet.ncard + 3 * S'.card ≤ K.edgeSet.ncard + 3 * S.card`. -/
theorem edge_pot_step {N : ℕ} {G : SimpleGraph (Fin N)} {S S' : Finset (Fin N)}
    {D : List (Fin N)} {r : ReplRecord (Fin N)}
    (hg : r.graph = G) (hv : r.verts = (S : Set (Fin N))) (hval : r.IsValid D)
    (hS' : (S' : Set (Fin N)) = r.newVerts) :
    S'.card + r.deleted.ncard = S.card ∧
      1 ≤ r.deleted.ncard ∧
      r.newGraph.edgeSet.ncard + 3 * S'.card ≤ G.edgeSet.ncard + 3 * S.card := by
  subst hg
  have hne := (sec4EdgeCountStatement_holds r D hval).1
  have hpos : 1 ≤ r.deleted.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne)
  have hcard : S'.card + r.deleted.ncard = S.card := by
    rw [← Set.ncard_coe_finset S', ← Set.ncard_coe_finset S, hS', ReplRecord.newVerts, ← hv]
    exact Set.ncard_sdiff_add_ncard_of_subset hval.1 (Set.toFinite _)
  have hedge := ncard_newGraph_add_sdiff_le hval
  refine ⟨hcard, hpos, by omega⟩

end GraphMinor.Compute.Crossing
