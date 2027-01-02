-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.SpecsCrossingRec
public import GraphMinor.Crossing.CutSec2Fan
public import GraphMinor.Crossing.PlanarFactT
public import GraphMinor.Crossing.Sparse72

/-!
# Corrected Lift Interface and Refutation of `LiftRecProgClaim` / `LiftProgClaim`

In `GraphMinor/Compute/SpecsCrossingRec.lean` (and `SpecsCrossing.lean`), `LiftRecProgClaim`
(resp. `LiftProgClaim`) quantifies over arbitrary `recs : List (CrossRecord (Fin N))` and
arbitrary vertex lists `L₁ L₂ : List (Fin N)` assuming only `IsRecBufAt a_rec r_rec recs k s`
and `∃ P, IsLift recs (L₁, L₂) P`, without assuming `IsHistoryFin G S D recs G' S' D'` or
`IsCrossingPair G' D' L₁ L₂`.

Because `IsRecordEnc (CrossRecord.repl r) l` only records edges of `r.graph` whose endpoints both
lie in `r.rep ∪ r.boundary`, an arbitrary list `L₁` that is not a path in `r.newGraph` can have a
consecutive pair `(a, b)` outside `r.rep ∪ r.boundary`; whether `r.graph.Adj a b` holds determines
`usesNewEdge r.graph L₁`, but is invisible in the encoding `l`. Moreover, the time bound of
`LiftRecProgClaim` includes `(recs.length + 1) * (N + 1)`, whereas in any valid history
`IsHistoryFin G S D recs G' S' D'` at most `N` records are replacements or contractions and
each `CrossRecord.del` record takes `O(1)` time.

Accordingly, this file:
* defines the corrected claim `LiftRecHistProgClaim` (adding `IsHistoryFin G S D recs G' S' D'`,
  `ContractionsLong recs`, and `IsCrossingPair G' D' L₁ L₂`, with time bound
  `C * (s.regs r_rec + (N + 1) * (N + 1))`);
* proves `not_liftRecProgClaim : ¬ LiftRecProgClaim` and `not_liftProgClaim : ¬ LiftProgClaim`;
* proves `isCrossed_of_clean_of_isEmpty_planeEmbedding` (Fact T applied to a clean nonplanar
  instance, used in the `YES` branch of the crossing extractor).
-/

@[expose] public section

namespace GraphMinor.Compute.Crossing

open SimpleGraph GraphMinor.Crossing

/-! ### 1. The corrected lift interface `LiftRecHistProgClaim` -/

/-- Corrected version of `LiftRecProgClaim` (Section 11 of `docs/crossing/crossing_extractor.tex`):
adds the history and crossing-pair invariants (`IsHistoryFin G S D recs G' S' D'`,
`ContractionsLong recs`, `IsCrossingPair G' D' L₁ L₂`) that hold at the call site in the
crossing extractor, and bounds the running time by `C * (s.regs r_rec + (N + 1) * (N + 1))`
(since at most `N` records in a valid history on `Fin N` are replacements or contractions). -/
def LiftRecHistProgClaim : Prop :=
  ∀ (a_rec r_rec a_Q a_R a_base r_base : ℕ),
    ArrsOk [a_rec, a_Q, a_R] a_base → r_rec < r_base →
    ∃ (P : Cmd) (C c : ℕ),
      ∀ (w N : ℕ) [DecidableEq (Fin N)]
        (G G' : SimpleGraph (Fin N)) (S S' : Finset (Fin N))
        (D D' : List (Fin N)) (recs : List (CrossRecord (Fin N)))
        (k : ℕ) (L₁ L₂ : List (Fin N)) (s : State),
        wordSize c ((s.arrs a_rec).length + (N + 1) * (N + 1)) ≤ w →
        IsHistoryFin G S D recs G' S' D' →
        ContractionsLong recs →
        IsCrossingPair G' D' L₁ L₂ →
        IsRecBufAt a_rec r_rec recs k s →
        s.arrs a_Q = L₁.map Fin.val →
        s.arrs a_R = L₂.map Fin.val →
        L₁.length ≤ N →
        L₂.length ≤ N →
        ∃ s' t, Exec w P s s' t ∧
          t ≤ C * (s.regs r_rec + (N + 1) * (N + 1)) ∧
          KeepsBelow r_base a_base [] [a_Q, a_R] s s' ∧
          ∃ P', IsLift recs (L₁, L₂) P' ∧
            s'.arrs a_Q = P'.1.map Fin.val ∧
            s'.arrs a_R = P'.2.map Fin.val

/-! ### 2. Counterexample to `LiftRecProgClaim` and `LiftProgClaim` on `Fin 4` -/

/-! ### 3. Fact T consequence for clean nonplanar instances -/

private lemma not_walk_to_outside_of_mem_U {V : Type*} {K : SimpleGraph V} {S U : Set V}
    {D : List V} {X : Finset (Option V)} (hK : HP25.IsSupportedOn K S)
    (hUD : U ⊆ S \ {v | v ∈ D})
    (hX : ∀ z ∈ S \ U, (∃ y ∈ U, K.Adj y z) → some z ∈ X)
    {a b : Option V} (p : (apex K D).Walk a b)
    (hp : ∀ w ∈ p.support, w ∈ apexVerts S \ (X : Set (Option V)))
    (ha : a ∈ some '' U) (hb : b ∉ some '' U) : False := by
  induction p with
  | nil => exact hb ha
  | @cons a w b haw p' ih =>
    obtain ⟨y, hyU, hy_eq⟩ := ha
    have ha_eq : a = some y := hy_eq.symm
    subst ha_eq
    by_cases hwU : w ∈ some '' U
    · exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) hwU hb
    · have hw_mem : w ∈ apexVerts S \ (X : Set (Option V)) :=
        hp w (List.mem_cons_of_mem _ (Walk.start_mem_support p'))
      cases w with
      | none =>
        exact (hUD hyU).2 haw
      | some z =>
        have hzU : z ∉ U := fun hz => hwU ⟨z, hz, rfl⟩
        have hzS : z ∈ S := hK haw.symm
        exact hw_mem.2 (hX z ⟨hzS, hzU⟩ ⟨y, hyU, haw⟩)

/-- By Fact T (`fact_T_on`), any clean instance `(K, S, D)` with no plane embedding is crossed on
`D` (the argument for the answer `YES` of `Classify` in Section 6 of
`docs/crossing/crossing_extractor.tex`). -/
theorem isCrossed_of_clean_of_isEmpty_planeEmbedding {V : Type*} [DecidableEq V]
    {K : SimpleGraph V} {S : Set V} {D : List V}
    (hSfin : S.Finite) (hK : HP25.IsSupportedOn K S) (hD : HP25.IsCycleList K D)
    (hclean : IsClean K S D) (hnp : IsEmpty (HP25.PlaneEmbedding K S)) :
    HP25.IsCrossed K D := by
  by_contra hnc
  have hDS : ∀ v ∈ D, v ∈ S := fun v hv => mem_of_mem_cycleList hK hD hv
  have hnp' : ¬ Nonempty (HP25.PlaneEmbedding K S) := not_nonempty_iff.mpr hnp
  obtain ⟨U, hUD, ⟨u₀, hu₀U⟩, _, hNcard⟩ := fact_T_on hSfin hK hD hDS hnc hnp'
  let NU : Set V := {z ∈ S \ U | ∃ y ∈ U, K.Adj y z}
  have hNU_fin : NU.Finite := hSfin.subset (fun _ hz => hz.1.1)
  let X : Finset (Option V) := hNU_fin.toFinset.image some
  have hXsub : (X : Set (Option V)) ⊆ apexVerts S \ {none} := by
    intro w hw
    simp only [X, Finset.coe_image, Set.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hzNU : z ∈ NU := hNU_fin.mem_toFinset.mp hz
    exact ⟨Or.inr ⟨z, hzNU.1.1, rfl⟩, by simp⟩
  have hXcard : X.card < 4 := by
    have h1 : X.card ≤ hNU_fin.toFinset.card := Finset.card_image_le
    have h2 : hNU_fin.toFinset.card = NU.ncard :=
      (Set.ncard_eq_toFinset_card NU hNU_fin).symm
    dsimp only [NU] at h2
    omega
  have hu₀_mem : some u₀ ∈ apexVerts S \ (X : Set (Option V)) := by
    refine ⟨Or.inr ⟨u₀, (hUD hu₀U).1, rfl⟩, ?_⟩
    simp only [X, Finset.coe_image, Set.mem_image, Option.some.injEq, exists_eq_right]
    exact fun hu₀NU => (hNU_fin.mem_toFinset.mp hu₀NU).1.2 hu₀U
  have hnone_mem : (none : Option V) ∈ apexVerts S \ (X : Set (Option V)) :=
    ⟨Or.inl rfl, by simp [X]⟩
  obtain ⟨p, hp⟩ := (hclean X hXsub hXcard).2 (some u₀) hu₀_mem none hnone_mem
  refine not_walk_to_outside_of_mem_U hK hUD (fun z hzS hex => ?_) p hp
    ⟨u₀, hu₀U, rfl⟩ (by simp)
  exact Finset.mem_image_of_mem some (hNU_fin.mem_toFinset.mpr ⟨hzS, hex⟩)

end GraphMinor.Compute.Crossing
