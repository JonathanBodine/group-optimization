import GeneralDeltaChallenges.Trips
import GeneralDeltaIP.EarlyVisits.Results
import GeneralDeltaIP.Connections.Results

/-! # Finding a region admitting an advance from each start

A walk missing the region can be completed by its return connection.
Otherwise truncate the walk at an earlier unspoiled region and use
the turn supplied there.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.OneNetwork

open Finset DirectedPaths

variable {V I : Type} {f : I → Dart V}

private theorem initial (p : DirWalk (directed f)) {F G : List (State V)} {x : State V}
    (eq : p.verts = F ++ x :: G) {A : Set V} (safe : ∀ z ∈ F ++ [x], z.1 ∈ A) :
    Connect f A p.start x := by
  have sub : F ++ [x] <+: p.verts := ⟨G, by simp [eq]⟩
  let q : DirWalk (directed f) := ⟨F ++ [x], by simp, p.chain.prefix sub⟩
  have head : q.start = p.start := by
    change (F ++ [x]).head _ = p.verts.head _
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, eq]
    cases F <;> simp
  have last : q.finish = x := List.getLast_append_singleton _
  exact head ▸ last ▸ connect_of_walk q safe

theorem advances {t w m : ℕ} {W : Fin t → Set V} {τ : Fin t → Terminals V w}
    {Y : Fin t → Finset V} {E : Fin t → Finset (Fin t)}
    {u : Bool → State V} {P : Bool → DirWalk (directed f)}
    (trip : Trips f W τ Y E u P) (apart : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (cost : ∀ i, (E i).card ≤ m) (large : 2*(m+1) < t) :
    ∃ i, ∀ d, Advance f (openSites (W i) (Y i)) (u d) (u (!d)) := by
  let R (i) : Set (State V) := {x | x.1 ∈ W i}
  have dis : Pairwise fun i j ↦ Disjoint (R i) (R j) :=
    fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp (apart ne) a b
  obtain ⟨i, good⟩ := earlyVisits R dis E cost large (fun d ↦ (P d).verts)
  refine ⟨i, fun d ↦ ?_⟩
  rcases good d with miss | ⟨j, clean, F, x, G, eq, hit, before⟩
  · obtain ⟨ne, back⟩ := trip.through d i
    refine ⟨_, ne, ?_, Or.inl back⟩
    rw [← trip.start d, ← trip.finish d]
    exact connect_of_walk _ fun z hz ↦ ⟨miss z hz, trip.safe d i z hz⟩
  obtain ⟨ne, e, turn⟩ := trip.turn i j clean x hit
  refine ⟨x, ne d, ?_, ?_⟩
  · rw [← trip.start d]
    apply initial _ eq
    have sub : F ++ [x] <+: (P d).verts := ⟨G, by simp [eq]⟩
    exact fun z hz ↦ ⟨before z hz, trip.safe d i z (sub.subset hz)⟩
  cases d <;> cases e <;> first | exact Or.inl turn | exact Or.inr turn

end GroupOptimization.GeneralDeltaIP.Flow.OneNetwork
