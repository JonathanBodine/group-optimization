-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Crossing.Statements
import GraphMinor.Menger.SimpleGraph

/-!
# Section 2 of the crossing extractor: clean instances and four-fans

This file proves the equivalence in Section 2 of `docs/crossing/crossing_extractor.tex` between
cleanliness (`IsClean K S D`, that is, `𝓡_4(K + x, x)`) and the existence of a four-fan to `D` from
every off-cycle vertex (`cleanIffFourFan_proved : CleanIffFourFanStatement`), using Menger's theorem
for finite simple graphs (`GraphMinor.Menger.exists_disjointPaths`).

It also provides basic lemmas on `ReachIn`, `IsConnectedOn`, `apex`, and `apexVerts` used across
the separator and restoration files.
-/

public section

namespace GraphMinor.Crossing

open SimpleGraph Set

universe u

variable {V W : Type*}

/-! ### Basic lemmas on `ReachIn`, `IsConnectedOn`, `apex`, and `apexVerts` -/

theorem ReachIn.refl {G : SimpleGraph W} {T : Set W} {a : W} (ha : a ∈ T) :
    ReachIn G T a a :=
  ⟨.nil, fun y hy => by
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy ▸ ha⟩

theorem ReachIn.symm {G : SimpleGraph W} {T : Set W} {a b : W} (h : ReachIn G T a b) :
    ReachIn G T b a := by
  rcases h with ⟨p, hp⟩
  refine ⟨p.reverse, fun y hy => hp y ?_⟩
  simpa [Walk.support_reverse] using hy

theorem ReachIn.trans {G : SimpleGraph W} {T : Set W} {a b c : W}
    (h1 : ReachIn G T a b) (h2 : ReachIn G T b c) :
    ReachIn G T a c := by
  rcases h1 with ⟨p, hp⟩
  rcases h2 with ⟨q, hq⟩
  refine ⟨p.append q, fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff] at hy
  exact hy.elim (hp y) (hq y)

theorem ReachIn.mono {G : SimpleGraph W} {T T' : Set W} {a b : W}
    (h : T ⊆ T') (hr : ReachIn G T a b) :
    ReachIn G T' a b := by
  rcases hr with ⟨p, hp⟩
  exact ⟨p, fun y hy => h (hp y hy)⟩

theorem ReachIn.of_adj {G : SimpleGraph W} {T : Set W} {a b : W}
    (hab : G.Adj a b) (ha : a ∈ T) (hb : b ∈ T) :
    ReachIn G T a b := by
  refine ⟨hab.toWalk, fun y hy => ?_⟩
  simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hy
  exact hy.elim (fun h => h ▸ ha) (fun h => h ▸ hb)

theorem ReachIn.mem_right {G : SimpleGraph W} {T : Set W} {a b : W} (h : ReachIn G T a b) :
    b ∈ T := by
  rcases h with ⟨p, hp⟩
  exact hp b p.end_mem_support

theorem isConnectedOn_of_reachIn {G : SimpleGraph W} {T : Set W} {x : W}
    (hx : x ∈ T) (h : ∀ a ∈ T, ReachIn G T a x) :
    IsConnectedOn G T :=
  ⟨⟨x, hx⟩, fun a ha b hb => (h a ha).trans (h b hb).symm⟩

theorem support_subset_of_isSupportedOn {K : SimpleGraph V} {S : Set V}
    (hK : HP25.IsSupportedOn K S) {a b : V} (ha : a ∈ S) (p : K.Walk a b) :
    ∀ y ∈ p.support, y ∈ S := by
  induction p with
  | nil =>
    intro y hy
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy ▸ ha
  | @cons u w b hadj rest ih =>
    have hw : w ∈ S := hK hadj.symm
    intro y hy
    rw [Walk.support_cons, List.mem_cons] at hy
    exact hy.elim (fun h => h ▸ ha) (ih hw y)

theorem mem_of_mem_cycleList {K : SimpleGraph V} {S : Set V} {D : List V}
    (hK : HP25.IsSupportedOn K S) (hD : HP25.IsCycleList K D) {d : V} (hd : d ∈ D) :
    d ∈ S := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hlen : (D.rotate 1).length = D.length := by simp
  have hmem : (D[i], (D.rotate 1)[i]'(by omega)) ∈ D.zip (D.rotate 1) := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hlen, hi], by simp⟩
  exact hK (hD.2.2 _ hmem)

/-- Embedding a walk of `K` into `apex K D` via `some`. -/
abbrev someHom (K : SimpleGraph V) (D : List V) : K →g apex K D where
  toFun := some
  map_rel' h := h

theorem reachIn_apex_of_reachIn {K : SimpleGraph V} {D : List V} {A : Set V}
    {T : Set (Option V)} (hAT : ∀ y ∈ A, some y ∈ T) {a b : V}
    (hr : ReachIn K A a b) :
    ReachIn (apex K D) T (some a) (some b) := by
  rcases hr with ⟨p, hp⟩
  refine ⟨p.map (someHom K D), fun z hz => ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  rcases hz with ⟨y, hy, rfl⟩
  exact hAT y (hp y hy)

/-! ### Proof of `CleanIffFourFanStatement` -/

end GraphMinor.Crossing
