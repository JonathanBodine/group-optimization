import GeneralDeltaChallenges.TerminalAmbient
import GeneralDeltaIP.GroupFresh.Basic

/-! # Terminal readings on a one-dimensional trace

A nonzero reading spanning a generated trace must itself have weight at
most two. Public readings have even weight, so they are pairs or zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type} [Fintype M]
    {S X : Set K} {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem Traces.line (tr : Traces S Q t) (pub : Public Q t)
    (sub : X ⊆ S) (hx : x ∈ lin X) (h : x ∈ Q)
    (unique : ∀ z ∈ lin X, z ∈ Q → z = 0 ∨ z = x) : Simple (t x) := by
  by_cases zero : t x = 0
  · exact .inl zero
  have small : wt (t x) ≤ 2 := by
    by_contra bad
    let U := (lin X ⊓ Q).map t
    have bot : Submodule.span (ZMod 2) (light U) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨z,⟨mem,hit⟩,rfl⟩,le⟩
      rcases unique z mem hit with rfl|rfl
      · exact map_zero t
      exact (bad le).elim
    exact zero (bot (tr X sub (show t x ∈ U from ⟨x,⟨hx,h⟩,rfl⟩)))
  have mem : t x ∈ even M := pub.full ▸ (show t x ∈ Q.map t from ⟨x,h,rfl⟩)
  have sum : ∑ i, t x i = 0 := by
    have eq : parity Set.univ (t x) = 0 := LinearMap.mem_ker.mp mem
    simpa [parity] using eq
  obtain ⟨b,hb⟩ := Function.ne_iff.mp zero
  obtain ⟨a,_,eq⟩ := light_pair sum small hb
  exact .inr ⟨a,b,eq⟩

private theorem single_cases {z : K} (hz : z ∈ lin {x}) : z = 0 ∨ z = x := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) a with rfl|rfl
  · exact .inl (zero_smul _ _)
  exact .inr (one_smul _ _)

theorem Traces.single (tr : Traces S Q t) (pub : Public Q t)
    (hx : x ∈ S) (h : x ∈ Q) : Simple (t x) :=
  tr.line pub (Set.singleton_subset_iff.mpr hx) (Submodule.mem_span_singleton_self _) h
    (fun _ hz _ ↦ single_cases hz)

theorem Traces.two (tr : Traces S Q t) (pub : Public Q t) (hx : x ∈ S)
    (hy : y ∈ S) (nx : x ∉ Q) (h : x + y ∈ Q) : Simple (t (x+y)) := by
  have sub : ({x} ∪ {y} : Set K) ⊆ S :=
    Set.union_subset (Set.singleton_subset_iff.mpr hx) (Set.singleton_subset_iff.mpr hy)
  refine tr.line pub sub (Submodule.add_mem _ (Submodule.subset_span (.inl rfl))
    (Submodule.subset_span (.inr rfl))) h ?_
  intro z hz hit
  rw [lin,Submodule.span_union] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  rcases single_cases hu with rfl|rfl <;> rcases single_cases hv with rfl|rfl
  · exact .inl (zero_add _)
  · rw [zero_add] at hit
    exact (nx ((Q.add_mem_iff_left hit).mp h)).elim
  · rw [add_zero] at hit
    exact (nx hit).elim
  exact .inr rfl

end GroupOptimization.GeneralDeltaIP.Terminal
