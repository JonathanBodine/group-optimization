import GeneralDeltaChallenges.TransportGap
import GeneralDeltaIP.TransportPairs.Basic

/-! # Composing two systems in boundary difference coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Relations PairRepair

variable {E F M N : Type}

private theorem gap_mem (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits M)
    (a : Bits E) (y : Bits M) :
    Sum.elim a y ∈ gaps T d ↔ ∃ u, Sum.elim a u ∈ T ∧ d u = y := by
  constructor
  · rintro ⟨w,hw,eq⟩
    have h : phys E M w = a := congrArg (phys E M) eq
    refine ⟨marks E M w,?_,congrArg (marks E M) eq⟩
    rwa [← h,expand]
  rintro ⟨u,hu,rfl⟩
  refine ⟨_,hu,?_⟩
  funext i
  cases i <;> rfl

/-- Any two representatives of the same inner differences are
interchangeable in the first relation. -/
private theorem replace_inner {T : Relations.Rel E M} {d : Bits M →ₗ[ZMod 2] Bits M}
    (inv : translation T) (ker : constantsOnly d) {a : Bits E} {u v : Bits M}
    (hu : Sum.elim a u ∈ T) (same : d u = d v) : Sum.elim a v ∈ T := by
  obtain ⟨c,flat⟩ := ker (v-u) (by rw [map_sub,same,sub_self])
  have eq : Sum.elim a v = Sum.elim a u + c • Sum.elim (0 : Bits E) (1 : Bits M) := by
    funext i
    cases i with
    | inl e => simp
    | inr m =>
      have atM : v m - u m = c := flat m
      simpa [add_comm] using sub_eq_iff_eq_add.mp atM
  rw [eq]
  exact T.add_mem hu (T.smul_mem c inv)

private theorem gap_compose (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
    (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N)
    (inv : translation T) (ker : constantsOnly d) (a : Bits E) (b : Bits F) (z : Bits N) :
    Sum.elim (Sum.elim a b) z ∈ gaps (series T Q) e ↔
      Sum.elim (Sum.elim a b) z ∈ series (gaps T d) (gaps Q (both d e)) := by
  rw [gap_mem,seriesSpec]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,hu,hq⟩ := (seriesSpec ..).mp hw
    refine ⟨d u,(gap_mem ..).mpr ⟨u,hu,rfl⟩,(gap_mem ..).mpr ⟨_,hq,?_⟩⟩
    funext i
    cases i <;> rfl
  rintro ⟨y,hy,hq⟩
  obtain ⟨u,hu,rfl⟩ := (gap_mem ..).mp hy
  obtain ⟨w,hw,eq⟩ := (gap_mem ..).mp hq
  have left : d (phys M N w) = d u := congrArg (phys M N) eq
  have right : e (marks M N w) = z := congrArg (marks M N) eq
  refine ⟨_,(seriesSpec ..).mpr ⟨_,replace_inner inv ker hu left.symm,?_⟩,right⟩
  rwa [expand]

theorem gapSeries : GapSeries := by
  intro E F M N T Q d e inv ker
  ext x
  have h := gap_compose T Q d e inv ker (phys E F (phys _ N x))
    (marks E F (phys _ N x)) (marks _ N x)
  rwa [expand,expand] at h

end GroupOptimization.GeneralDeltaIP.Transport
