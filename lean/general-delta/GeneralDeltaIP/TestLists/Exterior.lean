import GeneralDeltaChallenges.RelationLists
import GeneralDeltaIP.TestPivot.Basic
import GeneralDeltaIP.PairDetach.Results

/-! # Exterior support restrictions and lists of equal readings -/

namespace GroupOptimization.GeneralDeltaIP.Relations.Listing

open Function Wing

variable {E M : Type} {T L : Rel E M} {D Z : Set E} {x y : Bits (E ⊕ M)}

noncomputable def exterior (L : Rel E M) := Splitting.restrict (live L)ᶜ

def pins (L : Rel E M) (Z : Set E) (S : Set (E ⊕ M)) :=
  Z ∪ {e ∈ rest L | Sum.inl e ∉ S}

theorem outside {e : E} (he : e ∈ rest L) : Sum.inl e ∈ (live L)ᶜ := by
  rintro ⟨u,hu,hit⟩
  exact hit (he u hu)

theorem restrict_pins (all : active L = Set.univ) (S : Set (E ⊕ M)) :
    x ∈ pinned T (pins L Z S) ↔ x ∈ pinned T Z ∧ support (exterior L x) ⊆ S := by
  rw [mem_pinned,mem_pinned]
  constructor
  · rintro ⟨mem,zero⟩
    refine ⟨⟨mem,fun e he ↦ zero e (.inl he)⟩,?_⟩
    intro a hit
    have off : a ∈ (live L)ᶜ := Set.support_indicator_subset hit
    cases a with
    | inl e =>
      have restE : e ∈ rest L := fun u hu ↦ by_contra fun nz ↦ off ⟨u,hu,nz⟩
      exact by_contra fun n ↦ hit ((Set.indicator_of_mem off x).trans
        (zero e (.inr ⟨restE,n⟩)))
    | inr m => exact (off (show m ∈ active L from all.symm ▸ Set.mem_univ _)).elim
  rintro ⟨⟨mem,zero⟩,sub⟩
  refine ⟨mem,?_⟩
  rintro e (he|⟨he,n⟩)
  · exact zero _ he
  exact by_contra fun nz ↦ n (sub (show Sum.inl e ∈ support (exterior L x) from
    (Set.indicator_of_mem (outside he) x).trans_ne nz))

theorem step (sec : Section T L) (sub : Z ⊆ rest L) (hy : y ∈ pinned T Z)
    (elem : Pair.Elementary ((pinned T Z).map (exterior L)) (exterior L y)) :
    OneMore T L y := by
  obtain ⟨mem,zero⟩ := mem_pinned.mp hy
  refine exterior_step sec mem ⟨mem_keep_iff.mpr ⟨_,mem,rfl⟩,elem.2.1,?_⟩
  intro w hw nz le
  obtain ⟨v,hv,rfl⟩ := mem_keep_iff.mp hw
  have pin : v ∈ pinned T Z := by
    refine mem_pinned.mpr ⟨hv,fun d hd ↦ ?_⟩
    have off := outside (sub hd)
    exact by_contra fun hit ↦ le ((Set.indicator_of_mem off v).trans_ne hit)
      ((Set.indicator_of_mem off y).trans (zero d hd))
  exact elem.2.2 _ ⟨_,pin,rfl⟩ nz le

variable [Fintype M]

theorem translate (T : Rel E M) (all : active L = Set.univ) (Z : Set E)
    (P : E → Set M) (S : Set (E ⊕ M)) (A : Set D) :
    tests T (Subtype.val '' A) (pins L Z S) P =
      (signals (pinned T Z) (exterior L) (listed P D) (listMap P D) S A).comap
        (sums (Subtype.val : ↥(P '' D) → Set M)) := by
  ext z
  constructor
  · rintro ⟨x,hx,read⟩
    obtain ⟨pin,sub⟩ := (restrict_pins all S).mp hx
    exact ⟨x,pin,sub,fun d hd ↦ read d.val ⟨d,hd,rfl⟩⟩
  rintro ⟨x,pin,sub,read⟩
  refine ⟨x,(restrict_pins all S).mpr ⟨pin,sub⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact read d hd

end GroupOptimization.GeneralDeltaIP.Relations.Listing
