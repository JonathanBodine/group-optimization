import GeneralDeltaChallenges.RelationTypes
import GeneralDeltaIP.GroupLiteral.Parity

/-! # Uniqueness of a physical coordinate's literal reading

Swaps determine a proper reading up to complementation in its group.
A codeword nonzero on that group distinguishes the complementary readings.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Block
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {F G : Set M}

theorem Typed.not_pure (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (h : Typed L g d F) : d ∉ pureSet L g := by
  rintro ⟨pure,live⟩
  obtain ⟨read,rfl|⟨i,⟨a,ha⟩,sub⟩⟩ := h
  · exact live (fun x hx ↦ (read x hx).trans (parity_empty _))
  obtain ⟨b,hb,out⟩ := Set.not_subset.mp sub.2
  have same : g a = g b := (show g a = i from sub.1 ha).trans (show g b = i from hb).symm
  obtain ⟨x,hx,eq⟩ := grp.swap all same
  have zero : codeMap E g x = 0 := by
    change collapse g (marks E M x) = 0
    rw [eq,collapse_pair,same,self_pair]
  have val := pure x hx zero
  rw [read x hx,eq,parity_pair_zero] at val
  exact out (val.mp ha)

private theorem typed_subset (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (h : Typed L g d F) (k : Typed L g d G) : F ⊆ G := by
  intro a ha
  by_contra out
  obtain ⟨read,empty|⟨i,_,sub⟩⟩ := h
  · simp [empty] at ha
  have ga : g a = i := sub.1 ha
  have opposite (m) (hm : m ∈ fiber g i) : m ∈ G ↔ m ∉ F := by
    obtain ⟨x,hx,eq⟩ := grp.swap all (ga.trans (show g m = i from hm).symm)
    have same := (read x hx).symm.trans (k.1 x hx)
    rw [eq] at same
    have e : (a ∈ F ↔ m ∈ F) ↔ (a ∈ G ↔ m ∈ G) := by
      rw [← parity_pair_zero,← parity_pair_zero,same]
    tauto
  obtain ⟨b,hb,miss⟩ := Set.not_subset.mp sub.2
  have bg := (opposite b hb).mpr miss
  have comp : G = fiber g i \ F := by
    obtain empty|⟨j,_,sub'⟩ := k.2
    · simp [empty] at bg
    have ij : i = j := (show g b = i from hb).symm.trans (sub'.1 bg)
    subst j
    exact Set.Subset.antisymm
      (fun m hm ↦ ⟨sub'.1 hm,(opposite m (sub'.1 hm)).mp hm⟩)
      (fun m hm ↦ (opposite m hm.1).mpr hm.2)
  choose f act inv using grp.cover
  obtain ⟨c,hc,nz⟩ := grp.full i
  rw [← Representatives.onto grp (show Reps L g f from ⟨act,inv⟩)] at hc
  obtain ⟨x,hx,rfl⟩ := hc
  have mem := (mem_restricted.mp hx).1
  have same := (k.1 x mem).symm.trans (read x mem)
  rw [comp,parity_diff sub.1] at same
  exact nz (add_right_cancel (same.trans (zero_add _).symm))

theorem unique : Unique := by
  intro E M I _ _ _ T L s r g C d F G grp all h k
  exact Set.Subset.antisymm (typed_subset grp all h k) (typed_subset grp all k h)

end GroupOptimization.GeneralDeltaIP.Relations
