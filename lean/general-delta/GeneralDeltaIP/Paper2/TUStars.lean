import GeneralDeltaChallenges.Paper2TUStars
import GroupOptimization.TU.LaminarTreeAlg

/-! # Applying the constructive star refinement and separating its centers -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open StarRefinement
open private key_owner from GroupOptimization.TU.StarRefinement

theorem separatedCenters {T : SumTree} {n : ℕ} (h : T.labelling n) : SeparatedCenters T := by
  intro b hb v H _ l hl il len k hk _ _ ne c d hc hd
  have disjoint (i : Fin b.edges) (a : H.tail i = c ∨ H.head i = c)
      (z : H.tail i = d ∨ H.head i = d) : False := by
    have p : i ∈ b.label ⁻¹' l.labels := hc.symm ▸ a
    have q : i ∈ b.label ⁻¹' k.labels := hd.symm ▸ z
    exact ne (key_owner h.2.2.1 hl hk p q)
  constructor
  · rintro rfl
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l.keys (by intro he; simp [he] at len)
    obtain ⟨i,hi⟩ := (h.2.2.2.2 b hb x (h.2.2.2.1 l hl x hx)).mpr ⟨l,hl,il,hx⟩
    have p : i ∈ b.label ⁻¹' l.labels := by simpa [Link.labels,hi]
    rw [hc] at p
    exact disjoint i p p
  · intro i e
    rcases e with ⟨a,z⟩|⟨a,z⟩
    · exact disjoint i (.inl a) (.inr z)
    · exact disjoint i (.inr z) (.inl a)

theorem refineStars : RefineStars := by
  obtain ⟨p,C,d,free,run⟩ := LaminarTrees.Star.sharp
  refine ⟨p,C,d,free,?_⟩
  intro n r A M T tree promise
  obtain ⟨t,y,U,exec,cost,out,hu,ref,_⟩ := run n r A M T tree promise
  exact ⟨t,y,U,exec,cost,out,hu,ref,separatedCenters hu.1.2.1⟩

theorem noncrossingAndStars : NoncrossingAndStars :=
  ⟨StarRefinement.noncrossing, refineStars⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
