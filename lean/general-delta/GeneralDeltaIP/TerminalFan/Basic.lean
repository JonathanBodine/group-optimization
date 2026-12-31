import GeneralDeltaChallenges.TerminalFan
import GeneralDeltaIP.TerminalPivot.Results
import GeneralDeltaIP.Binary.Metric

/-! # Choosing a spoke and bounding the rank after projection -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Relations Binary
open scoped Classical

theorem chooseFan : ChooseFan := by
  intro K _ _ _ S Q H sp
  have hyp : Hyper S Q H := ⟨sp.public_le,sp.sub,sp.hyper⟩
  by_cases pair : TwoSum S H
  · obtain ⟨_,hit,nz,a,ha,b,hb,rfl⟩ := pair
    have ab : a ≠ b := by rintro rfl; exact nz (twice _)
    have more : ¬ outside S H ⊆ {a,b} := by
      intro sub
      have bad := Set.ncard_le_ncard sub
      rw [sp.card,Set.ncard_pair ab] at bad
      omega
    obtain ⟨e,he,off⟩ := Set.not_subset.mp more
    obtain ⟨p,piv⟩ := choosePivot S Q H e hyp he
    have ea : e ≠ a := fun eq ↦ off (.inl eq)
    have eb : e ≠ b := fun eq ↦ off (.inr eq)
    exact ⟨e,p,sp,piv,fun _ ↦ ⟨a,⟨ha,ea.symm⟩,b,⟨hb,eb.symm⟩,ab,hit⟩⟩
  obtain ⟨e,he⟩ := (Set.ncard_pos (outside S H).toFinite).mp (by rw [sp.card]; decide)
  obtain ⟨p,piv⟩ := choosePivot S Q H e hyp he
  exact ⟨e,p,sp,piv,fun h ↦ (pair h).elim⟩

namespace Fan

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} {S : Set K} {Q H : Submodule (ZMod 2) K}
    {e : K} {p : K →ₗ[ZMod 2] K} {t : K →ₗ[ZMod 2] Bits M}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

theorem projected_rank (f : Fan S Q H e p) (sk : Sketch (drop S e p) Q t h) :
    3 ≤ finrank (ZMod 2) (lin ((h.comp p) '' outside S H)) := by
  have sub : lin (outside S H) ≤ whole S Q :=
    (Submodule.span_mono Set.sdiff_subset).trans le_sup_right
  have inj := sk.inj
  rw [projectSpan S Q H e p f.pivot] at inj
  have ker : lin (outside S H) ⊓ LinearMap.ker (h.comp p) ≤ lin {e} := by
    intro x hx
    have px : p x ∈ H := f.pivot.onto.le ⟨x,sub hx.1,rfl⟩
    have zero : h (p x) = 0 := LinearMap.mem_ker.mp hx.2
    exact f.pivot.ker.le ⟨sub hx.1,LinearMap.mem_ker.mpr
      (inj px H.zero_mem (zero.trans (map_zero h).symm))⟩
  have dim := Submodule.finrank_mono ker
  rw [show finrank (ZMod 2) (lin {e}) = 1 from finrank_span_singleton f.pivot.nz] at dim
  have rank := finrank_map_add_finrank_inf_ker (lin (outside S H)) (h.comp p)
  rw [f.spokes.rank,lin,Submodule.map_span] at rank
  unfold lin at *
  omega

theorem third (f : Fan S Q H e p) {a b : K} (ha : a ∈ outside S H \ {e})
    (hb : b ∈ outside S H \ {e}) (ab : a ≠ b) :
    ∃ c, outside S H \ {e} = {a,b,c} ∧ a ≠ c ∧ b ≠ c := by
  have card : (outside S H \ {e}).ncard = 3 := by
    rw [Set.ncard_sdiff_singleton_of_mem f.pivot.mem,f.spokes.card]
  have more : ¬ outside S H \ {e} ⊆ {a,b} := by
    intro sub
    have bad := Set.ncard_le_ncard sub
    rw [card,Set.ncard_pair ab] at bad
    omega
  obtain ⟨c,hc,off⟩ := Set.not_subset.mp more
  have ac : a ≠ c := fun eq ↦ off (.inl eq.symm)
  have bc : b ≠ c := fun eq ↦ off (.inr eq.symm)
  refine ⟨c,?_,ac,bc⟩
  have sub : ({a,b,c} : Set K) ⊆ outside S H \ {e} := by
    rintro _ (rfl|rfl|rfl) <;> assumption
  have size := Set.ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,(rfl : ({a,b,c} : Set K) = _)⟩
  exact (Set.eq_of_subset_of_ncard_le sub (card.trans_le size.ge)).symm

end Fan

end GroupOptimization.GeneralDeltaIP.Terminal
