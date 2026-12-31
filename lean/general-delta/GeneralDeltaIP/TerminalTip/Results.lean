import GeneralDeltaIP.TerminalTip.Basic
import GeneralDeltaIP.TerminalProject.Results

/-! # Transporting the public readings and traces through a tip projection -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations

theorem tipProject : TipProject := by
  rintro K _ _ _ M _ S Q t c m χ pub tr st ⟨hc, _, one, vanish⟩ p D B
  have val (x) : p x = x + χ x • c := rfl
  have zero : p c = 0 := by rw [val, one, one_smul, twice]
  have fix (x) (hx : x ∈ D) : p x = x := by rw [val, vanish x hx, zero_smul, add_zero]
  have ker : LinearMap.ker p ≤ lin {c} := by
    intro x hx
    have eq := LinearMap.mem_ker.mp hx
    rw [val] at eq
    rw [eq_neg_of_add_eq_zero_left eq, minus_eq]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  refine ⟨Tip.rank hc zero fix ker, Tip.strong hc.1 st zero fix, ?_⟩
  have dis : Disjoint (lin {c}) Q := by
    apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    intro x hx
    exact (one_point hx.1).resolve_right fun eq ↦ hc.2 (eq ▸ hx.2)
  obtain ⟨u,read,off⟩ := Projection.extend t dis
  have agree (x) (hx : x ∈ Q) : u (p x) = t x := by
    have uc := LinearMap.mem_ker.mp (off (Submodule.mem_span_singleton_self _))
    rw [val, map_add, map_smul, uc, smul_zero, add_zero, read x hx]
  refine ⟨u, ⟨pub.large, ?_, ?_⟩, ?_, agree⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [agree x hx, agree y hy] at eq
    exact congrArg p (pub.inj hx hy eq)
  · rw [← pub.full]
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(agree x hx).symm⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,agree x hx⟩
  intro X sub
  have image : (lin (insert c X)).map p = lin X :=
    Tip.map_insert zero fun x hx ↦ fix x (sub hx)
  have eq : (lin X ⊓ B).map u = (lin (insert c X) ⊓ Q).map t := by
    apply le_antisymm
    · rintro _ ⟨_,⟨mem,⟨q,hq,rfl⟩⟩,rfl⟩
      rw [← image] at mem
      obtain ⟨y,hy,same⟩ := mem
      have diff : q - y ∈ lin {c} :=
        ker (LinearMap.mem_ker.mpr (by rw [map_sub, same, sub_self]))
      have incl : lin {c} ≤ lin (insert c X) :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      exact ⟨q,⟨(Submodule.sub_mem_iff_left _ hy).mp (incl diff), hq⟩,(agree q hq).symm⟩
    rintro _ ⟨q,⟨mem,hq⟩,rfl⟩
    have hit : p q ∈ lin X := by rw [← image]; exact ⟨q,mem,rfl⟩
    exact ⟨p q,⟨hit,⟨q,hq,rfl⟩⟩,agree q hq⟩
  rw [eq]
  exact tr _ (Set.insert_subset hc.1 (sub.trans Set.sdiff_subset))

end GroupOptimization.GeneralDeltaIP.Terminal
