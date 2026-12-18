module

public import GroupOptimization.Wall.Region

/-!
# Descent through proper subgroups and periods

Auxiliary wall reduction for Theorem 1.3. For a nontrivial period we first solve in the
quotient. Only containment follows on pulling back. A second descent
inside the proper preimage restores exact equality of spectra.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess PackingTransversals Finset
open scoped Classical Pointwise

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} [AddCommGroup G]
  {D : GainMultidigraph V E G} {A : Finset V} {j k S : ℕ}

theorem halved {a b c : ℕ} (ha : a < c) (he : a * b = c) : a ≤ c / 2 := by
  have hb : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
    omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.mul_le_mul_left a hb).trans_eq he)

variable [Fintype G]

theorem card_split (H : AddSubgroup G) :
    Fintype.card H * Fintype.card (G ⧸ H) = Fintype.card G := by
  simpa [H.index_eq_card,Nat.card_eq_fintype_card] using H.card_mul_index

theorem half_subgroup {H : AddSubgroup G} (hp : H ≠ ⊤) :
    Fintype.card H ≤ Fintype.card G / 2 :=
  halved (subgroup_smaller hp) (card_split H)

theorem half_quotient {H : AddSubgroup G} (hp : H ≠ ⊥) :
    Fintype.card (G ⧸ H) ≤ Fintype.card G / 2 :=
  halved (quotient_smaller hp) ((Nat.mul_comm ..).trans (card_split H))

noncomputable def period (F : Set G) : AddSubgroup G :=
  AddAction.stabilizer G F.toFinset

theorem mem_period_iff {F : Set G} {g : G} : g ∈ period F ↔ ∀ x ∈ F, g + x ∈ F := by
  rw [period,AddAction.mem_stabilizer_finset']
  simp

variable [Fintype V] [Fintype E]

theorem Earlier.subgroup (ih : Earlier.{u,v,z} (Fintype.card G) k S)
    (hk : (spectrumOn D A).ncard ≤ k) (H : AddSubgroup G) (hp : H ≠ ⊤)
    (hl : spectrumOn D A ⊆ H) :
    SolvedAt D A (budget (Fintype.card G / 2) k S) := by
  let R := onArcs D (inside D A)
  have hr : spectrumOn R univ = spectrumOn D A := by rw [restrict_spectrum,inter_univ]
  obtain ⟨f,hf⟩ := weights_in_subgroup (D := R) H (trapped_iff.mpr (hr ▸ hl))
  let P := PackingTransversals.reweight R f
  have hP : (gainSpectrum P).ncard ≤ k := by
    rw [← spectrumOn_univ,← Set.ncard_image_of_injective _ H.subtype_injective,hf,hr]
    exact hk
  obtain ⟨X,L,hX,he⟩ := ih _ _ (Or.inl (subgroup_smaller hp)) H rfl V _ P rfl
  refine ⟨X,L.map H.subtype,hX.trans (budget_mono (half_subgroup hp) hP),?_⟩
  have h := hf (univ \ X)
  rw [he,restrict_spectrum,← inter_sdiff_assoc,inter_univ] at h
  exact h.symm

theorem Earlier.periodic (ih : Earlier.{u,v,z} (Fintype.card G) k S)
    (hk : (spectrumOn D A).ncard ≤ k) (ho : spectrumOn D A ≠ Set.univ)
    (hp : period (spectrumOn D A) ≠ ⊥) :
    SolvedAt D A (2 * budget (Fintype.card G / 2) k S) := by
  let H := period (spectrumOn D A)
  let π := QuotientAddGroup.mk' H
  let R := PackingTransversals.reweight D (π ∘ D.gain)
  have hr : (spectrumOn R A).ncard ≤ k := by
    rw [hom_image]
    exact (Set.ncard_image_le (Set.toFinite _)).trans hk
  obtain ⟨X,L,hX,he⟩ := (ih _ _ (Or.inl (quotient_smaller hp))).region
    (G := G ⧸ H) (D := R) (A := A) rfl rfl
  rw [hom_image] at he
  have hl : spectrumOn D (A \ X) ⊆ L.comap π :=
    fun g hg ↦ show π g ∈ (L : Set _) from he ▸ (show π g ∈ π '' spectrumOn D (A \ X) from ⟨_,hg,rfl⟩)
  have hp' : L.comap π ≠ ⊤ := by
    intro htop
    apply ho
    apply Set.eq_univ_of_forall
    intro g
    have hg : π g ∈ L := show g ∈ L.comap π from htop ▸ AddSubgroup.mem_top g
    obtain ⟨x,hx,hxg⟩ := (show π g ∈ π '' spectrumOn D (A \ X) from he ▸ hg)
    have hp : g - x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp hxg.symm
    simpa using mem_period_iff.mp hp x (spectrumOn_mono sdiff_subset hx)
  have h' := ih.subgroup ((Set.ncard_le_ncard (spectrumOn_mono sdiff_subset)).trans hk)
    _ hp' hl
  apply h'.prepend.mono
  have := hX.trans (budget_mono (half_quotient hp) hr)
  omega

end GroupOptimization.Wall
