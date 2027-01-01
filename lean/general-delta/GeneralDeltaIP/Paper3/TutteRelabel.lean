import GeneralDeltaIP.Paper3.TutteChart
import GeneralDeltaIP.Components.Relabel

/-!
# Pivoting preserves the represented binary minor
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical

variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

def exchange (x : I) (c : J) : I ⊕ J ≃ I ⊕ J :=
  Equiv.swap (Sum.inl x) (Sum.inr c)

theorem swap_inl (hx : y ≠ x) : exchange x c (.inl y) = .inl y :=
  Equiv.swap_apply_of_ne_of_ne (fun eq ↦ hx (Sum.inl.inj eq)) (by simp)

theorem swap_inr (hc : d ≠ c) : exchange x c (.inr d) = .inr d :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (fun eq ↦ hc (Sum.inr.inj eq))

theorem exchange_le (u : B x c ≠ 0) :
    graph (pivot B x c) ≤ Replication.copies (graph B) (exchange x c) := by
  apply graph_le
  intro i
  by_cases eq : i = x
  · subst i
    refine ⟨word B x,word_mem _ _,?_⟩
    change word B x ∘ exchange x c = _
    funext v
    rcases v with a|j
    · by_cases ax : a = x
      · subst a
        simp [exchange,word,nz_bit u]
      simp [swap_inl ax,word]
    by_cases jc : j = c
    · subst j
      simp [exchange,word,binary_entry u,nz_bit u]
    simp [swap_inr jc,word,binary_entry u]
  refine ⟨word B i + B i c • word B x,(graph B).add_mem (word_mem _ _)
    ((graph B).smul_mem _ (word_mem _ _)),?_⟩
  change (word B i + B i c • word B x) ∘ exchange x c = _
  funext v
  rcases v with a|j
  · by_cases ax : a = x
    · subst a
      simp [exchange,word,nz_bit u,CharTwo.add_self_eq_zero,Ne.symm eq]
    simp [swap_inl ax,word,ax]
  by_cases jc : j = c
  · subst j
    simp [exchange,word,binary_entry u,Ne.symm eq]
  simp [swap_inr jc,word,binary_entry u,jc,eq]

theorem pivot_minor (u : B x c ≠ 0) : HasMinor (graph B) (graph (pivot B x c)) := by
  suffices graph (pivot B x c) = Replication.copies (graph B) (exchange x c) by
    rw [this]
    exact Minor.refl.has.relabel _
  refine le_antisymm (exchange_le u) ?_
  have nz : pivot B x c x c ≠ 0 := by simpa [binary_entry u] using u
  have back := exchange_le nz
  rw [binary_twice u] at back
  rintro _ ⟨y,hy,rfl⟩
  have good := (mem_copies_equiv _).mp (back hy)
  exact good

theorem Pivots.minor {T : Matrix I J (ZMod 2)} (h : Pivots B T) :
    HasMinor (graph B) (graph T) := by
  induction h with
  | base => exact Minor.refl.has
  | step _ u ih => exact ih.trans (pivot_minor u)

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
