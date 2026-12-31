import GeneralDeltaChallenges.WiringKit

/-! # Routing arbitrary injections by consecutive interchanges -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Function Finset
open scoped Classical

variable {n k m : ℕ} {U : Kit n} {I : Type}

private theorem via {p q r : I → Fin n} (a : sends U p q) (b : sends U q r) :
    sends U p r := by
  apply U.weak (U.chain a b)
  rintro _ _ ⟨_, h, g⟩ i
  exact (g i).trans (h i)

private theorem reindex {p q : I → Fin n} (h : sends U p q) {J : Type} (f : J → I) :
    sends U (p ∘ f) (q ∘ f) :=
  U.weak h (fun _ _ eq j ↦ eq (f j))

private theorem compose {p : Fin m → Fin n} {σ τ : Equiv.Perm (Fin m)}
    (a : sends U p (p ∘ σ)) (b : sends U p (p ∘ τ)) :
    sends U p (p ∘ (τ * σ : Equiv.Perm (Fin m))) :=
  via a (reindex b σ)

private theorem conjugate (i j l : Fin m) (ij : i < j) (jl : j < l) :
    Equiv.swap i l = Equiv.swap i j * (Equiv.swap j l * Equiv.swap i j) := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem interchange (relocate : Relocate) (allowed : swaps U k)
    (size : m ≤ k) (p : Fin m → Fin n) (hp : StrictMono p)
    (i j : Fin m) (lt : i < j) : sends U p (p ∘ Equiv.swap i j) := by
  have next (u v : Fin m) (adj : u.val + 1 = v.val) :
      sends U p (p ∘ Equiv.swap u v) := by
    obtain ⟨q, hq, swap⟩ := allowed m size u v adj
    exact via (via (relocate U p q hp hq) swap)
      (reindex (relocate U q p hq hp) (Equiv.swap u v))
  by_cases adj : i.val + 1 = j.val
  · exact next i j adj
  let l : Fin m := ⟨i.val+1, by omega⟩
  have il : i < l := by simp [l, Fin.lt_def]
  have lj : l < j := by simp only [l, Fin.lt_def]; omega
  have first := next i l rfl
  have rest := interchange relocate allowed size p hp l j lj
  rw [conjugate i l j il lj]
  exact compose (compose first rest) first
termination_by j.val - i.val
decreasing_by omega

private theorem sortInjection [Fintype I] (p : I → Fin n) (inj : Injective p) :
    ∃ (q : Fin (Fintype.card I) → Fin n) (e : I ≃ Fin (Fintype.card I)),
      StrictMono q ∧ p = q ∘ e := by
  let s := univ.image p
  have size : s.card = Fintype.card I := (card_image_of_injective _ inj).trans card_univ
  let q := s.orderEmbOfFin size
  have range (i : I) : ∃ j, q j = p i := by
    change p i ∈ Set.range (s.orderEmbOfFin size)
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem _ (mem_univ i)
  choose f hf using range
  have fi : Injective f := fun i j eq ↦ inj ((hf i).symm.trans ((congrArg q eq).trans (hf j)))
  have bij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, by simp⟩
  exact ⟨q, Equiv.ofBijective f bij, q.strictMono, funext fun i ↦ (hf i).symm⟩

theorem permuteOf (relocate : Relocate) : Permute := by
  intro n k U allowed I _ size p q ip iq
  obtain ⟨a, e, ha, rfl⟩ := sortInjection p ip
  obtain ⟨b, f, hb, rfl⟩ := sortInjection q iq
  have perm (σ : Equiv.Perm (Fin (Fintype.card I))) : sends U b (b ∘ σ) := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact relocate U b b hb hb
    | swap_mul σ i j ne ih =>
      apply compose ih
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact interchange relocate allowed size b hb i j lt
      · rw [Equiv.swap_comm]
        exact interchange relocate allowed size b hb j i gt
  have result := reindex (via (relocate U a b ha hb) (perm (e.symm.trans f))) e
  have eq : (b ∘ (e.symm.trans f)) ∘ e = b ∘ f := by funext i; simp
  rwa [eq] at result

end GroupOptimization.GeneralDeltaIP.Wiring
