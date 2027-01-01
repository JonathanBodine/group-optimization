import GeneralDeltaIP.Paper3.WeightedRecords

/-! # Uniform representatives of the weighted panel records -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Panel

variable {X X' Y : Type} {t : ℕ}

abbrev Label (t : ℕ) :=
  Set (ℚ × Set (Fin t → ℚ)) × (∀ b : Fin (4 * t + 1), Set (Datum t b.val))

def label (P : Panel X t) : Label t := (weighted P, P.profile.2)

theorem profile_of_label {P : Panel X t} {P' : Panel X' t} (h : label P = label P') :
    P.profile = P'.profile := by
  unfold label at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  refine Prod.ext ?_ hb
  change Schur.records P.A P.B = Schur.records P'.A P'.B
  rw [untag, untag, ha]

theorem label_finite (D t : ℕ) :
    {z : Label t | ∃ (X : Type) (P : Panel X t), recorded P D ∧ label P = z}.Finite := by
  have hf := Set.Finite.pi (fun b : Fin (4 * t + 1) ↦ (datum_finite t b.val).powerset)
  refine ((weighted_finite D t).prod hf).subset ?_
  rintro _ ⟨X, P, hP, rfl⟩
  exact ⟨⟨X, P, hP, rfl⟩, fun _ _ _ hd ↦ ⟨X, P, hd⟩⟩

/-- Both the projection and the section are required to be regular in the
set of representatives. No bound on the private rational cap is imposed. -/
def admissible (D : ℕ) (P : Panel X t) : Prop :=
  recorded P D ∧ Regular P.side.space ∧ Regular P.side.privateSpace

theorem representatives_at (D t : ℕ) :
    ∃ n : ℕ, ∀ {X : Type} [Fintype X] (P : Panel X t), admissible D P →
      ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t),
        admissible D P' ∧ label P' = label P ∧ Nat.card X' ≤ n := by
  let sizes (z : Label t) : Set ℕ :=
    {n | ∃ (X : Type) (_ : Fintype X) (P : Panel X t),
      admissible D P ∧ label P = z ∧ Nat.card X = n}
  obtain ⟨n, hn⟩ := ((label_finite D t).image (fun z ↦ sInf (sizes z))).bddAbove
  refine ⟨n, ?_⟩
  intro X inst P hp
  have hs : (sizes (label P)).Nonempty := ⟨_, X, inst, P, hp, rfl, rfl⟩
  obtain ⟨Y, i, Q, hq, he, hsz⟩ := Nat.sInf_mem hs
  exact ⟨Y, i, Q, hq, he, hsz.trans_le (hn ⟨_, ⟨X, P, hp.1, rfl⟩, rfl⟩)⟩

theorem representative_size (D b : ℕ) :
    ∃ n : ℕ, ∀ t, t ≤ b → ∀ {X : Type} [Fintype X] (P : Panel X t), admissible D P →
      ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t),
        admissible D P' ∧ label P' = label P ∧ Nat.card X' ≤ n := by
  choose n hn using representatives_at D
  refine ⟨(Finset.range (b+1)).sup n, ?_⟩
  intro t ht X _ P hp
  obtain ⟨Y, i, Q, hq, he, hsz⟩ := hn t P hp
  exact ⟨Y, i, Q, hq, he, hsz.trans (Finset.le_sup (f := n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
