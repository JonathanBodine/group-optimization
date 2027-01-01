import GeneralDeltaIP.AstraPacking.Central

/-! # Removing nonzero periods by quotienting and descending in total size -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}

def Small (n k : ℕ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] {N h : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
    ∀ (γ : (Fin N → ℤ) →+ G) (H : AddSubgroup G), ContainsGroups (spectrum T γ) H →
      Fintype.card G + (spectrum T γ).ncard ≤ n →
      Packed (fun x ↦ BinaryKernel T x ∧ γ x ∉ H) k

variable [Fintype G] {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {k : ℕ}

theorem period {S : Set G} {t : G} (ht : ∀ a ∈ S, a + t ∈ S) (a : G) (ha : a ∈ S)
    {x : G} (hx : x ∈ AddSubgroup.zmultiples t) : a + x ∈ S := by
  obtain ⟨m,rfl⟩ := hx
  change a + m • t ∈ S
  let g := (Fintype.card G : ℤ)
  have pos : 0 < g := by unfold g; positivity
  have eq : m • t = (m % g).toNat • t := by
    rw [← Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg (Int.emod_nonneg m pos.ne'),
      Int.emod_def,sub_smul,mul_comm g,mul_smul, show g • t = 0 by
        unfold g; rw [Nat.cast_smul_eq_nsmul,card_nsmul_eq_zero],smul_zero,sub_zero]
  rw [eq]
  generalize (m % g).toNat = i
  induction i with
  | zero => simpa
  | succ i ih => rw [succ_nsmul,← add_assoc]; exact ht _ ih

theorem smaller (ih : Small n k) (tu : T.IsTotallyUnimodular)
    (groups : ContainsGroups (spectrum T γ) H)
    (size : Fintype.card G + (spectrum T γ).ncard ≤ n+1)
    (bad : ¬ Rigid (spectrum T γ)) : Packed (fun x ↦ BinaryKernel T x ∧ γ x ∉ H) k := by
  unfold Rigid at bad
  push Not at bad
  obtain ⟨t,ht,nz⟩ := bad
  let K := AddSubgroup.zmultiples t
  let π := QuotientAddGroup.mk' K
  have surj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  let _ := Fintype.ofSurjective π surj
  have zero : 0 ∈ spectrum T γ := ⟨0,⟨mulVec_zero _,fun _ ↦ Or.inl rfl⟩,map_zero _⟩
  have sub : K ≤ H := groups K fun x hx ↦ by simpa using period ht _ zero hx
  have sat {x y} (e : π x = π y) : x - y ∈ K :=
    (QuotientAddGroup.eq_zero_iff _).mp (show π (x-y) = 0 by rw [map_sub,e,sub_self])
  have strict : Fintype.card (G ⧸ K) < Fintype.card G := by
    apply Fintype.card_lt_of_surjective_not_injective π surj
    intro inj
    apply nz
    apply inj
    rw [map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
  have img : spectrum T (π.comp γ) = π '' spectrum T γ := by
    rw [spectrum,spectrum,Set.image_image]; rfl
  have le : (spectrum T (π.comp γ)).ncard ≤ (spectrum T γ).ncard := by
    rw [img]; exact Set.ncard_image_le
  have holds : ContainsGroups (spectrum T (π.comp γ)) (H.map π) := by
    intro L hL
    have pre : L.comap π ≤ H := by
      apply groups
      intro x hx
      obtain ⟨u,hu,e⟩ := hL hx
      have p := period ht _ (show γ u ∈ spectrum T γ from ⟨u,hu,rfl⟩) (sat e.symm)
      simpa using p
    intro y hy
    obtain ⟨x,rfl⟩ := surj y
    exact ⟨x,pre hy,rfl⟩
  intro I _ x w ok nn load
  refine ih T tu (π.comp γ) (H.map π) holds (by omega) x w (fun i ↦ ⟨(ok i).1,?_⟩) nn load
  rintro ⟨a,ha,e⟩
  have h := sub (sat (show π (γ (x i)) = π a from e.symm))
  exact (ok i).2 (by simpa using H.add_mem h ha)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
