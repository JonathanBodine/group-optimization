import GeneralDeltaIP.SignedModel.Results
import GeneralDeltaIP.ThinLift.Transfer

/-! # Matching pinned lifted coordinates to the original labels -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Gain GroupConstrainedIP Finset

variable {n e s : ℕ} {A : Matrix (Fin s) (Fin n) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {J : Finset (Fin n)}

private theorem pins_int
    (eq : ∀ y : Fin n → ℝ, realMatrix E *ᵥ y = 0 ↔ realMatrix A *ᵥ y = 0 ∧ ∀ j ∈ J, y j = 0)
    (y : Fin n → ℤ) :
    E *ᵥ y = 0 ↔ A *ᵥ y = 0 ∧ ∀ j ∈ J, y j = 0 := by
  have h := eq (realGain y)
  rw [real_image,real_image] at h
  simpa [realGain,funext_iff] using h

theorem extension_of_systems (joint : JointSystem)
    (pins : FaithfulPins) (system : PinSystem) : SignedExtension := by
  intro N h b k T S model
  let ρ := Fintype.equivFin (Coordinates N k)
  let n := Fintype.card (Coordinates N k)
  let π := ρ ∘ (Sum.inl : Fin N → Coordinates N k)
  obtain ⟨s,A,tu,integer,real⟩ := joint S model.valid ρ
  obtain ⟨J,virt,keep,faith⟩ := pins A π
  obtain ⟨e,E,tuE,full,read⟩ := system A tu J
  let K := J.map ρ.symm.toEmbedding
  have mem (i) : i ∈ K ↔ ρ i ∈ J := by
    simp [K]
  have tags {R : Type} [Zero R] (x : Fin n → R) :
      (∀ i ∈ K, x (ρ i) = 0) ↔ ∀ j ∈ J, x j = 0 := by
    constructor
    · intro h j hj
      simpa using h (ρ.symm j) ((mem _).mpr (by simpa))
    exact fun h i hi ↦ h _ ((mem i).mp hi)
  refine ⟨n,e,E,ρ,K,?_,fun i hi ↦ virt i ((mem _).mp hi),?_,?_⟩
  · refine ⟨tuE,full,ρ.injective.comp Sum.inl_injective,?_,?_,?_⟩
    · intro x hx
      exact (model.real_image _).mpr ⟨x ∘ ρ,(real x).mp ((read x).mp hx).1,rfl⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (model.real_image _).mp hy
      have eq : (x ∘ ρ.symm) ∘ ρ = x := by ext; simp
      obtain ⟨z,ker,same,hz⟩ := keep (x ∘ ρ.symm) ((real _).mpr (eq.symm ▸ hx))
      refine ⟨z,(read z).mpr ⟨ker,hz⟩,same.trans ?_⟩
      exact congrArg (fun y ↦ y ∘ Sum.inl) eq
    intro x hx hz
    obtain ⟨ker,pin⟩ := (read x).mp hx
    exact faith x ker hz pin
  · intro x
    rw [pins_int read,integer,tags]
  intro x
  rw [read,real,tags]

end GroupOptimization.GeneralDeltaIP.Packing
