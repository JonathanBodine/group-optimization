import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexDeviceCompressionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Binary (restrictCoords mem_sectionSpace sectionSpace_le_project)
open Shared.QuotientDevice (block_iff)
open Shared.Pair (onSet mem_onSet)
open Shared.Relations.Splitting (keep)

variable {p b α : ℕ} {A : Central p b α} (P : Pieces A)

private theorem apexDeviceCompression_aux_realizes : P.D.Realizes P.U P.bar := by
  constructor
  · intro y hy i
    obtain ⟨x,_,he⟩ := (P.image y).mp hy
    obtain ⟨_,z,_,hz⟩ := he.2 i
    exact ⟨z,hz⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,h⟩ := apexDeviceCompression_aux_expose P x hx
    refine ⟨y,(P.image y).mpr ⟨x,hx,h⟩,h.1,fun i ↦ ?_⟩
    obtain ⟨hm,z,hz,he⟩ := h.2 i
    exact ⟨z,((P.relation i).2 z _).mpr ⟨hm,hz⟩,he⟩
  rintro ⟨y,hy,free,rel⟩
  obtain ⟨u,hu,ex⟩ := (P.image y).mp hy
  have part (i : Fin P.D.count) : (deviceSet P.D i).indicator (x-u) ∈ P.U := by
    obtain ⟨z,hz,hj⟩ := rel i
    obtain ⟨hx,he⟩ := ((P.relation i).2 z _).mp hz
    obtain ⟨hv,w,hw,hk⟩ := ex.2 i
    have eq := apexDeviceCompression_aux_detect P i z w (fun j ↦ (hj j).symm.trans (hk j))
    let V := proj P.U (deviceSet P.D i)
    let W := sect P.U (deviceSet P.D i)
    have h : coset V W (⟨_,hx⟩ - ⟨_,hv⟩) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (he.trans (eq.trans hw.symm))
    exact (block_iff _ _ _).mp ((Submodule.Quotient.mk_eq_zero (W.comap V.subtype)).mp h)
  have sum : ∑ i, (deviceSet P.D i).indicator (x-u) = x-u := by
    funext e
    rw [Finset.sum_apply]
    cases h : P.D.tag e with
    | none =>
      have same : x e = u e := (free ⟨e,h⟩).symm.trans (ex.1 ⟨e,h⟩)
      simp [deviceSet,h,same]
    | some i =>
      rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem h _
      · intro j _ ne
        exact Set.indicator_of_notMem (show e ∉ deviceSet P.D j by simp [deviceSet,h,Ne.symm ne]) _
      · simp
  have hd : x-u ∈ P.U := sum ▸ P.U.sum_mem (fun i _ ↦ part i)
  exact (sub_add_cancel x u) ▸ P.U.add_mem hd hu

end

/-- Theorem 8.14, Claim 4 (The graph Γ₀ and device compression). Under the
standing assumptions through Step 7, V̄₀ is a loopless cut space and the
specified devices, leaving the elements outside the groups unchanged,
compress V̌' to V̄₀. -/
theorem apexDeviceCompression {p b α : ℕ} {A : Central p b α} (P : Pieces A) :
    (∃ (W : Type) (_ : Fintype W) (Γ₀ : PlaneWall.Graph W P.J),
      (∀ j, Γ₀ j false ≠ Γ₀ j true) ∧ P.bar = cut Γ₀) ∧
    P.D.Realizes P.U P.bar := by
  obtain ⟨W,fin,G,hG⟩ := P.graphic
  choose t ht using apexDeviceCompression_aux_test P
  let Γ : PlaneWall.Graph W P.J := G ∘ t
  have lift (x) (hx : x ∈ P.U) : ∃ a, ∀ j, PlaneWall.gradient Γ a j = x ⬝ᵥ (t j).val := by
    obtain ⟨a,ha⟩ := (hG (fun s ↦ x ⬝ᵥ s.val)).mpr ⟨x,hx,fun _ ↦ rfl⟩
    exact ⟨a,fun j ↦ congrFun ha (t j)⟩
  refine ⟨⟨W,fin,Γ,?_,?_⟩,apexDeviceCompression_aux_realizes P⟩
  · intro j eq
    obtain ⟨x,hx,hn⟩ := (ht j).1
    obtain ⟨a,ha⟩ := lift x hx
    apply hn
    rw [← ha]
    change a (Γ j true) - a (Γ j false) = 0
    rw [eq,sub_self]
  ext y
  rw [P.image]
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨a,ha⟩ := lift x hx
    exact ⟨a,funext fun j ↦ (ha j).trans ((ht j).2 x hx y hy).symm⟩
  rintro ⟨a,rfl⟩
  obtain ⟨x,hx,he⟩ := (hG (PlaneWall.gradient G a)).mp ⟨a,rfl⟩
  obtain ⟨y,hy⟩ := apexDeviceCompression_aux_expose P x hx
  have eq : PlaneWall.gradient Γ a = y :=
    funext fun j ↦ (he (t j)).trans ((ht j).2 x hx y hy).symm
  rw [eq]
  exact ⟨x,hx,hy⟩

end GroupOptimization.DeltaModularIP
end
