import GeneralDeltaChallenges.AstraDiskSphere
import Schoenflies.ArcComplementPrep

/-! # A plane chart of an open connected set, including neighborhoods of infinity -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Schoenflies.Plane
open scoped OnePoint Classical

variable {O : Set Sphere}

def finitePart (O : Set Sphere) := (OnePoint.some : Plane → Sphere) ⁻¹' O

lemma finitePart_open (h : IsOpen O) : IsOpen (finitePart O) :=
  h.preimage OnePoint.continuous_coe

lemma pole_patch (h : IsOpen O) :
    ∃ N : Set Sphere, IsOpen N ∧ (∞ ∈ O → ∞ ∈ N) ∧ finitePart N ⊆ finitePart O ∧
      IsPreconnected (finitePart N) := by
  by_cases mem : ∞ ∈ O
  · have eq : Oᶜ = OnePoint.some '' (finitePart O)ᶜ := by
      ext z
      induction z using OnePoint.rec with
      | infty => exact iff_of_false (fun h ↦ h mem) OnePoint.infty_notMem_image_coe
      | coe x => rw [OnePoint.coe_injective.mem_set_image]; rfl
    have compact := (OnePoint.isClosed_image_coe.mp (eq ▸ h.isClosed_compl)).2
    obtain ⟨r,_,sub⟩ := exists_closedSquare_of_isBounded compact.isBounded
    let K := closedSquare 0 r
    have ck : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closedSquare _ _,isBounded_closedSquare _ _⟩
    refine ⟨(OnePoint.some '' K)ᶜ,
      (OnePoint.isClosed_image_coe.mpr ⟨ck.isClosed,ck⟩).isOpen_compl,
      fun _ ↦ OnePoint.infty_notMem_image_coe,?_⟩
    have pull : finitePart (OnePoint.some '' K)ᶜ = Kᶜ := by
      ext x
      change (x : Sphere) ∉ OnePoint.some '' K ↔ _
      rw [OnePoint.coe_injective.mem_set_image]
      rfl
    rw [pull]
    exact ⟨fun x hx ↦ by_contra fun hn ↦ hx (sub hn),(isConnected_compl_closedSquare _ _).2⟩
  exact ⟨∅,isOpen_empty,fun h ↦ False.elim (mem h),empty_subset _,isPreconnected_empty⟩

lemma finitePart_connected (ho : IsOpen O) (hc : IsPreconnected O) :
    IsPreconnected (finitePart O) := by
  intro U V hu hv sub hU hV
  obtain ⟨N,hn,pole,inside,con⟩ := pole_patch ho
  have step (A B : Set Plane) (ha : IsOpen A) (hb : IsOpen B)
      (cover : finitePart O ⊆ A ∪ B) (ma : (finitePart O ∩ A).Nonempty)
      (mb : (finitePart O ∩ B).Nonempty) (avoid : ¬ (finitePart N ∩ B).Nonempty) :
      (finitePart O ∩ (A ∩ B)).Nonempty := by
    obtain ⟨a,ao,aa⟩ := ma
    obtain ⟨b,bo,bb⟩ := mb
    have union : O ⊆ (OnePoint.some '' A ∪ N) ∪ OnePoint.some '' B := by
      intro z hz
      induction z using OnePoint.rec with
      | infty => exact .inl (.inr (pole hz))
      | coe x =>
        rcases cover (show x ∈ finitePart O from hz) with h|h
        · exact .inl (.inl ⟨_,h,rfl⟩)
        exact .inr ⟨_,h,rfl⟩
    obtain ⟨_,h1,h2,⟨z,hz,rfl⟩⟩ := hc _ _ ((OnePoint.isOpen_image_coe.mpr ha).union hn)
      (OnePoint.isOpen_image_coe.mpr hb) union ⟨_,ao,Or.inl ⟨_,aa,rfl⟩⟩ ⟨_,bo,b,bb,rfl⟩
    exact ⟨z,h1,OnePoint.coe_injective.mem_set_image.mp
      (h2.resolve_right fun h ↦ avoid ⟨z,h,hz⟩),hz⟩
  by_cases a : (finitePart N ∩ U).Nonempty
  · by_cases b : (finitePart N ∩ V).Nonempty
    · obtain ⟨z,hz,h⟩ := con U V hu hv (inside.trans sub) a b
      exact ⟨z,inside hz,h⟩
    exact step _ _ hu hv sub hU hV b
  rw [inter_comm U V]
  exact step _ _ hv hu (by rw [union_comm]; exact sub) hV hU a

end GroupOptimization.GeneralDeltaIP.Astra.Disk
