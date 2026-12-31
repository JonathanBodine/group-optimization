import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.EnvelopeBasis.Results
import GeneralDeltaIP.EnvelopeCollapse.Results
import GeneralDeltaIP.EnvelopeCount.Results
import GeneralDeltaIP.EnvelopeFive.Results
import GeneralDeltaIP.EnvelopeOutside.Results

/-! # Increasing the input space by at most b dimensions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

theorem lightBound : LightBound := lightBound_of outside

theorem badBound : BadBound := badBound_of lightBound

theorem into_sup (A : Matrix (Fin r) (Fin n) (ZMod 2)) {x : Fin n → ZMod 2}
    (h : delta A x ∈ Q) : x ∈ space A ⊔ Q := by
  have recon : takeKeys A x ᵥ* basis A ∈ space A := by
    rw [← (basisResult A).1,mem_space_iff]
    exact ⟨_,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,recon,_,h,by change _ + (x - takeKeys A x ᵥ* basis A) = _; abel⟩

theorem learnedSpace : LearnedSpace := by
  intro r n m b A a c W cost
  let S := bad A a c (learned A W)
  let U := space A ⊔ learned A W
  have few : S.card ≤ 12 * 2^b := badBound A a c cost
  have keep (v) (hv : v ∉ S) : diff (ZMod 2) a c (point v) ∈ U := by
    apply into_sup
    simpa only [S,bad,mem_filter,mem_univ,true_and,not_not] using hv
  obtain ⟨_,sub,loss⟩ := collapse a c S U keep
  refine ⟨_,⟨_,_,_,rfl⟩,sub,?_⟩
  have le : learned A W ≤ miss A W := Submodule.span_le.mpr fun _ h ↦ h.1
  have inc : U ≤ space A ⊔ W :=
    sup_le le_sup_left (le.trans (errorSpace A W).2.1)
  have rank := Submodule.finrank_mono inc
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space A) W
  have gap : finrank (ZMod 2) ↥(space A ⊔ W) ≤ finrank (ZMod 2) W + b := by
    unfold Binary.codimSum Binary.deficit at cost
    omega
  exact rank.trans (gap.trans (by unfold W; omega))

theorem enlarge_space (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin b) (Fin n) (ZMod 2)) : space (enlarge A B) = space A ⊔ space B := by
  have eq : Set.range (enlarge A B).row = Set.range A.row ∪ Set.range B.row := by
    change Set.range (Fin.append A.row B.row) = _
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd b,Fin.append_left ..⟩
    exact ⟨j.natAdd r,Fin.append_right ..⟩
  rw [space,eq,Submodule.span_union]
  rfl

theorem enlarge_bound (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin b) (Fin n) (ZMod 2)) :
    space A ≤ space (enlarge A B) ∧ Binary.codimSum (space A) (space (enlarge A B)) ≤ b := by
  rw [enlarge_space]
  refine ⟨le_sup_left,?_⟩
  rw [Binary.codimSum_of_le le_sup_left]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space A) (space B)
  have bound : finrank (ZMod 2) (space B) ≤ b := by
    rw [rank_space]
    simpa using rank_le_card_height B
  omega

theorem extension : Extension := by
  rintro r n b A ⟨_,⟨m,a,c,rfl⟩,cost⟩
  obtain ⟨B,hg,eq⟩ := learnedBasis A _ cost
  refine ⟨B,hg,?_⟩
  rw [enlarge_space,eq]
  exact learnedSpace A a c cost

end GroupOptimization.GeneralDeltaIP.Envelope
