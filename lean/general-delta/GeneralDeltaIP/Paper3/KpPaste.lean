import GeneralDeltaIP.Paper3.KpDual

/-! # The terminal repair and pasting step of Theorem 3.14 -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open PairRepair

variable {t : Fin r → T} {p : Bits E →ₗ[ZMod 2] Bits (Fin r)} {u : T → Bits (Fin r)}

open Terminal

variable {a c : Bits E → T ⊕ V}

open Pair.Presentation

/-- This two-sided repair depends on the flag number only. The exterior domain
and the shores of the old decomposition are kept. -/
def Paste (k h : ℕ) := ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V]
    (U L : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (B : Relations.Rel E T) (q : Arc T → E),
    Seam U I X a c B → Potentials L B q → nonregularity L ≤ k →
    2^cliqueBound k * 3 < finrank (ZMod 2) (B.map (marks E T)) →
    ∃ (M : Type) (_ : Fintype M) (Z W : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      4 ≤ Fintype.card M ∧ distance U W ≤ 2*h+7*cliqueBound k ∧
      dual W = (center Z Iᶜ ⊔ X) ⊓ LinearMap.ker f ∧ Pair.Mapping (center Z Iᶜ ⊔ X) f

theorem paste (k : ℕ) : ∃ h, Paste k h := by
  obtain ⟨h,repair⟩ := simultaneousRepair (cliqueBound k)
  refine ⟨h,?_⟩
  intro E T V _ _ _ U L I X a c B q seam pot flag many
  obtain ⟨r,t,rank,basis⟩ := sample_basis B
  rw [rank] at many
  obtain ⟨p,u,sc⟩ := scores basis
  obtain ⟨g,g',mapping,rankG,eval⟩ := exterior_repair pot sc flag many seam
  obtain ⟨Z,p',even,near,_,rankP,_,short⟩ := repair (insideWords B) p (even_readings pot sc)
    (.inr ((matrixTables ..).mp (table_estimate pot sc flag)))
  let R := terminal (Fin r) V
  let f := R.comp p
  let f' := R.comp p'
  let A := center (insideWords B) Iᶜ
  let D := center Z Iᶜ
  let m := combine I f' g'
  let W := dual ((D ⊔ X) ⊓ LinearMap.ker m)
  have side : Pair.Supported A I := fun _ hw ↦ (Pair.mem_onSet.mp hw).2
  have side' : Pair.Supported D I := fun _ hw ↦ (Pair.mem_onSet.mp hw).2
  have interior : Pair.Mapping D f' := by
    constructor
    · intro x _
      simp [f',R,terminal,Fintype.sum_sum_type,even]
    intro x hx
    have eq : support (f' x) = Sum.inl '' support (p' x) := by
      ext i
      cases i <;> simp [f',R,terminal]
    rw [Nat.card_coe_set_eq,eq,Set.ncard_image_of_injective _ Sum.inl_injective]
    exact short x (Generation.unpin hx)
  refine ⟨(Fin r ⊕ V) ⊕ Fin 4,inferInstance,Z,W,m,by simp,?_,dual_dual _,
    Pair.Presentation.mapping side' seam.exterior interior mapping⟩
  have rankF : finrank (ZMod 2) (A.map (f-f')) ≤ h := by
    have le : A.map (f-f') ≤ (LinearMap.range (p-p')).map R := by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,⟨x,rfl⟩,by simp [f,f']⟩
    exact ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)).trans rankP
  have dist : distance A D ≤ h := (distance_inf_le ..).trans near
  rw [← distance_dual,seam_dual sc seam g eval,show dual W = _ from dual_dual _]
  apply (join_cost A D side seam.exterior f f' g g').trans
  exact (Nat.add_le_add (Nat.add_le_add rankF rankG) dist).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
