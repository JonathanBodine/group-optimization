import GeneralDeltaIP.Paper3.KpPin

/-! # Terminal tables on every physical basis inherit the clique correction -/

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

theorem fixed_eval {f g : Bits (Fin r)}
    (basis : TerminalBasis B t) (chartJ : chart (insideWords B) J)
    (eq : ∀ z ∈ fixedInterior B J, f ⬝ᵥ readTerm E t z = g ⬝ᵥ readTerm E t z) : f = g := by
  ext i
  obtain ⟨z,hz,hit⟩ := fixed_lift basis chartJ.1 (Pi.single i 1)
  simpa only [hit,dotProduct_single_one] using eq z hz

theorem charged_tables (pot : Potentials L B q) (sc : Scores B t p u)
    (flag : nonregularity L ≤ k) (chartJ : chart (insideWords B) J) :
    ∃ W : Space (Fin r), finrank (ZMod 2) W ≤ cliqueBound k ∧
      (∀ i ∈ J, ∀ w, release (insideWords B) J i w → ∃ v ∈ W, wt (p w - v) ≤ 2) ∧
      (∀ a i, ∃ v ∈ W, wt (u a + Pi.single i 1 - v) = 0 ∨
        wt (u a + Pi.single i 1 - v) = 2) := by
  obtain ⟨A,showing,resp⟩ := fixed_matrix pot sc.basis chartJ
  let q' := fun e : Edge r ↦ q ⟨(t e.val.1,t e.val.2),sc.basis.inj.ne e.property.ne⟩
  have form : IncidenceForm (center L Jᶜ) q' A := by
    refine ⟨showing,?_,?_⟩
    · intro e
      apply fixed_eval sc.basis chartJ
      intro z hz
      rw [dotProduct_comm,← resp z hz,add_dotProduct,
        single_dotProduct,single_dotProduct,one_mul,one_mul]
      exact pot.edges z hz.1 ⟨(t e.val.1,t e.val.2),sc.basis.inj.ne e.property.ne⟩
    intro e
    have one : Sum.elim (0 : Bits E) (1 : Bits T) ∈ fixedInterior B J :=
      ⟨pot.constant,LinearMap.mem_ker.mpr (map_zero (restrictCoords (ZMod 2) Jᶜ))⟩
    have eq := (resp _ one e).symm
    change (1 : Bits (Fin r)) ⬝ᵥ A.col e = 0 at eq
    simpa [dotProduct] using eq
  obtain ⟨W,bound,edits⟩ := corrected k ((center_flag L Jᶜ).trans flag) form
  have get (x : Bits (Fin r)) (e : E) (matchE : ∀ z ∈ fixedInterior B J,
      x ⬝ᵥ readTerm E t z = phys E T z e) :
      ∃ v ∈ W, wt (x - v) = 0 ∨ wt (x - v) = 2 := by
    have eq : x = A.col e := by
      apply fixed_eval sc.basis chartJ
      intro z hz
      rw [matchE _ hz,resp z hz,dotProduct_comm]
    obtain ⟨v,hv,y,hy,light⟩ := edits e
    exact ⟨v,hv,by rwa [eq,hy,add_sub_cancel_left]⟩
  refine ⟨W,bound,?_,?_⟩
  · intro i hi w hw
    obtain ⟨v,hv,wtv⟩ := get (p w) i (fun z hz ↦
      (sc.inside w hw.1 z hz.1).symm.trans (drop_off_chart hi (fixed_zero hz) hw.2))
    exact ⟨v,hv,by omega⟩
  intro a i
  by_cases eq : a = t i
  · have hu : u a = Pi.single i 1 := by
      apply fixed_eval sc.basis chartJ
      intro z hz
      rw [← sc.vertex _ _ hz.1,eq,single_dotProduct,one_mul]
      rfl
    refine ⟨0,W.zero_mem,Or.inl ?_⟩
    rw [hu,twice,sub_zero]
    simp [wt]
  refine get _ (q ⟨(a,t i),eq⟩) ?_
  intro z hz
  rw [add_dotProduct,← sc.vertex _ _ hz.1,single_dotProduct,one_mul]
  exact (pot.edges z hz.1 ⟨(a,t i),eq⟩).symm

theorem even_readings (pot : Potentials L B q) (sc : Scores B t p u) :
    ∀ w ∈ insideWords B, ∑ i, p w i = 0 := by
  intro w hw
  have eq := (sc.inside w hw _ pot.constant).symm
  change p w ⬝ᵥ (1 : Bits (Fin r)) = w ⬝ᵥ (0 : Bits E) at eq
  simpa [dotProduct] using eq


theorem table_estimate (pot : Potentials L B q) (sc : Scores B t p u)
    (flag : nonregularity L ≤ k) : tableCost (display (insideWords B) p) (cliqueBound k) := by
  intro D sub base
  let J := Sum.inl ⁻¹' D
  have right (x : Bits (E ⊕ Fin r)) := (displaySpec (insideWords B) p).2.2.2 x
  have place (w : Bits E) (hw : w ∈ insideWords B) :
      Sum.elim w (p w) ∈ display (insideWords B) p := (right _).mpr ⟨hw,rfl⟩
  have ch : chart (insideWords B) J := by
    constructor
    · intro w hw zero
      have eq : Sum.elim w (p w) = 0 := by
        apply base.1 _ (place w hw)
        intro i hi
        obtain ⟨j,rfl⟩ := sub hi
        exact zero j hi
      exact funext fun i ↦ congrFun eq (.inl i)
    intro y
    obtain ⟨x,hx,val⟩ := base.2 (Sum.elim y 0)
    exact ⟨_,((right x).mp hx).1,fun i hi ↦ val (.inl i) hi⟩
  obtain ⟨W,dim,edit,_⟩ := charged_tables pot sc flag ch
  refine ⟨W,dim,?_⟩
  intro i hi x hx
  obtain ⟨j,rfl⟩ := sub hi
  obtain ⟨hw,eq⟩ := (right x).mp hx.1
  rw [eq]
  refine edit j hi _ ⟨hw,fun e he ↦ ?_⟩
  by_cases h : e = j <;> simpa [phys,h] using hx.2 (.inl e) he

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
