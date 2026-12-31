import GeneralDeltaIP.FlowRestrict.Menus

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

open TrimodularIP.Margin GroupConstrainedIP Certificates
open Limit

theorem restrictPrice : RestrictPrice := by
  intro r G _ g e D
  refine ⟨2^bound g D,by positivity,?_⟩
  intro H _ sub Ω src J F U π σ T d a seed data live slots pot phase price demand target ok pos gain
  let := Fintype.ofEquiv _ e
  let u := (Fintype.equivFin H).symm
  let C (i) : Rule (J i) := ⟨F i,U i,π i,σ i,T i⟩
  have p (i) : Good r (C i) H := ⟨pos i,ok i,gain i⟩
  let b (i) := a i - correction (π i) (σ i) (d i)
  have first := bitData_iff.mp seed
  have input := bitData_iff.mp data
  have rule : Binary src (fun i ↦ (C i).data e) :=
    (bitData_iff.mp live).pair ((bitData_iff.mp slots).pair ((bitData_iff.mp pot).pair
      ((bitData_iff.mp phase).pair (bitData_iff.mp price))))
  have goal : Binary src (fun i ↦ .groupIndex e (b i)) :=
    Binary.integer first (rule.pair ((bitData_iff.mp target).pair (bitData_iff.mp demand)))
      fun _ hs h ↦ residualCode (C := C) (a := a) (d := d) hs h.fst h.snd.fst h.snd.snd
  have child : Binary src (fun i ↦ menus (menu e D (p i)) u) :=
    Binary.integer first (input.pair rule) fun _ hs h ↦ menusCode u D p hs h.fst h.snd
  obtain ⟨yes,y,out,hy⟩ := sub u (A := fun i ↦ (J i).A) (T := fun i ↦ menu e D (p i))
    (target := fun i ↦ lower H (b i)) (d := d) seed
    (bitData_iff.mpr (Binary.map first goal fun _ h ↦ groupMap e u (lower H) h))
    (bitData_iff.mpr input.fst.fst) (bitData_iff.mpr child) demand (fun i ↦ valid e D (p i))
  refine ⟨fun i ↦ yes i ∧ b i ∈ H,fun i ↦ restore e D (p i) (y i),bitData_iff.mpr ?_,
    fun i ↦ Limit.solve e D (p i) (a := a i) (hy i)⟩
  have code := bitData_iff.mp out
  have bit : Binary src (fun i ↦ .bit (decide (yes i ∧ b i ∈ H))) :=
    Binary.map first (code.fst.pair goal) fun _ h ↦ h.fst.conj (memberCode H h.snd)
  have word := Binary.map first ((input.pair rule).pair code.snd) fun _ h ↦
    restoreCode D p (y := y) h.fst.fst h.fst.snd h.snd
  exact (bit.pair word).congr fun i ↦ by
    unfold output Instance.keys
    congr 2
    exact decide_eq_decide.mpr Iff.rfl

end GroupOptimization.GeneralDeltaIP.Flow.Tables
