import GeneralDeltaIP.DeviceNear.Basic

/-! # Products of small blocks and spaces at bounded distance from them -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Function Module
open scoped Classical

variable {E M : Type} {U : Space E} {b : ℕ}

theorem Product.split {C : Type} {t : E → C} (h : Clique.Independent U t) (c : C) :
    let S := t ⁻¹' {c}
    U = cutSum S (project U S) (project U Sᶜ) := by
  let S := t ⁻¹' {c}
  refine le_antisymm (fun x hx ↦ mem_cutSum.mpr
    ⟨mem_project.mpr ⟨x,hx,rfl⟩,mem_project.mpr ⟨x,hx,rfl⟩⟩) ?_
  intro x hx
  obtain ⟨left,right⟩ := mem_cutSum.mp hx
  obtain ⟨y,hy,ey⟩ := mem_project.mp left
  obtain ⟨z,hz,ez⟩ := mem_project.mp right
  have eq : x = S.indicator y + Sᶜ.indicator z := by
    funext i
    by_cases hi : i ∈ S
    · rw [Pi.add_apply,Set.indicator_of_mem hi,Set.indicator_of_notMem
        (show i ∉ Sᶜ from fun out ↦ out hi),add_zero]
      exact (congrFun ey ⟨i,hi⟩).symm
    rw [Pi.add_apply,Set.indicator_of_notMem hi,Set.indicator_of_mem
      (show i ∈ Sᶜ from hi),zero_add]
    exact (congrFun ez ⟨i,hi⟩).symm
  rw [eq]
  exact U.add_mem (h {c} y hy) (h {c}ᶜ z hz)

private theorem product_bound (n : ℕ) {E : Type} [Fintype E] (U : Space E)
    (h : Pieces U) (size : Fintype.card E ≤ n) : Regular U := by
  induction n generalizing E with
  | zero => exact Product.three U (by omega)
  | succ n ih =>
    by_cases few : Fintype.card E ≤ 3
    · exact Product.three U few
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by omega)
    obtain ⟨C,inst,t,ind,small⟩ := h
    let S := t ⁻¹' {t e}
    have card : Fintype.card S ≤ 3 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact small _
    have pos := (Set.ncard_pos S.toFinite).mpr ⟨e,rfl⟩
    have loss : Fintype.card ↥(Sᶜ) ≤ n := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_compl,Nat.card_eq_fintype_card]
      omega
    have all : Pieces U := ⟨C,inst,t,ind,small⟩
    have right := ih (project U Sᶜ) (all.project Sᶜ) loss
    rw [Product.split ind (t e)]
    exact (Product.three (project U S) card).cutSum right

variable [Fintype E]

theorem Pieces.regular (h : Pieces U) : Regular U :=
  product_bound (Fintype.card E) U h le_rfl

theorem smallProduct : SmallProduct := fun _ h ↦ h.regular

theorem Near.distance (h : Near U b) : regularDistance U ≤ b := by
  obtain ⟨R,p,le⟩ := h
  exact (p.regular.bound U).trans le

theorem Near.dual (h : Near U b) : Near (Binary.dual U) b := by
  obtain ⟨R,p,le⟩ := h
  exact ⟨_,p.dual,(distance_dual U R).trans_le le⟩

theorem Near.copies [Fintype M] (h : Near U b) {l : M → E} (inj : Injective l) :
    Near (Replication.copies U l) b := by
  obtain ⟨R,p,le⟩ := h
  exact ⟨_,p.copies inj,(distance_map_le U R (Replication.read (ZMod 2) l)).trans le⟩

theorem Near.project (h : Near U b) (S : Set E) : Near (Binary.project U S) b :=
  h.copies (l := (Subtype.val : S → E)) Subtype.val_injective

theorem nearLaws : NearLaws := by
  intro E _ U b h
  exact ⟨h.distance,h.dual,h.project,fun _ inj ↦ h.copies inj⟩

end GroupOptimization.GeneralDeltaIP.Device
