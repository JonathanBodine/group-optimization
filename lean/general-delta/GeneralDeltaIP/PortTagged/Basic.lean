import GeneralDeltaChallenges.PortTagged
import GeneralDeltaIP.Replication.Read

/-! # Private spaces of codimension at most two, even after taking copies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open Replication

theorem taggedRank : TaggedRank := by
  rintro E _ U V ⟨W,h⟩
  refine ⟨fun z hz ↦ (h.all z).mpr ⟨0,(h.fiber z).mp hz⟩,?_⟩
  choose t mem using fun x : V ↦ (h.all x.val).mp x.property
  let mark : V → Fin 2 → Bin := fun x i ↦ t x i.castSucc
  have same (x y : V) (eq : mark x = mark y) : x.val - y.val ∈ U := by
    have a : t x 0 = t y 0 := congrFun eq 0
    have b : t x 1 = t y 1 := congrFun eq 1
    have c (z) : t z 2 = t z 0 + t z 1 := h.sum _ (mem z)
    apply (h.fiber _).mpr
    convert W.sub_mem (mem x) (mem y) using 1
    funext i
    cases i with
    | inl => rfl
    | inr i =>
      change (0 : Bin) = t x i - t y i
      fin_cases i <;> simp [c,a,b]
  let base := invFun mark
  have eq (x) : mark x = mark (base (mark x)) := (invFun_eq ⟨x,rfl⟩).symm
  let pack : V → U × (Fin 2 → Bin) := fun x ↦
    (⟨x.val - (base (mark x)).val,same _ _ (eq x)⟩,mark x)
  have inj : Injective pack := by
    intro x y e
    have a : mark x = mark y := congrArg Prod.snd e
    have b : x.val - (base (mark x)).val = y.val - (base (mark y)).val :=
      congrArg Subtype.val (congrArg Prod.fst e)
    rw [a] at b
    exact Subtype.ext (sub_left_inj.mp b)
  have card := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := Bin) (V := ↥U),
    Module.card_eq_pow_finrank (K := Bin) (V := ↥V),
    ← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < Fintype.card Bin)] at card
  exact card

theorem taggedCopies : TaggedCopies := by
  rintro E F _ _ U V d ⟨W,h⟩
  let k : F ⊕ Fin 3 → E ⊕ Fin 3 := Sum.map d id
  refine ⟨copies W k,Replication.regular _ h.reg,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact h.sum _ hw
  · intro x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht⟩ := (h.all z).mp hz
      exact ⟨t,_,ht,by funext j; cases j <;> rfl⟩
    rintro ⟨t,w,hw,eq⟩
    have full : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext j; cases j <;> rfl
    exact ⟨_,(h.all _).mpr ⟨_,full.symm ▸ hw⟩,funext fun j ↦ congrFun eq (.inl j)⟩
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(h.fiber z).mp hz,by funext j; cases j <;> rfl⟩
  rintro ⟨w,hw,eq⟩
  have full : Sum.elim (w ∘ Sum.inl) (0 : Triple) = w := by
    funext j
    cases j with
    | inl => rfl
    | inr i => exact (congrFun eq (.inr i)).symm
  exact ⟨_,(h.fiber _).mpr (full.symm ▸ hw),funext fun j ↦ congrFun eq (.inl j)⟩

end GroupOptimization.GeneralDeltaIP.PortChart
