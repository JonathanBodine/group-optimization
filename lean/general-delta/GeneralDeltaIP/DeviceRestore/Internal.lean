import GeneralDeltaChallenges.DeviceJoin
import GeneralDeltaIP.DeviceTrack.Results
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.DeviceCell.Results
import GeneralDeltaIP.PairRefine.Results

/-! # Internally four-connected tests shared by devices and join cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem internal : Internal := by
  intro E C _ U t a b order cost small I _ V minor four
  obtain ⟨P,l,inj,off,rfl⟩ := (Grid.readMinor U V).mp minor.has
  have away : Disjoint P (Set.range l) := Set.disjoint_left.mpr (by
    rintro _ mem ⟨i,rfl⟩
    exact off i mem)
  by_cases few : ∀ c, ((t ∘ l) ⁻¹' {c}).ncard ≤ 3
  · exact le_max_of_le_right (small P l inj away four few)
  push Not at few
  obtain ⟨c,many⟩ := few
  obtain ⟨ord,dist⟩ := track U P l inj away (t ⁻¹' {c})
  have low := ord.trans (order c)
  have hi := (four.2 (l ⁻¹' (t ⁻¹' {c}))).2
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hi
  have tiny : (l ⁻¹' (t ⁻¹' {c}))ᶜ.ncard ≤ 3 :=
    Nat.le_of_not_gt (fun high ↦ (by decide : ¬ (3 : ℕ) ≤ 2)
      ((hi many high).trans low))
  exact le_max_of_le_left (dist.trans ((Nat.add_le_add (Nat.add_le_add (cost c) (order c))
    tiny).trans (by omega)))

theorem joinTest : JoinTest := by
  intro E _ U S a h localCost
  obtain ⟨C,M,_,_,t,Y,f,refines,rfl,cells⟩ := Pair.refineJoin U S h
  have bounds : InternalTest (Y ⊓ LinearMap.ker f) (max (a+5) 6) :=
    internal (Y ⊓ LinearMap.ker f) t a 6 (fun c ↦ cells.cutOrder_le c) (fun c ↦
    localCost _ (cells.cutOrder_le c) (by
      by_cases sub : t ⁻¹' {c} ⊆ S
      · exact .inl sub
      obtain ⟨i,hi,out⟩ := Set.not_subset.mp sub
      right
      intro j hj hit
      have same := refines i j ((show t i = c from hi).trans (show t j = c from hj).symm)
      simp [Pair.shore,out,hit] at same)) (cellTest t Y f cells)
  intro I _ V minor four
  exact (bounds V minor four).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Device
