import GeneralDeltaIP.FactorTable.Product
import TrimodularIP.SearchCode.Binary

/-! # Building the augmented group for constrained pricing

The gain rank and modulus have fixed upper bounds. The original
group order, the number of columns, and all entries of the gain
matrix and target may vary without a fixed bound.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

namespace FactorTable

def extend (J : Task) (hp : 0 < J.S) : Labelling.{0} J.n :=
  adjoin J.L (basis J.r J.S hp) J.W J.t

theorem correct (J : Task) (hp : 0 < J.S) : J.Extends (extend J hp) := by
  refine ⟨rfl,fun x ↦ ?_⟩
  have labels : (extend J hp).γ = augmentedLabel J.S J.W J.L.γ := by
    funext j
    change (J.L.γ j,IP.evaluate (basis J.r J.S hp).γ (J.W.col j)) = _
    rw [evaluate]
    rfl
  have target : (extend J hp).r = augmentedTarget J.S J.t J.L.r := by
    change (J.L.r,IP.evaluate (basis J.r J.S hp).γ J.t) = _
    rw [evaluate]
    rfl
  rw [labels,target]
  exact Iff.rfl

theorem program {Ω : Type*} {E : Env Ω} {J : Ω → Task}
    (R U : ℕ) (hr : ∀ i, (J i).r ≤ R) (hp : ∀ i, 0 < (J i).S) (hu : ∀ i, (J i).S ≤ U)
    (arg : Act E (fun i ↦ (J i).data)) :
    Act E (fun i ↦ (extend (J i) (hp i)).input) := by
  refine computeAct arg.fst arg fun _ hs a ↦ ?_
  have right := basisCode R U hr hp hu a.snd.fst.snd.len a.snd.snd.fst
  exact adjoinCode hs a.snd.snd.snd.fst right a.snd.fst.fst a.snd.fst.snd

end FactorTable

theorem factorTable : FactorTable := by
  intro R U
  let X := {J : Task // J.r ≤ R ∧ 0 < J.S ∧ J.S ≤ U}
  let src := fun i : X ↦ i.val.data
  have arg : Binary src src := Act.arg _ rfl
  have code := FactorTable.program (J := fun i : X ↦ i.val) R U
    (fun i ↦ i.property.1) (fun i ↦ i.property.2.1) (fun i ↦ i.property.2.2) arg
  obtain ⟨q,d,e,run⟩ := Binary.finish code
  refine ⟨q,d,e,fun J hr hp hu ↦ ?_⟩
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run ⟨J,hr,hp,hu⟩
  exact ⟨t,v,he,hn,ht,hb,FactorTable.extend J hp,hv,FactorTable.correct J hp⟩

end GroupOptimization.GeneralDeltaIP.Gain
