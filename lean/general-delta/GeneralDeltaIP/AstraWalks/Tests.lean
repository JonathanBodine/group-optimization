import GeneralDeltaIP.AstraWalks.CoverCode
import GeneralDeltaIP.AstraWalks.Balance

/-! # Testing switchability and acyclicity with polynomial bit programs -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


namespace Code

open GroupSFM GroupSFM.Machine Stable

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}

open WalkLP

variable {s t : ∀ i, State (Fin (J i).n)} {S : ∀ i, Finset (Fin (J i).m)}

theorem acyclicCode (d : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (acyclic (J i).graph (S i)))) := by
  let R i := cover (J i).graph (S i)
  let L i := states (J i).n
  let P i x y := R i ((L i).e x) ((L i).e y) → ¬ ReflTransGen (R i) ((L i).e y) ((L i).e x)
  have h := (bothCovers d u).1
  have n := statesCount d.fst
  refine (n.all (R := fun i x ↦ ∀ y, P i x y) ?_).iff fun i ↦ ?_
  · intro D l j
    refine ((n.pull l).all (R := fun i k ↦ P i.1 i.2 k) ?_).iff fun _ ↦ Iff.rfl
    intro H r k
    have edge := (((h.pull l).get (i := fun i ↦ i.2) j).pull r).get (i := fun i ↦ i.2) k
    have path := reach (h.pull (r.trans l)) (atKey (E := H) (fun i ↦ L i.1.1) k)
      ((atKey (E := D) (fun i ↦ L i.1) j).pull r)
    exact (edge.imp path.neg).iff fun _ ↦ Iff.rfl
  constructor
  · intro p x y
    obtain ⟨j,rfl⟩ := (L i).e.surjective x
    obtain ⟨k,rfl⟩ := (L i).e.surjective y
    exact p j k
  exact fun p _ _ ↦ p _ _

theorem switchable (d : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (∃ σ, Direct (J i).graph σ (S i)))) := by
  let σ i := switch (J i).graph (S i)
  have b := switchCode d u
  refine (u.len.all (R := fun i j ↦ j ∈ S i →
    recolor (σ i) ((J i).graph j).tail = recolor (σ i) ((J i).graph j).head) ?_).iff fun i ↦ ?_
  · intro D l j
    have e := (d.snd.pull l).get (i := fun i ↦ i.2) j
    have x := Balance.Code.xorBit e.fst.snd ((b.pull l).get e.fst.fst)
    have y := Balance.Code.xorBit e.snd.snd ((b.pull l).get e.snd.fst)
    exact (((u.pull l).mem j).imp (equiv x.holds y.holds)).iff fun _ ↦
      imp_congr_right fun _ ↦ Bool.eq_iff_iff.symm
  exact ⟨fun h ↦ ⟨_,h⟩,fun ⟨_,h⟩ ↦ switch_ok h⟩

theorem goodCode (d : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (Good (J i).graph (S i)))) :=
  ((switchable d u).conj (acyclicCode d u)).iff fun _ ↦ Iff.rfl

end Code
end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

