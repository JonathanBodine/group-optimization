import GeneralDeltaIP.AstraWalks.Obstruction
import GeneralDeltaIP.AstraWalks.Reachable

/-! # Computing the directed and undirected covers -/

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

theorem raw (d : SP E (fun i ↦ (J i).data))
    (a : SP E (fun i ↦ (states (J i).n).key (s i))) :
    SP E (fun i ↦ stateCode (s i)) := by
  obtain ⟨x,b⟩ := nodeParts d.fst a
  exact x.both ((b.eqFin (side true)).congr fun i ↦ by
    simp [Numbering.binary.e.symm.injective.eq_iff])

theorem reverseKey {n : Ω → ℕ} {x : ∀ i, State (Fin (n i))}
    (a : SP E (fun i ↦ stateCode (x i))) : SP E (fun i ↦ stateCode (mate (x i))) :=
  a.fst.both a.snd.not

theorem stateEq {n : Ω → ℕ} {x y : ∀ i, State (Fin (n i))}
    (a : SP E (fun i ↦ stateCode (x i))) (b : SP E (fun i ↦ stateCode (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) :=
  ((a.fst.eqFin b.fst).conj (equiv a.snd.holds b.snd.holds)).iff fun _ ↦ by
    rw [Prod.ext_iff]; exact and_congr_right fun _ ↦ Bool.eq_iff_iff.symm

theorem goCode (d : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (S i)))
    (a : SP E (fun i ↦ stateCode (s i))) (b : SP E (fun i ↦ stateCode (t i))) :
    SP E (fun i ↦ .bit (decide (cover (J i).graph (S i) (s i) (t i)))) := by
  refine (u.len.any (R := fun i e ↦ e ∈ S i ∧ ((J i).graph e).Goes (s i) (t i)) ?_).iff
    fun _ ↦ Iff.rfl
  intro D l j
  have e := (d.snd.pull l).get (i := fun i ↦ i.2) j
  have x := (stateEq (a.pull l) e.fst).conj (stateEq (b.pull l) e.snd)
  have y := (stateEq (a.pull l) (reverseKey e.snd)).conj (stateEq (b.pull l) (reverseKey e.fst))
  exact (((u.pull l).mem j).conj (x.disj y)).iff fun _ ↦ Iff.rfl

theorem bothCovers (d : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ encode (states (J i).n) (cover (J i).graph (S i))) ∧
    SP E (fun i ↦ encode (states (J i).n) (und (J i).graph (S i))) := by
  have n := statesCount d.fst
  constructor <;>
    refine n.vec fun D l j ↦ (n.pull l).vec fun H r k ↦ ?_ <;>
    have x := (raw (d.pull l) (atKey (E := D) (fun i ↦ states (J i.1).n) j)).pull r <;>
    have y := raw (d.pull (r.trans l)) (atKey (E := H) (fun i ↦ states (J i.1.1).n) k)
  · exact (goCode (d.pull (r.trans l)) (u.pull (r.trans l)) x y).iff fun _ ↦ Iff.rfl
  exact ((goCode (d.pull (r.trans l)) (u.pull (r.trans l)) x y).disj
    (goCode (d.pull (r.trans l)) (u.pull (r.trans l)) y x)).iff fun _ ↦ Iff.rfl

def switch (F : Fin m → Dart (Fin n)) (B : Finset (Fin m)) :=
  signOf F B (serial (states n))

theorem switch_ok {B : Finset (Fin m)} {σ : Fin n → Bool} (h : Direct F σ B) :
    Direct F (switch F B) B :=
  sign_direct (k := serial (states n)) (Fin.val_injective.comp (states n).e.symm.injective) h

def signs {n} (σ : Fin n → Bool) := Value.vec n fun v ↦ .bit (σ v)

theorem switchCode (d : SP E (fun i ↦ (J i).data)) (u : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ signs (switch (J i).graph (S i))) := by
  refine d.fst.vec fun D l j ↦ ?_
  exact (cmp ((bothCovers d u).2.pull l) (nodeKey j false) (nodeKey j true)).iff fun _ ↦ Iff.rfl

end Code
end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

