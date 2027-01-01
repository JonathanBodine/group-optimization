import GeneralDeltaIP.Paper6.ArityRefit
import GeneralDeltaIP.Paper6.ShrinkResults

/-! # Reconstructing the network in binary time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

section

variable {h m n v : ℕ} {B : Input h m n} (R : Profile B v)
    (f : Site m → Fin (v+1)) (U : ∀ j, Wing v (R.width j))

def assembled : Network m n v := ⟨f,R.width,R.label,U⟩

theorem sound (phase : Injective f ∧ R.Oriented f)
    (ok : ∀ j, Refit R j (U j)) : (assembled R f U).Valid B := by
  let A := assembled R f U
  have glued (x : Draw.Price v) (w : Fin n → ℚ) : A.realizes x w ↔ R.Realizes x w :=
    forall_congr' fun i ↦ (ok i).2 x (w ∘ R.label i)
  refine ⟨phase.1,R.partition,fun j ↦ (ok j).1,?_,?_⟩
  · intro q w
    rw [R.rows phase.2]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ (glued x w).symm
  intro x y w h hx hy
  exact R.unique phase.2 h ((glued x w).mp hx) ((glued y w).mp hy)

end

theorem highCode : HighCode := by
  intro Ω src h m n B data ready large
  have arg := bitData_iff.mp data
  obtain ⟨v,R,raw⟩ := construct (B := B) arg ready large
  have both : Binary src (fun i ↦ .pair (profile (R i).selected) (points (R i).siteMap)) :=
    Binary.map arg.fst.fst (raw.pair arg) fun _ x ↦
      phaseCode (R := R) x.fst x.snd.snd.len x.snd.fst.snd.fst
  obtain ⟨U,code,ok⟩ := family (R := fun i ↦ (R i).selected)
    arg.fst.fst arg.fst.snd.fst both.fst
  exact ⟨v,fun i ↦ assembled (R i).selected (R i).siteMap (U i),
    bitData_iff.mpr (both.fst.snd.snd.fst.pair (both.snd.pair code)),
    fun i ↦ sound _ _ _ (R i).phase (ok i)⟩

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
