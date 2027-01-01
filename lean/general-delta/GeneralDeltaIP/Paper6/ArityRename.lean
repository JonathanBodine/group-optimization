import GeneralDeltaIP.Paper6.ArityNaming
import GeneralDeltaIP.TraceLocal.Relabel

/-! # Transport of both rounds to the named board -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication

namespace Rename
variable {E X : Type}
  {p q : X → X} {U : Rows X} {K : Set X}

def pull (e : E ≃ X) (p : X → X) (i : E) := e.symm (p (e i))

variable (e : E ≃ X)

theorem eq {i j : E} : pull e p i = pull e p j ↔ p (e i) = p (e j) :=
  e.symm.injective.eq_iff

theorem fibers (p : X → X) (i : E) :
    fiber (pull e p) i = e ⁻¹' fiber p (e i) := by
  ext j
  exact e.symm_apply_eq

theorem whole {D : Set E} (w : Whole (pull e p) D) : Whole p (e.symm ⁻¹' D) := by
  intro a b h
  exact w (show pull e p (e.symm a) = pull e p (e.symm b) by simp [pull,h])

theorem original (D : Set E) :
    cutOrder U (e.symm ⁻¹' D) = cutOrder (copies U e) D := by
  rw [← cutOrder_equiv e.symm (copies U e) D,copies_leftInverse _ e.apply_symm_apply]

theorem uniform {D : Set E} (w : Uniform p (e.symm ⁻¹' D)) :
    Uniform (pull e p) D := by
  intro i hi j hj
  exact (eq e).mpr (w (i := e i) (j := e j) (by simpa) (by simpa))

theorem lower (l : Lower U K p) :
    Lower (copies U e) (e ⁻¹' K) (pull e p) := by
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun D w small one ↦ ?_⟩
  · rw [fibers,cutOrder_equiv]
    exact l.thin _
  · rw [fibers]
    exact fun _ hi _ hj ↦ e.injective (l.anchor _ ⟨hi.1,hi.2⟩ ⟨hj.1,hj.2⟩)
  refine uniform e (l.done _ (whole e w) (by rwa [original]) ?_)
  intro i hi j hj
  exact e.symm.injective (one ⟨by simpa using hi.1,hi.2⟩ ⟨by simpa using hj.1,hj.2⟩)

theorem upper (l : Upper U K q p) :
    Upper (copies U e) (e ⁻¹' K) (pull e q) (pull e p) := by
  refine ⟨lower e l.lower,fun _ _ h ↦ (eq e).mpr (l.coarse ((eq e).mp h)),
    fun i ↦ ?_,fun i ↦ ?_,fun D w small dis tr ↦ ?_⟩
  · rw [fibers,cutOrder_equiv]
    exact l.thin _
  · rw [fibers]
    rcases l.keep (e i) with yes|⟨sep,x,hx,y,hy,z,hz,a,b,c⟩
    · exact .inl fun _ hi _ hj ↦ (eq e).mpr (yes hi hj)
    refine .inr ⟨sep.preimage _,e.symm x,?_,e.symm y,?_,e.symm z,?_,?_,?_,?_⟩ <;>
      simp [pull,hx,hy,hz,a,b,c]
  refine uniform e (l.done _ (whole e w) (by rwa [original]) ?_ ?_)
  · exact Set.disjoint_left.mpr fun i hi hj ↦
      Set.disjoint_left.mp dis (show e.symm i ∈ e ⁻¹' K by simpa) hj
  obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := tr
  exact ⟨e x,by simpa,e y,by simpa,e z,by simpa,mt (eq e).mpr a,
    mt (eq e).mpr b,mt (eq e).mpr c⟩

end Rename

namespace Input
open Number Rename Replication

theorem controlled (B : Input h m n) {q p}
    (up : Upper (rowSpace (B.matrix (names m n))) (↑(K m n)) q p) :
    B.Controlled (Rename.pull (names m n) p) := by
  have res := Rename.upper (names m n) up
  have eq : names m n ⁻¹' (↑(K m n) : Set (Fin (count m n))) =
      Set.range (anchor n) := Set.ext fun j ↦ Number.anchor_mem j
  rw [Input.matrix_binary,copies_leftInverse _ (names m n).symm_apply_apply,eq] at res
  exact ⟨_,res⟩

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
