import GeneralDeltaIP.Paper6.ArityExtend

/-! # The two rounds on the actual physical-plus-clique board -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Input

variable (B : Input h m n) (u : Labels m n → Labels m n)

def Controlled : Prop :=
  ∃ q, Upper (rowSpace B.board) (Set.range (anchor n)) q u

def parts (_ : Input h m n) (u : Labels m n → Labels m n) : Fin n → Labels m n := u ∘ physical m

def privateSpace := dual (rowSpace B.privateRows)

def pieces := splitSpace B.privateSpace (B.parts u)

open Terminal

variable {B}

structure Drawing (V : Type) [Fintype V]
    (t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)) : Prop where
  pins : ∀ x z, x ∈ B.pieces u ∧ t x = terminal (Site m) V z ↔
    x ∈ B.privateSpace ∧ B.read x = z
  cells : Pair.Cells (B.pieces u) (B.parts u) t

theorem Ready.reduce (r : B.Ready) (control : B.Controlled u) (large : 3 ≤ m) :
    (∀ j, let D := physical m '' fiber (B.parts u) j
          cutOrder (rowSpace B.board) D ≤ 2 ∧ PortChart.tagged
            (sectionSpace (rowSpace B.board) D) (project (rowSpace B.board) D)) ∧
    ∃ (V : Type) (_ : Fintype V) (t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)),
      Drawing (B := B) u V t := by
  obtain ⟨q,ok⟩ := control
  have f := B.frame large
  have a := (B.complete large).anchors
  have reg : Regular (rowSpace B.board) := ⟨_,_,r.host_tu,rfl⟩
  obtain ⟨V,fi,t,pin,cls⟩ := (f.levels ok a reg).graphic B.test_kernel r.parity
    (by simp [Site]; omega)
  refine ⟨fun j ↦ ?_,V,fi,t,pin,cls⟩
  dsimp only [parts]
  rw [f.trim]
  exact ok.physical a f.red reg j

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
