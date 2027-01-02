import GroupOptimization.DeltaModularIP.Shared.PathBundle.Solve
import GroupOptimization.DeltaModularIP.Shared.PathSize.Properties

/-! # Uniform strongly polynomial bounds for the common-base solver -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

structure Request where
  r : ℕ
  n : ℕ
  m : ℕ
  d : ℕ
  U : Matrix (Fin r) (Fin n) (ZMod 2)
  Z : Matrix (Fin r) (Fin m) (ZMod 2)
  c : Fin m → Fin d

def Request.dim (u : Request) := u.r + u.n + u.m + u.d
def Request.src (u : Request) := input u.U u.Z u.c

theorem sourceTime : Time Request.dim (fun i ↦ size i.src) := by
  have nr : Time Request.dim Request.r := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have nc : Time Request.dim Request.n := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have nm : Time Request.dim Request.m := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have nd : Time Request.dim Request.d := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact PathSize.pair (SignTable.sourceTime (A := Request.U) nr nc)
    (PathSize.pair (PathSize.pair (PathSize.idx nm) (PathSize.idx nd))
      (PathSize.pair (PathSize.mat (A := Request.Z) nr nm) (PathSize.pts (c := Request.c) nm nd)))

theorem program :
    ∃ (q : ICode) (a b : ℕ), ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
      (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d),
      Runs q a b (r+n+m+d) (input U Z c) (reply U Z c) := by
  have arg : Binary Request.src Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp
    (code (U := Request.U) (Z := Request.Z) (c := Request.c) arg)
  have words : Time Request.dim (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.dim Request.src words) y := exec.rescale sourceTime
  obtain ⟨q,a,b,run⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_ _ _ _} U Z c ↦ run ⟨_,_,_,_,U,Z,c⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathBundle

end
