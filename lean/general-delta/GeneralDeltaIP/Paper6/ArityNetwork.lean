import GeneralDeltaIP.Paper6.ArityAgreement

/-! # Exact replacement for all blocks with at least four listed terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Draw
open Input (physical anchor)
namespace Plan

variable {k v : ℕ} {e : Labels m n ≃ Fin k} (R : Plan B e v)

theorem wing (i : Fin n) :
    ∃ U : Wing v (R.width i), U.Valid ∧
      ∀ (x : Price v) (w : Fin n → ℚ),
        U.realizes x (w ∘ R.label i) ↔
          w ∘ R.label i - field R.S R.D R.a R.z x (e (physical m i)) ∈
            Cap.rowSpace (R.D (e (physical m i))).T := by
  obtain ⟨t,d,T,A,g,f,small,inj,valid,ok⟩ := Draw.normalize R.result (e (physical m i))
  exact ⟨⟨_,t,d,T,A,g,f⟩,⟨small,inj,valid⟩,fun x w ↦ (ok x (w ∘ R.label i)).symm⟩

theorem aligned {f : Site m → Fin (v+1)} (inj : Injective f) (along : R.Oriented f) :
    ∃ A : Network m n v, A.Valid B := by
  choose U valid spec using R.wing
  let A : Network m n v := ⟨f,R.width,R.label,U⟩
  have glued (x : Price v) (w : Fin n → ℚ) : A.realizes x w ↔ R.Realizes x w :=
    forall_congr' fun i ↦ spec i x w
  refine ⟨A,inj,R.partition,valid,?_,?_⟩
  · intro q w
    rw [R.rows along]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ (glued x w).symm
  intro x y w h hx hy
  exact R.unique along h ((glued x w).mp hx) ((glued y w).mp hy)

include R in
theorem network : ∃ A : Network m n v, A.Valid B := by
  obtain ⟨Q,f,_,inj,along⟩ := R.orient
  exact Q.aligned inj along

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

theorem supported (r : B.Ready) (large : 3 ≤ m)
    (e : Labels m n ≃ Fin k) {u} (ok : B.Controlled u) :
    let L := Cap.rowSpace (B.matrix e)
    Cap.rho L ≤ 1 ∧ Shore.Partition (B.cells e u) ∧ Shore.Promising L (B.cells e u) ∧
      Shore.graphic L (modTwo L) (B.cells e u) := by
  have tags := B.cells_case e u
  refine ⟨Cap.rho_le_iff.mpr (r.one e).1,B.cells_partition e u,
    fun i ↦ r.promise ok large (tags i),?_⟩
  rw [(r.one e).2]
  exact r.graph ok large tags

theorem from_control (r : B.Ready) (large : 3 ≤ m)
    (e : Labels m n ≃ Fin k) {u} (ok : B.Controlled u) :
    ∃ v, Nonempty (Plan B e v) := by
  let H := B.matrix e
  let K := B.cells e u
  let src := fun _ : Unit ↦ Value.pair (RecoverRegular.capSource H) (Shore.masks K)
  have arg := TrimodularIP.Margin.Binary.arg (fun _ : Unit ↦ RecoverRegular.capSource H)
    (fun _ ↦ Shore.masks K)
  obtain ⟨S,p,D,v,a,z,_,result⟩ := Path.articulate (Ω := Unit) (src := src)
    (P := fun _ ↦ K) (H := fun _ ↦ H) (bitData_iff.mpr arg.fst)
    (bitData_iff.mpr arg.snd) (fun _ ↦ supported r large e ok)
  exact ⟨v (),⟨⟨r,large,u,S (),p (),D (),a (),z (),result ()⟩⟩⟩

theorem high (r : B.Ready) (large : 3 ≤ m) :
    ∃ v, ∃ A : Network m n v, A.Valid B := by
  let e := Fintype.equivFin (Labels m n)
  let K := Set.range (Input.anchor (m := m) n)
  have h := upper_ok (Input.standard r e) e K
  rw [Input.original] at h
  obtain ⟨v,⟨R⟩⟩ := from_control r large e (u := upper (B.table e) e K) ⟨_,h⟩
  exact ⟨v,R.network⟩

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
