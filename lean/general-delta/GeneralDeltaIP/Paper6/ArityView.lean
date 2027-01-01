import GeneralDeltaIP.Paper6.ArityPromise

/-! # Simultaneous regular and graphic data on a numbered partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open DisplayTree Replication Saturation
namespace Input
variable {N : ℕ} {e : Labels m n ≃ Fin N} {u : Labels m n → Labels m n} {S : Shore.Family N}

theorem Ready.graph (r : B.Ready) (ok : B.Controlled u) (large : 3 ≤ m)
    (cells : ∀ i, B.Cell u (back e (S i))) :
    Shore.graphic (Cap.rowSpace (B.matrix e)) (rowSpace (B.matrix e)) S := by
  obtain ⟨V,fi,t,d⟩ := (r.reduce u ok large).2
  let R (w : Bits (Fin N)) (x : Bits (Site m ⊕ V)) :=
    ∃ q, Prices B u t q x ∧ q ∘ e.symm = w
  refine ⟨Site m ⊕ V,inferInstance,R,?_,?_,?_⟩
  · intro w
    rw [matrix_binary]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨x,hx⟩ := (d.covers q).mp hq
      exact ⟨x,q,hx,rfl⟩
    rintro ⟨x,q,hq,rfl⟩
    exact ⟨q,(d.covers q).mpr ⟨x,hq⟩,rfl⟩
  · intro x
    obtain ⟨q,hq⟩ := extendsTo B u t x
    exact ⟨_,q,hq,rfl⟩
  intro i f kill
  rw [r.bits] at kill
  obtain ⟨a,b,read⟩ := d.measure (cells i) (f.comp (Replication.read F (position e (S i))))
    (fun q hq ↦ kill _ ⟨q,hq,rfl⟩)
  refine ⟨a,b,?_⟩
  rintro _ x ⟨q,hq,rfl⟩
  exact read q x hq

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
