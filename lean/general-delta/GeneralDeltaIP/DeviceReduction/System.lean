import GeneralDeltaIP.DeviceReduction.Glue
import GeneralDeltaIP.DeviceBits.Results

/-! # Encoding a node and its incident sides by devices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l)
open Assembly

abbrev Local (P : Node G D b l) := Devices (Fin N ⊕ Fin l) (P.L.S.cols P.u) G

def Models (A : P.Local) : Prop :=
  A.toSlots = P.slots ∧ ∀ r t a v, (A.arm r).Attains t a v ↔ P.realize r t a v

theorem model : ∃ A : P.Local, P.Models A := by
  have ex (r : Fin N ⊕ Fin l) : ∃ A : Arm G, A.Quiet ∧
      ∀ t a v, A.Attains t a v ↔ P.realize r t a v :=
    Sum.rec (fun i ↦ P.original i) (fun j ↦ P.branch j) r
  choose A quiet spec using ex
  refine ⟨⟨P.slots, A, quiet, ?_⟩, rfl, spec⟩
  rintro r t ⟨x,hx,trace⟩
  obtain ⟨u,legal,signal,_⟩ := (spec r t _ _).mp ⟨x,hx,trace,rfl,rfl⟩
  obtain ⟨z,_,read⟩ := P.view legal.ker
  exact ⟨z,(read r).trans signal⟩

theorem shape {A : P.Local} (h : P.Models A) : A.Shape (P.L.S.display P.u) := by
  rw [h.1]
  exact P.hub.shape _ rfl

theorem rule {A : P.Local} (h : P.Models A) (rule : D.Rule P.label) :
    A.Rule (P.L.S.display P.u) := by
  rintro z τ ⟨ker,ok⟩ zero
  choose x legal eq val using fun i ↦ (h.2 _ _ _ _).mp (ok i)
  have work : D.Work univ (P.combine x) := by
    refine ⟨P.together legal ker (fun i ↦ (eq i).trans ?_), fun _ h ↦ (h (mem_univ _)).elim, ?_⟩
    · rw [h.1]
    · intro i
      rcases P.binary legal i with h|h <;> simp [h]
  have lab (i) : P.label (P.clip i (x i)) = (τ i).1 := congrArg Prod.fst (val i)
  have price (i) : cost (D := D) (P.clip i (x i)) = (τ i).2 := congrArg Prod.snd (val i)
  have paid := rule _ work (P.binary legal) (by rw [P.projection, map_sum]; simpa only [lab])
  change cost (D := D) (P.combine x ∘ D.π) = 0 at paid
  rw [P.projection, map_sum] at paid
  simpa only [price] using paid

theorem tags {A : P.Local} (h : P.Models A) {x : Fin n → ℤ}
    (work : D.Work P.R x) (atom : Atom D.E x) :
    ∃ z, A.Accept (P.L.S.display P.u) z (fun r ↦ P.pay r x) ∧
      ∀ r, A.read z r = P.signal r x := by
  obtain ⟨z,ker,read⟩ := P.view work.ker
  have he (r) : A.read z r = P.signal r x := by rw [h.1]; exact read r
  exact ⟨z, ⟨ker, fun r ↦ (h.2 _ _ _ _).mpr
    ⟨x, P.legal work atom r, (he r).symm, rfl⟩⟩, he⟩

theorem pay_total (x : Fin n → ℤ) : (∑ r, (P.pay r x).2) = D.val x := by
  change (∑ r, cost (D := D) (P.clip r x)) = _
  rw [← map_sum, P.clip_sum]
  rfl

end GroupOptimization.GeneralDeltaIP.Packing.Node
