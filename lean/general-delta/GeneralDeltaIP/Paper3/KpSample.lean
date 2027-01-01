import GeneralDeltaIP.Paper3.Clique
import GeneralDeltaIP.CliqueRepairSample.Basic
import GeneralDeltaIP.CliqueSeam.Free
import GeneralDeltaIP.RepairMatrix.Results

/-! # Independent terminal coordinates and physical readings for Theorem 3.14 -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

/-- Restrict the terminal scores to a list of independent positions. -/
def readTerm (E : Type) (t : Fin r → T) : Bits (E ⊕ T) →ₗ[ZMod 2] Bits (Fin r) :=
  (Replication.read (ZMod 2) t).comp (marks E T)

structure TerminalBasis (B : Relations.Rel E T) (t : Fin r → T) : Prop where
  inj : Injective t
  onto : ∀ v, ∃ z ∈ B, readTerm E t z = v
  determines : ∀ z ∈ B, readTerm E t z = 0 → marks E T z = 0

omit [Fintype E] in
theorem sample_basis (B : Relations.Rel E T) :
    ∃ (r : ℕ) (t : Fin r → T),
      finrank (ZMod 2) (B.map (marks E T)) = r ∧ TerminalBasis B t := by
  obtain ⟨a,top,rank,zero⟩ := Sampling.basis B
  let e := Fintype.equivFin a
  refine ⟨_,fun i ↦ (e.symm i).val,?_,Subtype.val_injective.comp e.symm.injective,?_,?_⟩
  · rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  · intro v
    have h : v ∘ e ∈ B.map (sample E a) := by rw [top]; trivial
    obtain ⟨x,hx,hv⟩ := h
    refine ⟨x,hx,funext fun i ↦ ?_⟩
    exact (congrFun hv (e.symm i)).trans (congrArg v (e.apply_symm_apply _))
  intro x hx eq
  refine zero x hx (funext fun i ↦ ?_)
  have hi := congrFun eq (e i)
  change x (.inr (e.symm (e i)).val) = 0 at hi
  rwa [e.symm_apply_apply] at hi

variable {t : Fin r → T}

/-- Recovery on a subspace from readings at unit scores. -/
theorem unit_scores {A : Type} [DecidableEq M] (S : Space A)
    (d : Bits A →ₗ[ZMod 2] Bits M) (z : M → Bits A)
    (mem : ∀ i, z i ∈ S) (hit : ∀ i, d (z i) = Pi.single i 1)
    (g : Bits A →ₗ[ZMod 2] ZMod 2) (kernel : ∀ x ∈ S, d x = 0 → g x = 0) :
    ∀ x ∈ S, g x = (fun i ↦ g (z i)) ⬝ᵥ d x := by
  intro x hx
  let y := ∑ i, d x i • z i
  have hy : y ∈ S := S.sum_mem fun i _ ↦ S.smul_mem _ (mem i)
  have eq : d y = d x := by
    ext j
    simp [y,map_sum,hit,Finset.sum_apply,Pi.single_apply]
  have val := kernel (x-y) (S.sub_mem hx hy) (by rw [map_sub,eq,sub_self])
  rw [map_sub,sub_eq_zero] at val
  rw [val, dotProduct_comm]
  simp [y,dotProduct]

def dotLeft {A : Type} [Fintype A] (w : Bits A) : Bits A →ₗ[ZMod 2] ZMod 2 where
  toFun y := w ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

/-- The trace map on the interior and the representations of all named marks
in the same coordinates. Both are defined by one choice of unit lifts. -/
structure Scores (B : Relations.Rel E T) (t : Fin r → T)
    (p : Bits E →ₗ[ZMod 2] Bits (Fin r)) (u : T → Bits (Fin r)) : Prop where
  basis : TerminalBasis B t
  inside : ∀ w ∈ insideWords B, ∀ z ∈ B,
    w ⬝ᵥ phys E T z = p w ⬝ᵥ readTerm E t z
  vertex : ∀ a, ∀ z ∈ B, marks E T z a = u a ⬝ᵥ readTerm E t z

def traces (y : M → Bits E) : Bits E →ₗ[ZMod 2] Bits M where
  toFun w i := w ⬝ᵥ y i
  map_add' _ _ := funext fun _ ↦ add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_dotProduct _ _ _

theorem scores (basis : TerminalBasis B t) : ∃ p u, Scores B t p u := by
  choose z mem hit using fun i ↦ basis.onto (Pi.single i 1)
  refine ⟨traces (fun i ↦ phys E T (z i)),fun a i ↦ marks E T (z i) a,basis,?_,?_⟩
  · intro w hw
    refine unit_scores B (readTerm E t) z mem hit ((dotLeft w).comp (phys E T)) ?_
    exact fun x hx h ↦ (mem_insideWords B w).mp hw _ hx (basis.determines x hx h)
  intro a
  refine unit_scores B (readTerm E t) z mem hit (LinearMap.proj (.inr a)) ?_
  exact fun x hx h ↦ congrFun (basis.determines x hx h) a

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
