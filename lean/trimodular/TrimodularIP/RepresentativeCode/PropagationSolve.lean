import TrimodularIP.RepresentativeCode.Reached
import TrimodularIP.RepresentativeCode.Transmission
import TrimodularIP.RepresentativeCode.PropagationRead
import TrimodularIP.RepresentativeCode.PropagationStep

/-! # Solving all two-term equations by sign propagation (Lemma 4.6) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {M : Mat ℤ m n}

theorem origin_le {σ : Fin n → ℤ} (h : SignedSolution M σ) (ht : TwoTerms M)
    {r : Fin m} {a b : Fin n} (ha : M r a ≠ 0) (hb : M r b ≠ 0) :
    origin M b ≤ origin M a := by
  apply Machine.le_pick (found M a)
  have e : table M n b (origin M b) ≠ 0 := Machine.pick_spec (found M b)
  have t := transmit h ht ha hb n e
  rwa [stable] at t

theorem solve (hex : ∃ σ, SignedSolution M σ) (ht : TwoTerms M) :
    SignedSolution M (solution M) := by
  obtain ⟨σ,h⟩ := hex
  have ev (i) : solution M i = σ i * σ (origin M i) :=
    aligned h ht n i _ (Machine.pick_spec (found M i))
  refine ⟨fun i ↦ by rw [ev];exact (h.1 i).mul (h.1 _),?_⟩
  ext r
  rcases ht r with hz|⟨a,b,hab,ha,hb,hz⟩
  · simp [Matrix.mulVec,dotProduct,hz]
  have e := le_antisymm (origin_le h ht hb.ne ha.ne) (origin_le h ht ha.ne hb.ne)
  have eq := congrFun h.2 r
  rw [two_sum hab hz,Pi.zero_apply] at eq
  rw [two_sum hab hz,Pi.zero_apply,ev,ev,e,← mul_assoc,← mul_assoc,← add_mul,eq,zero_mul]

theorem code {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {M : ∀ u, Mat ℤ (m u) (n u)}
    (hM : SP E (fun u ↦ .integerMatrix (M u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .integerVector (solution (M u))) := by
  refine readCode hn ?_
  refine hn.fold (s := fun u k ↦ .integerMatrix (table (M u) k)) (startCode hn)
    (stored (M := M) hn) ?_
  intro D t _ hB
  exact stepCode (hM.pull t) (hn.pull t) hB

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
