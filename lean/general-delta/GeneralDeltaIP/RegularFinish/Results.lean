import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaChallenges.RegularTake
import GeneralDeltaIP.RegularEnforce.Results
import GeneralDeltaIP.RegularMoveCode.Results
import GeneralDeltaIP.RegularMin.Results

/-! # Enforcing sparse equations on a terminal comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

theorem directApprox {n b h : ℕ} {B : Mat n} {S : Finset (Fin n)}
    (small : order (space B) S ≤ 2)
    (l : Regular (upper (space B) S)) (r : Regular (upper (space B) Sᶜ)) :
    close (space B) (terminal (b+1) h) (combine (up B S) (up B Sᶜ)) := by
  let U := space B
  have sub : U ≤ upper U S ⊔ upper U Sᶜ := by
    intro x hx
    refine Submodule.mem_sup.mpr ⟨_,mem_upper.mpr ⟨x,hx,rfl⟩,_,mem_upper.mpr ⟨x,hx,rfl⟩,?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [PathCube.keep,hi]
  have ds : Disjoint (↑S : Set (Fin n)) (↑Sᶜ : Set (Fin n)) :=
    disjoint_coe.mpr disjoint_compl_right
  have a : Block.Replacement.On (upper U S) (↑S : Set (Fin n)) := (shores U S).1
  have c : Block.Replacement.On (upper U Sᶜ) (↑Sᶜ : Set (Fin n)) := (shores U Sᶜ).1
  rw [close,combine_ok,(shoreMatrices _ _).1,(shoreMatrices _ _).1]
  refine ⟨a.regular c ds l r,?_⟩
  rw [codimSum_of_le sub,a.rank c ds]
  unfold upper
  rw [coe_compl,finrank_cutSum,finrank_cutSum,finrank_bot,finrank_bot,add_zero,add_zero]
  exact small.trans ((show 2 ≤ 10 by decide).trans ((le_max_left ..).trans (le_max_right ..)))

theorem finishHop (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mat : Binary src (fun i ↦ matrix (B i)))
    (ok : ∀ i, close (space (A i)) (terminal (b+1) h) (B i)) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  obtain ⟨v,out,good⟩ := Procedure.iff_binary.mp (enforce _ arg.finish mat.finish ok)
  choose C fine keep eq using good
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  exact (yes.pair (yes.pair (out.congr eq))).result fun i ↦
    .inl ⟨_,.inr ⟨C i,⟨fine i,keep i⟩,rfl⟩,rfl⟩

theorem rejectHop (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (ok : ∀ i, ¬ regularCost (space (A i)) ≤ b+1) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  exact (yes.pair (no.pair no)).result fun i ↦ .inl ⟨_,.inl ⟨ok i,rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
