import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.AnchoredFenceFromDenseContactsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

omit [Fintype V] [Fintype E] in
lemma simultaneousRepresentatives_aux_no (hF : NoFence H A r₀ b₀)
    (ha : HasAnchoredFence Ψ A r₀ b₀ 6) : False := by
  obtain ⟨F,hf,U,W,ends,hu,hw⟩ := ha
  have cross (i j) : Crossing (simultaneousRepresentatives_aux_full (F.row i))
      (simultaneousRepresentatives_aux_full (F.col j)) := by
    obtain ⟨P,eq,h⟩ := F.crossings i j
    exact ⟨simultaneousRepresentatives_aux_full P,eq,h⟩
  let F' : Fence (cover H) r₀ b₀ := ⟨F.positive,
    fun i ↦ simultaneousRepresentatives_aux_full (F.row i),
    fun j ↦ simultaneousRepresentatives_aux_full (F.col j),
    F.rows,F.cols,cross,F.down,F.across⟩
  exact hF ⟨F',hf,U,W,ends,fun v ↦ (hu v).trans (by decide),fun v ↦ (hw v).trans (by decide)⟩

omit [Fintype V] [Fintype E] in
lemma simultaneousRepresentatives_aux_light {m : ℕ} (R : Fin k → Path Ψ)
    (le : n ≤ m) {S : Set (State V)} (hl : ∃ P : Fin m → Path Ψ, Linkage P S (mates S)) :
    ∃ P : Fin n → Path Ψ, Lightest R S P := by
  obtain ⟨Q,hq⟩ := hl
  let T := fun i : Fin n ↦ Q (Fin.castLE le i)
  have ht : Linkage T S (mates S) :=
    ⟨fun _ ↦ hq.1 _,fun _ _ h ↦ hq.2 (fun e ↦ h (Fin.ext (congrArg (@Fin.val m) e)))⟩
  let p := fun w ↦ ∃ P : Fin n → Path Ψ, Linkage P S (mates S) ∧ totalWeight R P = w
  have ex : ∃ w, p w := ⟨_,T,ht,rfl⟩
  obtain ⟨P,hp,eq⟩ := Nat.find_spec ex
  exact ⟨P,hp,fun Q hQ ↦ eq.trans_le (Nat.find_min' ex ⟨Q,hQ,rfl⟩)⟩

end
end GroupOptimization.DeltaModularIP.Words
end
