import GeneralDeltaChallenges.ShoreBlocks
import GeneralDeltaIP.PortTagged.Results

/-! # Every physical label has exactly one position -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

theorem label_mem (S : Family n) (i) (j : Domain S i) :
    label S i j ∈ S i := (S i).orderEmbOfFin_mem rfl j

theorem label_surj (S : Family n) (i j) (hj : j ∈ S i) :
    ∃ a, label S i a = j := by
  obtain ⟨a,h⟩ := ((S i).orderIsoOfFin rfl).surjective ⟨j,hj⟩
  exact ⟨a,congrArg Subtype.val h⟩

theorem columns : Columns := by
  intro n S h
  constructor
  · rintro (⟨i,x⟩|a) (⟨j,y⟩|b) eq
    · change label S i x = label S j y at eq
      have same := (h (label S j y)).unique (eq ▸ label_mem S i x) (label_mem S j y)
      subst j
      have ex : x = y := ((S i).orderEmbOfFin rfl).injective eq
      subst y
      rfl
    · exact b.elim
    · exact a.elim
    exact a.elim
  intro j
  obtain ⟨i,mem,_⟩ := h j
  obtain ⟨a,eq⟩ := label_surj S i j mem
  exact ⟨.inl ⟨i,a⟩,eq⟩

def cells (h : Partition S) : Fin n ≃ Cells S :=
  (Equiv.ofBijective _ (columns S h)).symm

theorem canBuild : CanBuild := by
  intro n S L h
  choose p D valid q r using fun i ↦ PortChart.blockExists (h i).1 (h i).2
  exact ⟨p,D,fun i ↦ ⟨valid i,q i,r i⟩⟩

end GroupOptimization.GeneralDeltaIP.Shore
