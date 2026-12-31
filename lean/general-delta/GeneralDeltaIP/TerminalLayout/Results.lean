import GeneralDeltaChallenges.TerminalLayout
import GeneralDeltaIP.PortSolid.Results
import GeneralDeltaIP.ShoreColumns.Results

/-! # The private and public matrices in physical coordinates

Each numbered public column on a block is a linear combination of that
block's two channels. Pull a private circuit back to the original labels
to apply the local export theorem.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Matrix Module Function PortMinor PortMap PortLinks Shore Circuits
open scoped Classical

open private back_eq from GeneralDeltaIP.PortSolid.Results
open private plus from GeneralDeltaIP.PortLinks.Place
open private unnumber from GeneralDeltaIP.PortNumber.Results

variable {n t f : ℕ} {S : Family n} {p : Fin n → ℕ}
    {e : Fin n ≃ Cells S} {P : Parts (Domain S) p t} {C : Matrix (Fin t) Empty ℚ}
    {B : Matrix (Fin t) (Cells S) ℤ}

private theorem coordinate (he : ⇑e.symm = Shore.physical S) (i j) (hj : j ∈ S i) :
    ∃ a : Domain S i, e j = .inl ⟨i,a⟩ := by
  obtain ⟨a,rfl⟩ := label_surj S i j hj
  refine ⟨a,?_⟩
  have eq := e.apply_symm_apply (.inl ⟨i,a⟩)
  rw [he] at eq
  exact eq

private theorem channelRank (he : ⇑e.symm = Shore.physical S)
    (reading : B.map (Int.castRingHom ℚ) = readingMat P C) (i : Fin n) :
    localRank (B.submatrix id e) (S i) ≤ 2 := by
  have sub : Submodule.span ℚ ((overQ (B.submatrix id e)).col '' (↑(S i) : Set (Fin n))) ≤
      Submodule.span ℚ {(P i).u,(P i).v} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨a,eq⟩ := coordinate he i j hj
    apply Submodule.mem_span_pair.mpr
    refine ⟨((P i).a a : ℚ),((P i).b a : ℚ),?_⟩
    funext r
    change _ = B.map (Int.castRingHom ℚ) r (e j)
    rw [reading,eq]
    simp [readingMat,readings,inject,mul_comm]
  refine (Submodule.finrank_mono sub).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  exact (Set.ncard_insert_le _ _).trans (by simp)

private theorem numberedLayout (part : Partition S) (he : ⇑e.symm = Shore.physical S)
    (ρ : Fin f ≃ Rows p) (good : ∀ i, (P i).Good)
    (reading : B.map (Int.castRingHom ℚ) = readingMat P C)
    (A : Matrix (Fin (n*3)) (Fin t) ℤ) (simple : ∀ j, Gain.Reading.Simple (A j))
    (showing : shows P C A (Shore.ports n).symm) :
    Layout S ((privateMat P Empty).submatrix ρ e) (B.submatrix id e) (rows A) := by
  refine ⟨(integralTU P good).submatrix ρ e,?_,?_,?_⟩
  · intro r
    refine ⟨(ρ r).1,fun j hj ↦ ?_⟩
    obtain ⟨i,mem,_⟩ := part j
    obtain ⟨a,eq⟩ := coordinate he i j mem
    have ne : (ρ r).1 ≠ i := fun h ↦ hj (h.symm ▸ mem)
    simp [privateMat,eq,ne]
  · intro i
    exact ⟨⟨fun j ↦ simple ((Shore.ports n).symm (.inl (i,j))),plus showing i⟩,
      channelRank he reading i⟩
  intro i z circ supp
  have owned : ∀ j, (z ∘ e.symm) j ≠ 0 → own j = .inl i := by
    intro j nz
    obtain ⟨l,rfl⟩ := e.surjective j
    have mem : l ∈ S i := by
      by_contra miss
      exact nz (by simp [supp l miss])
    obtain ⟨a,eq⟩ := coordinate he i l mem
    rw [eq]
    rfl
  have exported := localExport P C good _ (unnumber circ) (.inl i) owned
  rw [submatrix_mulVec_equiv,comp_id]
  have cast : (fun r ↦ ((B *ᵥ (z ∘ e.symm)) r : ℚ)) =
      readingMat P C *ᵥ (fun j ↦ ((z ∘ e.symm) j : ℚ)) := by
    rw [← reading]
    exact funext ((Int.castRingHom ℚ).map_mulVec _ _)
  rw [carried,cast]
  refine permits.mono exported ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨j,funext fun r ↦ (showing r (.inl (i,j))).symm⟩

theorem layoutOf : LayoutOf := by
  intro n f t S p D e F A part valid he ok simple allowedA
  let M := (A.map (Int.castRingHom ℚ))ᵀ.submatrix id (Shore.ports n).symm
  have space : Replication.copies (Actual.readings ℚ A) (Shore.ports n).symm = Display.space M := by
    rw [Replication.copies,Actual.readings,Submodule.map_span,← Set.range_comp]
    rfl
  rw [space] at allowedA
  obtain ⟨good,compact_eq⟩ := PortMap.assemble valid M allowedA
  have showing : shows (parts D M) (plain M) A (Shore.ports n).symm := by
    intro i j
    rw [compact_eq]
    rfl
  obtain ⟨ρ,hρ⟩ := ok.1
  have priv : F.M = (privateMat (parts D M) Empty).submatrix ρ e := hρ
  rw [priv,back_eq ok A M]
  exact numberedLayout part he ρ good (expand_ok showing) A simple showing

end GroupOptimization.GeneralDeltaIP.Terminals
