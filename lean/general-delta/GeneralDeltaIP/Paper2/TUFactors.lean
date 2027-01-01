import GeneralDeltaIP.Paper2.TUFactorTape
import GeneralDeltaIP.Paper2.TUGreedy

/-! # Full-row-rank TU factors across supplied separations

These wrappers adapt the earlier SignedFactorization code to the verified
factor grids of Paper I. The slots of a triangle are ordered. We express
compatibility directly by a single constant in all three coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open SignedSums

variable {r m s : ℕ}

namespace FactorTape

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open SignedSums.IO (Packet packet)

open private Cmd cmdWord cmdEntries cmdTags factors_program from GeneralDeltaIP.Paper2.TUFactorTape
open private Wire Wire.enc Fast fast_pair fast_comp fast_id fast_const fast_fst fast_snd
  fast_map fast_filter fast_flatMap fast_normalized fast_cons fast_append fast_replicate
  fast_length fast_range Cell Grid finite_fast asRows qval factorRows blocks fast_blocks
  twoGrids fast_twoGrids grids_two threeGrids fast_threeGrids grids_three
  from GroupOptimization.TU.SignedFactorization

private theorem entries_eq {X : Finset (Fin m)} (F : Factor X s) :
    factorEntries F = (factorRows F).flatten := rfl


private def literal (v : Cell) : RationalTape.Literal := if v.1 then .negOne else if v.2 then .one else .zero
private theorem literal_value (v : Cell) : (literal v).value = qval v := by
  rcases v with ⟨a,b⟩; cases a <;> cases b <;> decide

private def tagWord (l r : Grid) := List.replicate l.length true ++ [false] ++ List.replicate r.length true
private def commands (l r : Grid) : List Cmd :=
  (tagWord l r).map Sum.inl ++ (l.flatten ++ r.flatten).map (fun v ↦ Sum.inr (literal v))

private def emitData (v : Cell) := cmdWord (.inr (literal v))
private def encodeGrids (out : Grid × Grid) :=
  (tagWord out.1 out.2).flatMap (fun b ↦ [true,b]) ++ (out.1.flatten ++ out.2.flatten).flatMap emitData

private theorem fast_encode : Fast encodeGrids := by
  have hf : Fast (List.flatten (α := Cell)) := flatten _
  have hg : Fast emitData := finite_fast _
  unfold encodeGrids tagWord
  fun_prop

private theorem encoded_cmds (l r : Grid) : encodeGrids (l,r) = (commands l r).flatMap cmdWord := by
  simp only [encodeGrids,commands,List.flatMap_append,List.flatMap_map]
  rfl

private theorem command_output {X : Finset (Fin m)} {L : Factor X s} {R : Factor Xᶜ s}
    {l r : Grid} (hl : asRows l = factorRows L) (hr : asRows r = factorRows R) :
    cmdTags (commands l r) = List.replicate L.rows true ++ [false] ++ List.replicate R.rows true ∧
      cmdEntries (commands l r) = factorEntries L ++ factorEntries R := by
  have hlen : l.length = L.rows ∧ r.length = R.rows := by
    simpa [asRows,factorRows] using And.intro (congrArg List.length hl) (congrArg List.length hr)
  simp only [cmdTags,cmdEntries,commands,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,literal_value,List.filterMap_some,List.filterMap_none,List.append_nil,List.nil_append]
  simp [tagWord,hlen,entries_eq,← hl,← hr,asRows]

private theorem packet_convert :
    ComputableTidilyInPolyTime (fun x : Packet ↦ x) packetEnc Wire.enc :=
  (fst _ _).prod (((snd _ _).fst').prod ((bitsToList.comp (snd _ _).snd'.fst').prod
    (bitsToList.comp (snd _ _).snd'.snd')))

private theorem wire_output {f : Packet → Grid × Grid} (hf : Fast f) :
    ComputableTidilyInPolyTime (fun x ↦ encodeGrids (f x)) packetEnc encBits :=
  listToBits.comp ((ComputableTidilyInPolyTime.comp fast_encode hf).comp packet_convert)

private theorem positive_rows {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (hM : RepresentsAll A M₀) (hx : 0 < BinaryMatroids.rank M₀ X) : 0 < r := by
  rw [BinaryMatroids.rank_columns hM.2 (hM.1 ▸ Set.subset_univ _)] at hx
  have hle := Submodule.finrank_le (Submodule.span ℚ ((A.map (fun z ↦ (z : ℚ))).col '' (X : Set (Fin m))))
  simp at hle
  omega

private theorem two_program :
    ∃ (p : IntegerTape.Program) (c d : ℕ), IntegerTape.OracleFree p ∧ ∀ {r m} (A : Matrix (Fin r) (Fin m) ℤ)
      (M₀ : Matroid (Fin m)) (X : Finset (Fin m)), FullRowRankTU A → RepresentsAll A M₀ →
      TwoSeparation M₀ X → ComputesFactors (s := 1) p c d A X (fun L R ↦
        LabelledSum 2 M₀ L R ∧ KernelGluing A L R (fun a b ↦ a 0+b 0=0)) := by
  let f := twoGrids ∘ blocks
  have hf : Fast f := fast_comp (g := blocks) fast_twoGrids fast_blocks
  obtain ⟨p,c,d,free,run⟩ := factors_program _ (wire_output hf)
  refine ⟨p,c,d,free,?_⟩
  intro r m A M₀ X hA hM hs
  let out := f (packet A X)
  obtain ⟨L,R,hl,hr,hL,hR,hpost⟩ := grids_two hA hM hs
  obtain ⟨ht,he⟩ := command_output hl hr
  exact run A X _ _ hA (positive_rows (X := X) hM (by have := hs.2.1; omega)) (commands out.1 out.2) L R
    (encoded_cmds ..) ht he hL hR hpost

theorem trace_iff (a b : Fin 3 → ℤ) :
    tracePartial a + tracePartial b = 0 ↔ ∃ z : ℤ, ∀ j, a j + b j = z := by
  simp only [tracePartial,funext_iff,Pi.add_apply,Pi.zero_apply,Fin.forall_fin_succ]
  simp
  omega

private theorem three_program :
    ∃ (p : IntegerTape.Program) (c d : ℕ), IntegerTape.OracleFree p ∧ ∀ {r m} (A : Matrix (Fin r) (Fin m) ℤ)
      (M₀ : Matroid (Fin m)) (X : Finset (Fin m)), FullRowRankTU A → RepresentsAll A M₀ →
      ∀ S, VirtualSeparators M₀ S → ThreeSeparation M₀ S X →
      ComputesFactors (s := 3) p c d A X (fun L R ↦ LabelledSum 3 M₀ L R ∧ PositiveTriangle L ∧
        PositiveTriangle R ∧ KernelGluing A L R (fun a b ↦ ∃ z : ℤ, ∀ j, a j + b j = z)) := by
  let f := threeGrids ∘ blocks
  have hf : Fast f := fast_comp (g := blocks) fast_threeGrids fast_blocks
  obtain ⟨p,c,d,free,run⟩ := factors_program _ (wire_output hf)
  refine ⟨p,c,d,free,?_⟩
  intro r m A M₀ X hA hM S hv hs
  let out := f (packet A X)
  obtain ⟨L,R,hl,hr,hL,hR,hpost⟩ := grids_three hA hM hv hs
  simp only [KernelGluing, trace_iff] at hpost
  obtain ⟨ht,he⟩ := command_output hl hr
  exact run A X _ _ hA (positive_rows (X := X) hM (by have := hs.2.2.2.2.2.2.1; omega))
    (commands out.1 out.2) L R (encoded_cmds ..) ht he hL hR hpost


end FactorTape

private theorem increase_bounds {p : IntegerTape.Program} {c C d D : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {X : Finset (Fin m)} {post : Factor X s → Factor Xᶜ s → Prop} (hc : c ≤ C) (hd : d ≤ D)
    (h : ComputesFactors p c d A X post) : ComputesFactors p C D A X post := by
  obtain ⟨t,z,L,R,exec,within,arith,ternary,out,cells,hL,hR,hpost⟩ := h
  have he := Nat.mul_le_mul hc (Nat.pow_le_pow_right (show 0 < r+m+1 by omega) hd)
  obtain ⟨ht,⟨hs,ho⟩,hw⟩ := within
  exact ⟨t,z,L,R,exec,⟨ht.trans he,⟨fun a i ↦ (hs a i).trans he,fun q hq ↦ (ho q hq).trans he⟩,
    fun e he' q hq ↦ (hw e he' q hq).trans he⟩,
    arith.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r hc)),ternary,out,cells,hL,hR,hpost⟩

/-- Signed TU factors with exact integer gluing, computed by two fixed
oracle-free programs under the promised separations. -/
theorem signedFactors : SignedFactors := by
  obtain ⟨two,c,d,h₂,run₂⟩ := FactorTape.two_program
  obtain ⟨three,b,e,h₃,run₃⟩ := FactorTape.three_program
  refine ⟨two,three,max c b,max d e,h₂,h₃,?_⟩
  intro r m A M X hA hM
  exact ⟨fun hs ↦ increase_bounds (le_max_left ..) (le_max_left ..) (run₂ A M X hA hM hs),
    fun S hv hs ↦ increase_bounds (le_max_right ..) (le_max_right ..) (run₃ A M X hA hM S hv hs)⟩

theorem unsplittingAndFactors : UnsplittingAndFactors :=
  ⟨Greedy.unsplitting, signedFactors⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
