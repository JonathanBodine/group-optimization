import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NearSignedBlocksHelpers
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReduction

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-! ## The three tools -/

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

private theorem nearSignedBlocks_aux_self {D : ℕ} (L : RationalSpace E) (h : μ L ≤ D) :
    ReductionMinor D (bin L) := by
  let f : E ↪ ↥((∅ : Set E)ᶜ) := ⟨fun i ↦ ⟨i, by simp⟩, fun _ _ eq ↦ congrArg Subtype.val eq⟩
  refine ⟨E, inferInstance, L, h, Or.inl ⟨∅, f, ?_⟩⟩
  ext x
  constructor
  · rintro ⟨y, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩
    exact hz
  · intro hx
    refine ⟨_, ⟨x, ⟨hx, ?_⟩, rfl⟩, rfl⟩
    exact funext fun i ↦ False.elim (i.property (by simp))

private theorem nearSignedBlocks_aux_binary (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (I : Fin s ↪ Fin n)
    (hΦ : IntegralBasis Φ L) (hI : PrimeChart 2 L I) :
    let X := OddPivot.chart Φᵀ I
    let A := X.map (reduceRat 2)
    OddPivot.valid Φᵀ I ∧ LinearIndependent (ZMod 2) A.row ∧ binarySpan A = bin L := by
  intro X A
  have hv := chartsAndSmallBases_aux_valid L Φ I hΦ hI.1
  have eq : Xᵀ = overQ Φ * ((overQ Φ).submatrix I id)⁻¹ := by
    unfold X OddPivot.chart
    rw [transpose_mul, transpose_nonsing_inv]
    rfl
  have h : Chart L I Xᵀ := by
    rw [eq]
    exact chartsAndSmallBases_aux_chart _ _ _ hΦ hv
  obtain ⟨Y, hy, odd⟩ := hI.2
  have same : Y = Xᵀ := by
    ext j i
    have mem : Y.col i ∈ L := hy.1.2.le (Submodule.subset_span ⟨i, rfl⟩)
    have ident : Y.col i ∘ I = Pi.single i 1 := by
      ext k
      change Y.submatrix I id k i = _
      rw [hy.2, Matrix.one_apply, Pi.single_apply]
    have e := chartsAndSmallBases_aux_read L I Xᵀ h mem
    rw [ident, mulVec_single_one] at e
    exact congrFun e.symm j
  subst Y
  have result := ((projectionsSectionsAndReduction.1 L ∅).2.2.2 2).2.2.1 I _ h odd
  refine ⟨?_, result⟩
  change ((overQ Φ).submatrix I id)ᵀ.det ≠ 0
  rwa [det_transpose]

private theorem nearSignedBlocks_aux_width {D : ℕ} {Φ : Matrix (Fin n) (Fin s) ℤ}
    (b : EntriesAtMost Φ D) :
    (start (.pair (.integerMatrix Φ) (.rat 2))).width ≤ max 4 (D.size + 2) := by
  refine max_le (le_trans (by decide : (Value.pair (.idx 1) (.rat 1)).width ≤ 4)
    (le_max_left ..)) (max_le ?_ (le_trans (by decide : (Value.rat 2).width ≤ 4)
      (le_max_left ..)))
  refine le_trans (Value.mat_width (A := overQ Φ) (B := D.size + 2) ?_) (le_max_right ..)
  intro j i
  change RationalTape.ratSize (Φ j i : ℚ) ≤ D.size + 2
  have := Nat.size_le_size (b j i)
  simp only [RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
  omega

section

variable {Ω : Type} {E : Env Ω} {n s : Ω → ℕ} {L : ∀ i, RationalSpace (Fin (n i))}
  {Φ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ}

local notation "NearComputes" => ProgramBounds.ComputesProgram

private theorem nearSignedBlocks_aux_read {D : ℕ} {I : ∀ i, Fin (s i) ↪ Fin (n i)}
    (hΦ : ∀ i, IntegralBasis (Φ i) (L i)) (cap : ∀ i, μ (L i) ≤ D)
    (prime : ∀ i, PrimeChart 2 (L i) (I i))
    (data : SP E (fun i ↦ .integerMatrix (Φ i)))
    (keys : SP E (fun i ↦ OddPivot.indices (I i))) :
    SP E (fun i ↦ binaryInput ((OddPivot.chart (Φ i)ᵀ (I i)).map (reduceRat 2))) := by
  have a : SP E (fun i ↦ .mat (overQ (Φ i))) := data
  have valid (i) := (nearSignedBlocks_aux_binary _ _ _ (hΦ i) (prime i)).1
  have b : SP E (fun i ↦ .integerMatrix (Φ i)ᵀ) := a.transposed keys.len
  have chart := OddPivot.chartCode (H := fun i ↦ (Φ i)ᵀ) (I := fun i ↦ I i)
    keys a.len b valid
  refine a.len.both (chart.len.vec fun _ l j ↦ ?_)
  have row := (chart.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun V k t ↦ ?_
  let f := fun q ↦ if reduceRat 2 q ≠ 0 then (1 : ℚ) else 0
  have lookup := OddPivot.lookUp (OddPivot.values D) ((row.pull k).entry t)
    (fun i ↦ OddPivot.values_ok _ _ (valid i.1.1)
      (show Cap.rho (Cap.rowSpace (Φ i.1.1)ᵀ) ≤ D from
        ((integralBasis_iff _ _).mp (hΦ i.1.1)).2.symm ▸ cap i.1.1)
      i.1.2 i.2) f
  exact (lookup.eqQ (Run.oneQ V)).iff fun i ↦ by simp [f]

/-- With a bounded basis the bit-time pivot search at two has a dimension-only time bound. -/
private theorem nearSignedBlocks_aux_regular {D C : ℕ} (hA : RegularBound D C)
    (input : Act E (fun i ↦ start (.integerMatrix (Φ i))))
    (dim : Time E.N (fun i ↦ n i + s i))
    (hΦ : ∀ i, IntegralBasis (Φ i) (L i)) (cap : ∀ i, μ (L i) ≤ D)
    (small : ∀ i, EntriesAtMost (Φ i) D) :
    NearComputes E (fun i ↦ RegularOutput (bin (L i)) C) := by
  have two : Act E (fun _ ↦ .rat 2) := mapAct input.fst input fun V _ ↦
    ((Run.const V 2).castQ).congr fun _ ↦ by norm_num
  have prep : Act E (fun i ↦ start (.pair (.integerMatrix (Φ i)) (.rat 2))) :=
    input.fst.pair (input.snd.pair two)
  obtain ⟨q,d,e,run⟩ := projectionsSectionsAndReduction.2
  have width : Time E.N (fun i ↦ (start (.pair (.integerMatrix (Φ i)) (.rat 2))).width) :=
    (Small.const (max 4 (D.size + 2))).mono fun i ↦ nearSignedBlocks_aux_width (small i)
  have keys : NearComputes E (fun i out ↦ ∃ I : Fin (s i) ↪ Fin (n i),
      PrimeChart 2 (L i) I ∧ out = OddPivot.indices I) := by
    refine ProgramBounds.call (q := q) (d := d) (e := e) prep (dim.add width) fun i ↦ ?_
    obtain ⟨a,y,he,hc,ht,hb,ok⟩ := run _ _ 2 (hΦ i) Nat.prime_two
    norm_num only [Nat.cast_ofNat] at hb
    exact ⟨a,y,he,hc,ht,hb.trans (Nat.pow_le_pow_left (by omega) _),ok⟩
  refine ProgramBounds.recover input keys fun z ok F size _ src ans ↦ ?_
  choose I prime repr using ok
  let A := fun i ↦ (OddPivot.chart (Φ i)ᵀ (I i)).map (reduceRat 2)
  have binary : Act F (fun i ↦ start (binaryInput (A i))) :=
    src.fst.pair (mapAct src.fst (src.snd.pair (actCongr ans repr)) fun V data ↦
      nearSignedBlocks_aux_read (I := I) hΦ cap prime data.fst data.snd)
  obtain ⟨p,a,b,reg⟩ := hA.2
  have sz : Time F.N (fun i ↦ s i + n i) := by
    rw [size]
    exact dim.mono fun i ↦ by omega
  refine ProgramBounds.call (q := p) (d := a) (e := b) binary sz fun i ↦ ?_
  have ha : LinearIndependent (ZMod 2) (A i).row ∧ binarySpan (A i) = bin (L i) :=
    (nearSignedBlocks_aux_binary _ _ _ (hΦ i) (prime i)).2
  rw [← ha.2]
  exact reg _ ha.1 (by rw [ha.2]; exact nearSignedBlocks_aux_self _ (cap i))

private theorem nearSignedBlocks_aux_compare {D C : ℕ} (hD : 1 ≤ D) (hA : RegularBound D C)
    (input : Act E (fun i ↦ start (.integerMatrix (Φ i))))
    (dim : Time E.N (fun i ↦ n i + s i))
    (hΦ : ∀ i, IntegralBasis (Φ i) (L i)) (cap : ∀ i, μ (L i) ≤ D) :
    NearComputes E (fun i ↦ RegularOutput (bin (L i)) C) := by
  have len : Act E (fun i ↦ .idx (s i)) := by
    refine mapAct input.fst input.snd fun V data ↦ ?_
    have a : SP V (fun i ↦ .mat (overQ (Φ i))) := data
    refine a.matrixRank.congr fun i ↦ congrArg Value.idx ?_
    rw [rank_eq_finrank_span_cols, ← Set.finrank,
      ← (linearIndependent_iff_card_eq_finrank_span.mp (hΦ i).1), Fintype.card_fin]
  have prep : Act E (fun i ↦ start (.pair (.idx (n i)) (Presentation.basis (Φ i)).input)) :=
    input.fst.pair (input.snd.len.pair ((input.snd.len.bool true).pair (len.pair input.snd)))
  obtain ⟨q,d,e,run⟩ := chartsAndSmallBases.2 D hD
  have call : NearComputes E (fun i ↦ chartsAndSmallBases_aux_good D (L i)) :=
    ProgramBounds.call (q := q) (d := d) (e := e) prep dim fun i ↦
      run (L i) (.basis (Φ i)) (hΦ i) (cap i)
  refine ProgramBounds.recover input call fun z ok F size _ src ans ↦ ?_
  choose k m Ψ Q repr basis ker small _ using ok
  have eq (i) : k i = s i :=
    (((integralBasis_iff _ _).mp (basis i)).dim).symm.trans
      ((integralBasis_iff _ _).mp (hΦ i)).dim
  refine nearSignedBlocks_aux_regular hA (src.fst.pair (actCongr ans repr).fst) ?_ basis cap small
  rw [size]
  exact dim.mono fun i ↦ by rw [eq]

private def nearSignedBlocks_aux_good {m : ℕ} (V : RationalSpace (Fin m)) (K : ℕ)
    (out : Value) :=
  Approximation V K out

private theorem nearSignedBlocks_aux_build {D C cB : ℕ} (hD : 1 ≤ D)
    (hA : RegularBound D C) (hB : ApproximationBound cB)
    (input : Act E (fun i ↦ start (.integerMatrix (Φ i))))
    (dim : Time E.N (fun i ↦ n i + s i))
    (hΦ : ∀ i, IntegralBasis (Φ i) (L i)) (cap : ∀ i, μ (L i) ≤ D) :
    NearComputes E (fun i ↦ nearSignedBlocks_aux_good (L i) (cB * (C + Nat.log 2 D))) := by
  have compare := nearSignedBlocks_aux_compare hD hA input dim hΦ cap
  refine ProgramBounds.recover input compare fun z ok F size _ src ans ↦ ?_
  choose p T tu li distT repr using ok
  rw [← size] at dim
  have data := actCongr ans repr
  have sz : Time F.N (fun i ↦ n i + p i + s i) :=
    (dim.add (indexBound data.len)).mono fun i ↦ by omega
  have prep : Act F (fun i ↦ start (comparisonInput (Φ i) (T i))) :=
    src.fst.pair (src.snd.pair data)
  obtain ⟨q,d,e,run⟩ := hB.2 D hD
  have call : NearComputes F (fun i ↦ Approximation (L i) (cB * β (L i) (T i))) :=
    ProgramBounds.call (q := q) (d := d) (e := e) prep sz fun i ↦
      run _ _ _ (hΦ i) (tu i) (cap i)
  refine ProgramBounds.recover src.fst call fun y ok G _ _ seed reply ↦ ?_
  choose R H close powers bound presents packing code using ok
  refine nearSignedBlocks_aux_return (actCongr reply code) fun i ↦ ?_
  have le : cB * β (L i) (T i) ≤ cB * (C + Nat.log 2 D) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (distT i) (Nat.log_mono_right (cap i)))
  refine ⟨R i, H i, (close i).trans (Nat.pow_le_pow_left le _), ?_,
    (bound i).trans (Nat.pow_le_pow_right (by decide) le), presents i, ?_, rfl⟩
  · intro a ha
    obtain ⟨j, hj, eq⟩ := powers i a ha
    exact ⟨j,hj.trans le,eq⟩
  · rintro ⟨B, neg, disj⟩
    let f := Fin.castLE (Nat.succ_le_succ le)
    exact packing i ⟨B ∘ f, fun j ↦ neg (f j), fun j k h ↦
      disj (fun eq ↦ h (Fin.ext (congrArg (fun x : Fin (cB * (C + Nat.log 2 D) + 1) ↦ x.val) eq)))⟩

end

private structure nearSignedBlocks_aux_instance (D : ℕ) where
  n : ℕ
  s : ℕ
  L : RationalSpace (Fin n)
  Φ : Matrix (Fin n) (Fin s) ℤ
  basis : IntegralBasis Φ L
  cap : μ L ≤ D

/-- Corollary 3.2 (Spaces of bounded μ near TU blocks coupled through a signed graph).
Using the constants of Theorems A and B, construct in strongly polynomial time an
explicit approximation satisfying all three conclusions of Theorem B with K = K_D. -/
theorem nearSignedBlocks (D C cB : ℕ) (hD : 1 ≤ D) (hA : RegularBound D C)
    (hcB : 0 < cB) (hB : ApproximationBound cB) :
    let KD := cB * (C + Nat.log 2 D)
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (L : RationalSpace (Fin n))
      (Φ : Matrix (Fin n) (Fin s) ℤ), IntegralBasis Φ L → μ L ≤ D →
      StrongRun q d e (n + s) (.integerMatrix Φ) (Approximation L KD) := by
  clear hcB
  intro KD
  let Ω := nearSignedBlocks_aux_instance D
  let N := fun i : Ω ↦ i.n + i.s
  let src := fun i : Ω ↦ start (.integerMatrix i.Φ)
  have hn : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ Nat.le_add_right ..
  have hs : Time N (fun i ↦ i.s) := Small.base.mono fun i ↦ Nat.le_add_left ..
  have words : Time N (fun i ↦ (src i).words) := by
    refine WordCost.pair (.const 4) (WordCost.vec hn (WordCost.vec (hs.pull Sigma.fst) ?_))
    exact .const 1
  let G := make N src words
  have input : Act G src := Act.arg _ rfl
  obtain ⟨q,t,y,exec,hc,ht,⟨e,hb⟩,ok⟩ := nearSignedBlocks_aux_build hD hA hB
    (Φ := fun i : Ω ↦ i.Φ) (L := fun i : Ω ↦ i.L)
    input Small.base (fun i ↦ i.basis) (fun i ↦ i.cap)
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,?_⟩
  intro n s L Φ basis cap
  let i : Ω := ⟨n,s,L,Φ,basis,cap⟩
  exact ⟨t i,y i,exec i,hc i,hd i,hb i (src i).width le_rfl,ok i⟩

end
end GroupOptimization.DeltaModularIP
end
