import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.Definitions
import GroupOptimization.DeltaModularIP.GraphicReadouts
import GroupOptimization.DeltaModularIP.Shared.Terminal.Block

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

private theorem exteriorSystems_aux_present [Fintype E] [Fintype Θ]
    (S : System E Θ) (hf : Free S) (A : Matrix R E (ZMod 2))
    (hk : ∀ w, A *ᵥ w = 0 ↔ Sum.elim w 0 ∈ S) :
    ∃ N : Matrix R Θ (ZMod 2), Presents S A N := by
  have aux (i : R) : ∃ v : Bits Θ, ∀ x ∈ S,
      (A *ᵥ Relations.phys E Θ x) i = Relations.marks E Θ x ⬝ᵥ v := by
    apply Transport.descendDot S (Relations.marks E Θ)
      ((LinearMap.proj i).comp (A.mulVecLin.comp (Relations.phys E Θ)))
    intro x hx hz
    have h := exteriorSystems_aux_split x
    rw [hz] at h
    exact congrFun ((hk _).mpr (h.symm ▸ hx)) i
  choose f hf' using aux
  let N := Matrix.of f
  have eq (w a) (h : Sum.elim w a ∈ S) : A *ᵥ w = N *ᵥ a := by
    funext i
    exact (hf' i _ h).trans (dotProduct_comm a _)
  refine ⟨N, fun w a ↦ ⟨eq w a, ?_⟩⟩
  intro ha
  obtain ⟨u, hu⟩ := hf a
  have h := (hk (w - u)).mp (by rw [mulVec_sub, ha, eq u a hu, sub_self])
  convert S.add_mem h hu using 1
  funext i
  cases i <;> simp

private theorem exteriorSystems_aux_basis [Fintype E] [Fintype R]
    (A : Matrix R E (ZMod 2)) (h : Injective Aᵀ.mulVecLin) (I : Set E) :
    CoordinateBasis (LinearMap.range Aᵀ.mulVecLin) I ↔ ColumnBasis A I := by
  let B := A.submatrix id (Subtype.val : I → E)
  constructor
  · rintro ⟨hi, hs⟩
    have hb : Bijective Bᵀ.mulVecLin := by
      constructor
      · apply (injective_iff_map_eq_zero _).mpr
        intro z hz
        apply h
        rw [map_zero]
        exact congrArg Subtype.val (hi (a₁ := ⟨_, ⟨z, rfl⟩⟩) (a₂ := 0) hz)
      intro y
      obtain ⟨⟨_, ⟨z, rfl⟩⟩, hz⟩ := hs y
      exact ⟨z, hz⟩
    have hh := exteriorSystems_aux_transpose Bᵀ hb
    rw [transpose_transpose] at hh
    exact hh
  intro hB
  have hb := exteriorSystems_aux_transpose B hB
  constructor
  · rintro ⟨_, ⟨z, rfl⟩⟩ ⟨_, ⟨t, rfl⟩⟩ hz
    have he : z = t := hb.1 hz
    subst t
    rfl
  intro y
  obtain ⟨z, hz⟩ := hb.2 y
  exact ⟨⟨_, ⟨z, rfl⟩⟩, hz⟩

private theorem exteriorSystems_aux_gap [Fintype Θ] (C : Fin d ≃ Θ) (hd : 0 < d)
    (N : Matrix R Θ (ZMod 2)) (h : N *ᵥ 1 = 0) :
    ∃ H : Matrix R Θ (ZMod 2), N = H * incGap C := by
  have kill (a : Bits Θ) (ha : incGap C *ᵥ a = 0) : N *ᵥ a = 0 := by
    rw [incGap, LinearMap.toMatrix'_mulVec] at ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hz : PairRepair.cyclic n (a ∘ C) = 0 := by
      funext i
      have he : a (C i) + a (C (finRotate (n+1) i)) = 0 := by
        have := congrFun ha (C i)
        change a (C i) + a (C (finRotate (n+1) (C.symm (C i)))) = 0 at this
        rwa [C.symm_apply_apply] at this
      change a (C i) + a (C (PairRepair.after n i)) = 0
      have hr : finRotate (n+1) i = PairRepair.after n i := by
        cases i using Fin.lastCases with
        | last => rw [finRotate_last, PairRepair.after, Fin.lastCases_last]
        | cast i => rw [PairRepair.after, Fin.lastCases_castSucc]; exact finRotate_of_lt i.isLt
      rwa [← hr]
    obtain ⟨c, hc⟩ := (PairRepair.cycleLaws n).1 _ hz
    have he : a = c • (1 : Bits Θ) := by
      funext i
      obtain ⟨j, rfl⟩ := C.surjective i
      simpa using hc j
    rw [he, mulVec_smul, h, smul_zero]
  have aux (i : R) : ∃ v : Bits Θ, ∀ a : Bits Θ, (N *ᵥ a) i = incGap C *ᵥ a ⬝ᵥ v := by
    obtain ⟨v, hv⟩ := Transport.descendDot ⊤ (incGap C).mulVecLin
      ((LinearMap.proj i).comp N.mulVecLin) (fun a _ h0 ↦ congrFun (kill a h0) i)
    exact ⟨v, fun a ↦ hv a trivial⟩
  choose f hf using aux
  refine ⟨Matrix.of f, ext_iff_mulVec.mpr fun a ↦ ?_⟩
  rw [← mulVec_mulVec]
  exact funext fun i ↦ (hf i a).trans (dotProduct_comm _ _)

private theorem exteriorSystems_aux_cyclic [Fintype E] [Fintype Θ]
    (A : Matrix R E (ZMod 2)) (I : Set E) (hi : ColumnBasis A I)
    (C : Fin d ≃ Θ) (H : Matrix R Θ (ZMod 2)) :
    chart A (H * incGap C) I hi = cycd C (chart A H I hi) := by
  apply ext_iff_mulVec.mpr
  intro a
  have eq : chart A (H * incGap C) I hi *ᵥ a = chart A H I hi *ᵥ (incGap C *ᵥ a) := by
    simp only [chart, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, mulVecLin_apply]
    rw [mulVec_mulVec]
  rw [eq, incGap, LinearMap.toMatrix'_mulVec]
  funext i
  let p := chart A H I hi i
  let σ := nextVertex C
  change (∑ j, p j * (a j + a (σ j))) = ∑ j, (p (σ.symm j) + p j) * a j
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [add_comm, ← Equiv.sum_comp σ (fun j ↦ p (σ.symm j) * a j)]
  simp

private theorem exteriorSystems_aux_readout [Fintype E] [Fintype Θ]
    (S : System E Θ) (U : BinarySpace E) (P : Bits E →ₗ[ZMod 2] Bits Θ)
    (hs : IsReadout S U P) (hp : PairMap U P) : EvenOutputs S ∧ PairGenerating S := by
  rw [exteriorSystems_aux_pair]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [← exteriorSystems_aux_split x, hs] at hx
    change ∑ i, Relations.marks E Θ x i = 0
    rw [hx.2]
    exact hp.1 _ hx.1
  -- In the column form of the readout criterion, a pin deletes its column.
  let K := Bits Θ × (Bits E ⧸ U)
  let _ : Fintype K := Fintype.ofFinite _
  let Q : Submodule (ZMod 2) K := (⊤ : BinarySpace Θ).prod ⊥
  let t : K →ₗ[ZMod 2] Bits Θ := LinearMap.fst _ _ _
  let m : Bits E →ₗ[ZMod 2] K := P.prod U.mkQ
  have enc : Terminal.Encodes U P Q t m := by
    refine ⟨?_,fun _ _ ↦ rfl,?_⟩
    · intro x
      change P x ∈ (⊤ : BinarySpace Θ) ∧ U.mkQ x = 0 ↔ x ∈ U
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨And.right, fun h ↦ ⟨trivial,h⟩⟩
    ext x
    rw [LinearMap.mem_ker,Submodule.mem_inf,LinearMap.mem_ker]
    change (P x,U.mkQ x) = (0,0) ↔ _
    rw [Prod.mk.injEq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,and_comm]
  intro Y
  have gen := Terminal.traceTransfer U P Q t m enc hp
    ((fun e ↦ m (Pi.single e 1)) '' Yᶜ) (Set.image_subset_range _ _)
  rw [enc.trace] at gen
  have eq : Relations.attainable S Y = (Pair.onSet U Yᶜ).map P := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨mem,off⟩ := PairRepair.mem_cut.mp hx
      rw [← exteriorSystems_aux_split x,hs] at mem
      refine ⟨_,Pair.mem_onSet.mpr ⟨mem.1,?_⟩,mem.2.symm⟩
      exact fun i hi y ↦ hi (off _ ⟨i,y,rfl⟩)
    rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hx
    refine ⟨Sum.elim x (P x),PairRepair.mem_cut.mpr ⟨(hs _ _).mpr ⟨mem,rfl⟩,?_⟩,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact by_contra fun ne ↦ sub (show i ∈ support x from ne) hi
  rwa [eq]

/-- Lemma D.51 (Exterior systems). There is a unique right side 𝒩 killing constants.
The vertex relation is an even graph on the row space of ℛ. At each column basis
its chart gives the pinned system. The chart bound gives error b₁(c), and on a
nonempty cyclic list the right side factors through gap incidence. -/
theorem exteriorSystems [Fintype E] [Fintype Θ] [Fintype R]
    (S : System E Θ) (hfree : Free S) (hinv : TranslationInvariant S)
    (ℛ : Matrix R E (ZMod 2)) (hrows : LinearIndependent (ZMod 2) ℛ.row)
    (hker : ∀ w, ℛ *ᵥ w = 0 ↔ Sum.elim w 0 ∈ S)
    (b₁ : ℕ → ℕ) (hb₁ : ThreeBasesBound b₁) :
    ∃ 𝒩 : Matrix R Θ (ZMod 2),
      Presents S ℛ 𝒩 ∧ (∀ 𝒩', Presents S ℛ 𝒩' → 𝒩' = 𝒩) ∧ 𝒩 *ᵥ 1 = 0 ∧
      (∀ y v, Sum.elim y v ∈ Sᵥ S ↔ ∃ z, y = ℛᵀ *ᵥ z ∧ v = 𝒩ᵀ *ᵥ z) ∧
      EvenOutputs (Sᵥ S) ∧
      (∃ P, IsReadout (Sᵥ S) (LinearMap.range ℛᵀ.mulVecLin) P) ∧
      (∀ I, CoordinateBasis (LinearMap.range ℛᵀ.mulVecLin) I ↔ ColumnBasis ℛ I) ∧
      (∀ I, ∀ hI : ColumnBasis ℛ I,
        let T := chart ℛ 𝒩 I hI
        HasChartRows (Sᵥ S) I T ∧ ∀ w a, Sum.elim w a ∈ pinTo S I ↔ w = T *ᵥ a) ∧
      (∀ c, (∀ I, ∀ hI : ColumnBasis ℛ I, spd (chart ℛ 𝒩 I hI) ≤ c) →
        AdmitsError (Sᵥ S) (b₁ c)) ∧
      ∀ (d : ℕ) (_ : 0 < d) (C : Fin d ≃ Θ), ∃ ℋ : Matrix R Θ (ZMod 2),
        𝒩 = ℋ * incGap C ∧
        (∀ w a, Sum.elim w a ∈ S ↔ ℛ *ᵥ w = ℋ *ᵥ (incGap C *ᵥ a)) ∧
        ∀ I, ∀ hI : ColumnBasis ℛ I, chart ℛ 𝒩 I hI = cycd C (chart ℛ ℋ I hI) := by
  obtain ⟨N, hp⟩ := exteriorSystems_aux_present S hfree ℛ hker
  have hn := (hp 0 1).mp hinv
  rw [mulVec_zero] at hn
  have hd := exteriorSystems_aux_dual S ℛ N hp
  have hj : Injective ℛᵀ.mulVecLin := by
    rw [mulVecLin_transpose]
    exact vecMul_injective_iff.mpr hrows
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hj)
  let P := Nᵀ.mulVecLin.comp L
  have readout : IsReadout (Sᵥ S) (LinearMap.range ℛᵀ.mulVecLin) P := by
    intro y v
    rw [hd]
    have ev (z : Bits R) : P (ℛᵀ.mulVecLin z) = Nᵀ *ᵥ z :=
      congrArg Nᵀ.mulVecLin (DFunLike.congr_fun hL z)
    constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨⟨z, rfl⟩, (ev z).symm⟩
    rintro ⟨⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl, ev z⟩
  have even : EvenOutputs (Sᵥ S) := by
    have he := (PairRepair.coeffBasics S Set.univ).2.1 hinv
    rw [PairRepair.coeff, Set.compl_univ, Set.image_empty, PairRepair.cut_empty] at he
    exact he
  have basis := exteriorSystems_aux_basis ℛ hj
  have charts := exteriorSystems_aux_chart S ℛ N hp
  refine ⟨N, hp, ?_, hn.symm, hd, even, ⟨P, readout⟩, basis, charts, ?_, ?_⟩
  · intro N' hp'
    apply ext_iff_mulVec.mpr
    intro a
    obtain ⟨w, hw⟩ := hfree a
    exact ((hp' w a).mp hw).symm.trans ((hp w a).mp hw)
  · intro c cost
    have allCharts (I) (hi : CoordinateBasis (LinearMap.range ℛᵀ.mulVecLin) I)
        (T) (ht : HasChartRows (Sᵥ S) I T) : spd T ≤ c := by
      have hb := (basis I).mp hi
      have he : T = chart ℛ N I hb := by
        apply Matrix.row_injective
        funext i
        obtain ⟨u, hu, su⟩ := ht i
        obtain ⟨v, hv, sv⟩ := (charts I hb).1 i
        rw [readout] at su sv
        have eq : u = v := congrArg Subtype.val (hi.1 (a₁ := ⟨u, su.1⟩)
          (a₂ := ⟨v, sv.1⟩) (hu.trans hv.symm))
        exact su.2.trans ((congrArg P eq).trans sv.2.symm)
      rw [he]
      exact cost I hb
    obtain ⟨T, U, Q, ht, hq, near⟩ := hb₁ c _ _ _ readout even allCharts
    have good := exteriorSystems_aux_readout T U Q ht hq
    exact ⟨T, good.1, good.2, near⟩
  intro d hd' C
  obtain ⟨H, eq⟩ := exteriorSystems_aux_gap C hd' N hn.symm
  refine ⟨H, eq, ?_, ?_⟩
  · intro w a
    rw [hp, eq, mulVec_mulVec]
  intro I hi
  rw [eq]
  exact exteriorSystems_aux_cyclic ℛ I hi C H

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
