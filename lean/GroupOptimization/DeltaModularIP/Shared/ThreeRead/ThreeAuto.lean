import GroupOptimization.DeltaModularIP.Shared.RecoverGraph.GraphDistanceIP
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin
import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeCompile
import Mathlib.Data.Nat.Prime.Basic
import GroupOptimization.DeltaModularIP.Shared.Actual.Square

/-! # Recovering the comparison graph before computing a signed lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program BinaryCode Saturation RecoverRegular PathTest
open scoped Classical

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

variable {h b : ℕ} {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

private theorem recover (b : ℕ) (arg : Act E (fun i ↦ capSource (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ h) :
    Computes E (fun i ↦ RecoverGraph.output (modTwo (Cap.rowSpace (H i))) b
      (RecoverGraph.limit b)) := by
  have reduced : Computes E (fun i y ↦
      ∃ A : Matrix (Fin (overQ (H i)).rank) (Fin (n i)) (ZMod 2),
        y = matrix A ∧ space A = modTwo (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    obtain ⟨A,code,eq⟩ := saturatedCode h (H := H) data (fun i ↦ Cap.rho_le_iff.mp (cap i))
    exact ⟨_,code,fun i ↦ ⟨A i,rfl,eq i⟩⟩
  obtain ⟨_,data,spec⟩ := reduced
  choose A enc span using spec
  have binary := actCongr data enc
  have input : Act E (fun i ↦ SignTable.source (A i)) :=
    arg.fst.pair (arg.snd.fst.pair binary)
  have dim := (indexBound binary.len).add (indexBound arg.snd.fst)
  obtain ⟨q,d,e,run⟩ := RecoverGraph.recovery b
  refine subroutine (q := q) (d := d) (e := e) input dim fun i ↦ ?_
  rw [← span]
  exact run (A i)

private theorem positive (cp : (
    open Finset Matrix Module Function in
    open Binary Cap Actual Subdivision in
    open IP in
    ∀ h k, ∃ (q : ICode) (d e : ℕ),
      ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ h →
        distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
        Runs q d e (N + m + r) (StarCode.pack H a z) (result h k H))) (arg : Act E (fun i ↦ capSource (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ h)
    {m : Ω → ℕ} {a z : ∀ i, Fin (n i) → Fin (m i)}
    (graphCode : Act E (fun i ↦ graph (a i) (z i)))
    (near : ∀ i, Binary.codimSum (modTwo (Cap.rowSpace (H i)))
      (Subdivision.tension (ZMod 2) (a i) (z i)) ≤ RecoverGraph.limit b) :
    Computes E (fun i ↦ answer h b (H i)) := by
  have selected : Act E (fun i ↦ .integerMatrix (independent (H i))) := by
    refine mapAct arg.fst arg.snd.snd fun F data ↦ ?_
    have mat : SP F (fun i ↦ .mat (overQ (H i))) := data
    exact mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))
  have input : Act E (fun i ↦ StarCode.pack (independent (H i)) (a i) (z i)) :=
    graphCode.fst.pair (selected.pair graphCode.snd)
  have dim := ((indexBound arg.snd.fst).add (indexBound graphCode.fst)).add
    (indexBound selected.len)
  obtain ⟨q,d,e,run⟩ := cp h (RecoverGraph.limit b)
  have proc : Computes E (fun i ↦ result h (RecoverGraph.limit b) (independent (H i))) := by
    refine subroutine (q := q) (d := d) (e := e) input dim fun i ↦ ?_
    refine run _ _ _ (sameRows _).1 ?_ ?_
    · rw [(sameRows _).2]
      exact cap i
    rw [(sameRows _).2]
    exact (Binary.distance_le_codimSum _ _).trans (near i)
  obtain ⟨out,code,ok⟩ := proc
  refine ⟨_,(Act.bool arg.snd.fst true).pair code,fun i ↦ .inr ⟨out i,?_,rfl⟩⟩
  simpa only [result,(sameRows _).2] using ok i

private theorem solve (cp : (
    open Finset Matrix Module Function in
    open Binary Cap Actual Subdivision in
    open IP in
    ∀ h k, ∃ (q : ICode) (d e : ℕ),
      ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ h →
        distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
        Runs q d e (N + m + r) (StarCode.pack H a z) (result h k H))) (b : ℕ) (arg : Act E (fun i ↦ capSource (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ h) :
    Computes E (fun i ↦ answer h b (H i)) := by
  obtain ⟨out,code,ok⟩ := recover b arg cap
  let C := fun i ↦ out i ≠ noResult
  have shape (i) : ∃ v, out i = .pair (.bit (decide (C i))) v := by
    rcases ok i with ⟨_,eq⟩|⟨_,_,_,_,eq⟩
    · exact ⟨.bit false,by rw [decide_eq_false (show ¬ C i from fun h ↦ h eq)]; exact eq⟩
    have yes : C i := by simp [C,eq,noResult,withResult]
    exact ⟨_,by rw [decide_eq_true yes]; exact eq⟩
  choose v enc using shape
  refine branchAct (C := C) (actCongr code enc).fst ?_ ?_
  · have got (i : {i // C i}) : ∃ (p : ℕ) (a z : Fin (n i.val) → Fin p),
        Binary.codimSum (modTwo (Cap.rowSpace (H i.val)))
          (Subdivision.tension (ZMod 2) a z) ≤ RecoverGraph.limit b ∧
        out i.val = withResult (graph a z) := (ok i.val).resolve_left fun bad ↦ i.property bad.2
    choose m a z near eq using got
    exact positive cp (actOn arg C) (fun i ↦ cap i.val)
      (a := a) (z := z) (actCongr (actOn code C) eq).snd near
  refine ⟨_,actOn code (fun i ↦ ¬ C i),fun i ↦ .inl ?_⟩
  rcases ok i.val with no|⟨_,_,_,_,eq⟩
  · exact no
  exact (i.property (by simp [C,eq,noResult,withResult])).elim

private structure Task (h : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.rho (Cap.rowSpace H) ≤ h

private def Task.dim (i : Task h) := i.r + i.n
private def Task.src (i : Task h) := capSource i.H
private def Task.accept (b : ℕ) (i : Task h) := answer h b i.H

private theorem Task.words : Time (@Task.dim h) (fun i ↦ i.src.words) := by
  have r : Time (@Task.dim h) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.dim h) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  simp only [Task.src,capSource,OddPivot.input,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)

theorem autoOf (cp : (
    open Finset Matrix Module Function in
    open Binary Cap Actual Subdivision in
    open IP in
    ∀ h k, ∃ (q : ICode) (d e : ℕ),
      ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ h →
        distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
        Runs q d e (N + m + r) (StarCode.pack H a z) (result h k H))) :
    open Finset Matrix Module Function in
    open Binary Cap Actual Subdivision in
    ∀ h b, ∃ (q : ICode) (d e : ℕ),
      ∀ {r N : ℕ} (H : Matrix (Fin r) (Fin N) ℤ), rho (Cap.rowSpace H) ≤ h →
        Runs q d e (r+N) (RecoverRegular.capSource H) (answer h b H) := by
  intro h b
  let E := make (@Task.dim h) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := solve cp b (H := @Task.H h) arg Task.cap
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim h) (src := Task.src)
    (h := Task.words) (accept := Task.accept b) data ok
  exact ⟨q,d,e,fun {_ _} H cap ↦ run ⟨_,_,H,cap⟩⟩

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end

/-! # Exact signed incidence determinants and their normalized magnitudes -/

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Matrix Module Actual Gain.Reading Cap Saturation

/-- The binary rank loss forces a divisor equal to the signed determinant bound. -/
theorem signedDet :
    open Finset Function in
    open Binary Subdivision in
    open scoped Classical in
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ),
      (∀ i, Gain.Reading.Simple (A i)) → A.det ≠ 0 →
      A.det.natAbs = 2 ^ (m - (A.map (Int.castRingHom (ZMod 2))).rank) := by
  intro m A simple nz
  refine le_antisymm (squareBound A simple) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ?_)
  let U := Binary.rowSpace A
  have rows (i : Fin m) : (fun j ↦ (A i j : ZMod 2)) ∈ U :=
    Submodule.subset_span ⟨i,rfl⟩
  have dim := U.finrank_le
  rw [finrank_pi] at dim
  have dvd := pow_two_dvd_det A U rows (Nat.sub_add_cancel dim).le
  rw [rank_eq_finrank_span_row]
  simpa using! Int.natAbs_dvd_natAbs.mpr dvd

theorem powers :
    open Finset Function in
    open Binary Subdivision in
    open scoped Classical in
    ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ),
      (∀ i, Gain.Reading.Simple (A i)) → Gain.Reading.grounded A →
        LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col ∧ dyadic (readings ℚ A) := by
  intro N m A simple root
  have pres := presents_transpose A (readingRank (inverse A simple root).1 ℚ)
  have eq : readings ℚ A = Cap.rowSpace Aᵀ := by
    rw [Cap.rowSpace,transpose_map,row_transpose,readings]
  refine ⟨by simpa only [transpose_map,row_transpose] using pres.1,?_⟩
  rw [eq]
  intro d hd
  rw [pres.spectrum_eq] at hd
  obtain ⟨nz,I,rfl⟩ := hd
  have nonzero := (normalized_ne_zero_iff Aᵀ I).mp nz
  have dvd : normalized Aᵀ I ∣ magnitude Aᵀ I :=
    Dvd.intro_left _ (content_mul_normalized Aᵀ I)
  rw [magnitude,← transpose_submatrix,det_transpose] at nonzero dvd
  rw [signedDet (A.submatrix I id) (fun i ↦ simple (I i))
    (Int.natAbs_ne_zero.mp nonzero)] at dvd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,hk⟩

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

/-! # Three labels touch at most six vertices in any graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

open StarRepair

variable {N m r p h k q : ℕ}

theorem small :
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      ∀ w ∈ tests L, w ∈ dual L ∧ (touches a z w).card ≤ 6 := by
  rintro N m a z L _ ⟨mem,i,j,k,rfl⟩
  refine ⟨mem,?_⟩
  let S : Finset (Fin N) := {i,j,k}
  have size : S.card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  have sub : touches a z (relation i j k) ⊆ S.image a ∪ S.image z := by
    intro v hv
    obtain ⟨_,e,h,nz⟩ := mem_filter.mp hv
    have he : e ∈ S := by
      by_contra out
      simp only [S,mem_insert,mem_singleton,not_or] at out
      exact nz (by simp [relation,out.1,out.2.1,out.2.2])
    rcases h.2 with eq|eq
    · exact mem_union_left _ (mem_image.mpr ⟨e,he,eq⟩)
    exact mem_union_right _ (mem_image.mpr ⟨e,he,eq⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans size) (card_image_le.trans size)))

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end
