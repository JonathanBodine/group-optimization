import GroupOptimization.DeltaModularIP.Shared.Actual.Square
import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestStitch

/-! # A grounded lift on actual vertices preserving all specified relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open StarRepair Subdivision

theorem lift :
    ∀ {N m D k d : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ))
      (R : Set (Fin N → ℚ)), rho L ≤ D →
      distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      (∀ r ∈ R, r ∈ dual L ∧ (touches a z r).card ≤ d) →
      let t := ForestLift.editBound D k
      let q := defectBound D k + d*t
      ∃ (p : ℕ) (s : Fin p → Fin m) (B : Matrix (Fin N) (Fin p) ℤ),
        Injective s ∧ Exact a z s B ∧ Solution L R B (t + q) q := by
  intro N m D k d a z L R cap close relation
  obtain ⟨S,M,small,mark,dist⟩ := ForestLift.comparison a z L cap close
  obtain ⟨A,simple,hit,space,err⟩ := Actual.convert a z S M mark
  rw [← space] at dist
  have cmp := (distance_triangle (modTwo L) (tension (ZMod 2) a z)
    (readings (ZMod 2) A)).trans (Nat.add_le_add close ((distance_comm _ _).trans_le
      (err.trans small)))
  have defect : Defect A (defectBound D k) := compareRanks L A cap dist cmp
  have sparse (r) (hr : r ∈ R) : r ∈ dual L ∧ thin A r d :=
    ⟨(relation r hr).1,le_trans ((Actual.restrict (p := 0) a z S A hit).1 r) (relation r hr).2⟩
  obtain ⟨p,s,inj,ok⟩ := repair A L R simple dist defect sparse
  exact ⟨p,s,A.submatrix id s,inj,(Actual.restrict a z S A hit).2 s ok.simple ok.root,ok⟩

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Computing the preliminary signed readings on the original vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Binary Cap Saturation Gain.Reading GroupSFM GroupSFM.Machine StarRepair Subdivision
open scoped Classical

theorem findSigned :
    open Finset Module Function in
    open GroupConstrainedIP IP in
    ∀ (D k : ℕ) {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ} [∀ i, Nonempty (Fin (m i))]
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)},
      SP E (fun i ↦ StarCode.pack (H i) (a i) (z i)) →
      (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
      (∀ i, distance (modTwo (Cap.rowSpace (H i))) (tension (ZMod 2) (a i) (z i)) ≤ k) →
      ∃ A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ,
        SP E (fun i ↦ raw (A i)) ∧ ∀ i, Preliminary D k (Cap.rowSpace (H i)) (a i) (z i) (A i) := by
  intro D k Ω E N m r _ H a z src cap close
  let c := D * budget D k
  let S := fun i ↦ StarCode.sequence (H i) (a i) (z i) c 4
  let X := fun i ↦ StarCode.charts (H i) (a i) (z i) (S i)
  have atlas (i : Ω) : Atlas (Cap.rowSpace (H i)) (a i) (z i) (S i) (X i) c :=
    StarCode.charts_ok (H i) (a i) (z i) (cap i) (close i) 4
  have built := StarCode.buildCharts c 4 src
  have masks := fun j ↦ (built.2 j).1
  have charts := fun j ↦ (built.2 j).2
  obtain ⟨T,P,known,edges,sector⟩ := ForestCode.sectorCode src masks (fun i ↦ (atlas i).apart)
  let M := fun i ↦ ForestCode.stitch (a i) (z i) (S i) (X i) (T i) (P i)
  have compiled : SP E (fun i ↦ StarCode.makeChart (M i)) :=
    ForestCode.stitchCode src masks charts known edges
  have result (i) := ForestCode.stitch_ok (a i) (z i) (Cap.rowSpace (H i))
    (cap i) (close i) (atlas i) (sector i)
  choose A simple hit space err col using fun i ↦
    realize (a i) (z i) (removed (S i)) (M i) (result i).1
  refine ⟨A,?_,?_⟩
  · have columns : SP E (fun i ↦ .mat (overQ (A i))ᵀ) := by
      refine compiled.congr fun i ↦ ?_
      rw [← col i]
      rfl
    exact src.fst.both (columns.transposed src.snd.snd.fst.len)
  intro i
  have near : distance (Cap.rowSpace (H i)) (readings ℚ (A i)) ≤ ForestLift.editBound D k := by
    rw [space i]
    exact (result i).2
  have cmp := (distance_triangle (modTwo (Cap.rowSpace (H i))) (tension (ZMod 2) (a i) (z i))
    (readings (ZMod 2) (A i))).trans (Nat.add_le_add (close i) ((distance_comm _ _).trans_le
      ((err i).trans (atlas i).total)))
  exact ⟨simple i,near,compareRanks _ _ (cap i) near cmp,removed (S i),hit i⟩

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Uniform deterministic signed lift with rational input relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open IP StarRepair Subdivision

private theorem positive {D k d : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Input D k d}
    (arg : Act E (fun i ↦ (I i).src)) (pos : ∀ i, 0 < (I i).r) :
    Computes E (fun i ↦ (I i).accept) := by
  let _ : ∀ i, Nonempty (Fin (I i).m) :=
    fun i ↦ vertexPositive (I i).H (I i).a (I i).full (pos i)
  have seed := eqSeed arg.fst.snd.fst (fun i ↦ (I i).full) pos
  refine Core.chooseAct seed arg fun F data ↦ ?_
  obtain ⟨A,rawA,pre⟩ := findSigned D k data.fst (fun i ↦ (I i).cap) (fun i ↦ (I i).close)
  obtain ⟨p,s,sel,out⟩ := filterList rawA data.snd (fun i ↦ (pre i).simple)
  exact ⟨_,out,fun i ↦ finishList (I i).H (I i).a (I i).z (I i).B (A i)
    (I i).support (pre i) (s i) (sel i)⟩

theorem liftProgram :
    ∀ (D k d : ℕ), ∃ (q : ICode) (f g : ℕ),
      ∀ {N m r b : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
        (a z : Fin N → Fin m) (B : Fin b → Fractions N),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ D →
        distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k → allowed d H a z B →
        Runs q f g (N + m + r + b) (problem H a z B) (correct D k d H a z B) := by
  intro D k d
  let Ω := Input D k d
  let E := make (@Input.size D k d) Input.src Input.words
  have arg : Act E Input.src := Act.arg _ rfl
  let C := fun i : Ω ↦ i.r = 0
  have proc : Computes E Input.accept := by
    have mat := arg.fst.snd.fst
    refine branchAct (C := C) mat.len.empty ?_ ?_
    · exact ⟨_,actOn (mat.pair mat) C,fun i ↦
        emptyLift i.val.H i.val.a i.val.z i.val.B i.property⟩
    exact positive (I := fun i : {i // ¬ C i} ↦ i.val)
      (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,f,g,run⟩ := Act.finish (N := @Input.size D k d) (src := Input.src)
    (h := Input.words) (accept := Input.accept) data ok
  exact ⟨q,f,g,fun {_ _ _ _} H a z B full cap close good ↦
    run ⟨_,_,_,_,H,a,z,B,full,cap,close,good⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Actual

end
