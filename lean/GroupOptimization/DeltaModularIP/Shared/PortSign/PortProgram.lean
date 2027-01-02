import GroupOptimization.DeltaModularIP.Shared.PortSign.PortCharts
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

/-! # Computing common chart rules from redundant row generators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open OddPivot RecoverRegular
open scoped Classical

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

private theorem matchDim {ι : Type} {K L : Submodule ℚ (ι → ℚ)} {X : Set ι}
    (h : Matches X K L) : finrank ℚ K = finrank ℚ L := by
  have inv (x : ι → ℚ) : flip X (flip X x) = x := by
    funext i
    by_cases hi : i ∈ X <;> simp [flip,hi]
  let e : K ≃ₗ[ℚ] L :=
    { toFun := fun x ↦ ⟨flip X x,(h _).mp x.property⟩
      invFun := fun y ↦ ⟨flip X y,(h _).mpr (by rw [inv]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (inv x)
      right_inv := fun y ↦ Subtype.ext (inv y)
      map_add' := by
        intro x y
        ext i
        by_cases hi : i ∈ X <;> simp [flip,hi,add_comm]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i ∈ X <;> simp [flip,hi] }
  exact e.finrank_eq

private theorem selectRows {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    ∃ (p : Ω → ℕ) (H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .integerMatrix (H i)) ∧ ∀ i, Cap.Presents (H i) (Cap.rowSpace (A i)) := by
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := data
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  exact ⟨_,fun i ↦ independent (A i),mat.pickRows ids,fun i ↦ sameRows (A i)⟩

theorem makeRulesOf (c : (
    open Function in
    open Binary in
    ∀ {r n : ℕ} (A B : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n),
      valid A I → LinearIndependent ℚ (overQ B).row →
      (∃ X, Matches X (Cap.rowSpace A) (Cap.rowSpace B)) →
      valid B I ∧ ∀ X, Matches X (Cap.rowSpace A) (Cap.rowSpace B) ↔
        SignTable.Admits univ (rules I (chart A I) (chart B I)) (tag X))) (rc : (
    open Function in
    open Binary in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {I : ∀ i, Fin (r i) → Fin (n i)}
      {A B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ indices (I i)) →
      SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
      SP E (fun i ↦ SignTable.results (rules (I i) (A i) (B i))))) :
    open Function in
    open Binary in
    ∀ {Ω : Type} {E : Env Ω} {r s n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
      (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i))) →
      ∃ T : ∀ i, SignTable.labels (n i), SP E (fun i ↦ SignTable.results (T i)) ∧
        ∀ i X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ↔
          SignTable.Admits univ (T i) (tag X) := by
  intro Ω E r s n A B dim a b compatible
  obtain ⟨p,H,left,h⟩ := selectRows (A := A) a
  obtain ⟨q,G,right,g⟩ := selectRows (A := B) b
  have eq : p = q := by
    funext i
    obtain ⟨_,matchX⟩ := compatible i
    exact (h i).dim.symm.trans ((matchDim matchX).trans (g i).dim)
  subst q
  let I := fun i ↦ Normal.cols (h i).1
  have v (i) : valid (H i) (I i) := (Normal.unit (h i).1).ne_zero
  have common (i) := c (H i) (G i) (I i) (v i) (g i).1 (by
    rw [(h i).2,(g i).2]
    exact compatible i)
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := left
  have tr := mat.transposed dim
  have order : SP E (fun i ↦ indices (I i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (h i).1)
  have first := chartCode (H := H) order dim left v
  have second := chartCode (H := G) order dim right (fun i ↦ (common i).1)
  refine ⟨_,rc dim order first second,fun i X ↦ ?_⟩
  rw [← (h i).2,← (g i).2]
  exact (common i).2 X

end GroupOptimization.DeltaModularIP.Shared.PortSign

end

/-! # Compiling a common signing without prescribing the column signs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program

theorem locateOf (build : (
    ∀ {Ω : Type} {E : Env Ω} {r s n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
      (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i))) →
      ∃ T : ∀ i, SignTable.labels (n i), SP E (fun i ↦ SignTable.results (T i)) ∧
        ∀ i X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ↔
          SignTable.Admits univ (T i) (tag X))) (solve : (
    open OddPivot in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {T U : ∀ i, SignTable.labels (n i)},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ SignTable.results (T i)) → SP E (fun i ↦ SignTable.results (U i)) →
      (∀ i, ∃ X, SignTable.Admits univ (T i) (tag X) ∧ SignTable.Admits univ (U i) (tag X)) →
      ∃ X : ∀ i, Set (Fin (n i)), SP E (fun i ↦ .mask (X i).toFinset) ∧
        ∀ i, SignTable.Admits univ (T i) (tag (X i)) ∧ SignTable.Admits univ (U i) (tag (X i)))) :
    ∀ {Ω : Type} {E : Env Ω} {r s u v n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
      {C : ∀ i, Matrix (Fin (u i)) (Fin (n i)) ℤ}
      {D : ∀ i, Matrix (Fin (v i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
      SP E (fun i ↦ .integerMatrix (C i)) → SP E (fun i ↦ .integerMatrix (D i)) →
      (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ∧
        Matches X (Cap.rowSpace (C i)) (Cap.rowSpace (D i))) →
      ∃ X : ∀ i, Set (Fin (n i)), SP E (fun i ↦ .mask (X i).toFinset) ∧
        ∀ i, Matches (X i) (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ∧
          Matches (X i) (Cap.rowSpace (C i)) (Cap.rowSpace (D i)) := by
  intro Ω E r s u v n A B C D dim a b c d ex
  obtain ⟨T,code,ok⟩ := build (A := A) (B := B) dim a b
    fun i ↦ (ex i).imp (fun _ h ↦ h.1)
  obtain ⟨U,code',ok'⟩ := build (A := C) (B := D) dim c d
    fun i ↦ (ex i).imp (fun _ h ↦ h.2)
  obtain ⟨X,out,hx⟩ := solve (T := T) (U := U) dim code code' (fun i ↦
    (ex i).imp (fun X h ↦ ⟨(ok i X).mp h.1,(ok' i X).mp h.2⟩))
  exact ⟨X,out,fun i ↦ ⟨(ok i _).mpr (hx i).1,(ok' i _).mpr (hx i).2⟩⟩

private theorem appendCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {a : ∀ i, Fin (n i) → ℤ}
    (data : SP E (fun i ↦ .integerMatrix (T i))) (top : SP E (fun i ↦ .integerVector (a i))) :
    SP E (fun i ↦ .integerMatrix (append (T i) (a i))) := by
  refine (data.prepend top).congr fun _ ↦ congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.cases <;> rfl

private structure Task where
  n : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  T : Matrix (Fin r) (Fin n) ℤ
  a : Fin n → ℤ
  b : Fin n → ℤ
  Q : Matrix (Fin u) (Fin n) ℤ
  P : Matrix (Fin v) (Fin n) ℤ
  exists_sign : ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q) ∧
    Matches X (Cap.rowSpace (twin T a b)) (Cap.rowSpace P)

private def Task.dim (i : Task) := i.n + i.r + i.u + i.v
private def Task.src (i : Task) := request i.T i.a i.b i.Q i.P
private def Task.accept (i : Task) (y : Value) :=
  ∃ X, Matches X (Cap.rowSpace i.T) (Cap.rowSpace i.Q) ∧
    Matches X (Cap.rowSpace (twin i.T i.a i.b)) (Cap.rowSpace i.P) ∧ y = .mask X.toFinset

private theorem Task.words : Time Task.dim (fun i ↦ i.src.words) := by
  have n : Time Task.dim Task.n := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have r : Time Task.dim Task.r := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have u : Time Task.dim Task.u := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have v : Time Task.dim Task.v := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have row := (n.add n).add (.const 1)
  have mat := fun {p} (h : Time Task.dim p) ↦ ((h.mul row).add h).add (.const 1)
  have pair := fun {p q} (h : Time Task.dim p) (k : Time Task.dim q) ↦ (h.add k).add (.const 1)
  simp only [Task.src,request,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact pair (.const (Value.pair (.idx 1) (.rat 1)).words) (pair (n.add (.const 1))
    (pair (mat r) (pair row (pair row (pair (mat u) (mat v))))))

theorem makeRules :
    ∀ {Ω : Type} {E : Env Ω} {r s n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
      (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i))) →
      ∃ T : ∀ i, SignTable.labels (n i), SP E (fun i ↦ SignTable.results (T i)) ∧
        ∀ i X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ↔
          SignTable.Admits univ (T i) (tag X) := makeRulesOf charts ruleCode

theorem locate :
    ∀ {Ω : Type} {E : Env Ω} {r s u v n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
      {C : ∀ i, Matrix (Fin (u i)) (Fin (n i)) ℤ}
      {D : ∀ i, Matrix (Fin (v i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
      SP E (fun i ↦ .integerMatrix (C i)) → SP E (fun i ↦ .integerMatrix (D i)) →
      (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ∧
        Matches X (Cap.rowSpace (C i)) (Cap.rowSpace (D i))) →
      ∃ X : ∀ i, Set (Fin (n i)), SP E (fun i ↦ .mask (X i).toFinset) ∧
        ∀ i, Matches (X i) (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ∧
          Matches (X i) (Cap.rowSpace (C i)) (Cap.rowSpace (D i)) := locateOf makeRules equationCode

theorem program :
    ∃ (q : ICode) (d e : ℕ), ∀ {n r u v : ℕ} (T : Matrix (Fin r) (Fin n) ℤ)
      (a b : Fin n → ℤ) (Q : Matrix (Fin u) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ),
      (layout T a b).IsTotallyUnimodular → linked (dual (Cap.rowSpace T)) →
      Cap.rho (Cap.rowSpace Q) = 1 → Cap.rho (Cap.rowSpace P) = 1 →
      Cap.rowSpace Q ≤ Cap.rowSpace P →
      Binary.rowSpace T = Saturation.modTwo (Cap.rowSpace Q) →
      Binary.rowSpace (twin T a b) = Saturation.modTwo (Cap.rowSpace P) →
      Runs q d e (n + r + u + v) (request T a b Q P) (fun y ↦
        ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q) ∧
          Matches X (Cap.rowSpace (twin T a b)) (Cap.rowSpace P) ∧ y = .mask X.toFinset) := by
  let E := make Task.dim Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  have proc : Computes E Task.accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    have T := data.snd.fst
    have a := data.snd.snd.fst
    have b := data.snd.snd.snd.fst
    have both := data.snd.snd.snd.snd
    have twinData := appendCode (T := fun i : Task ↦ append i.T i.b) (a := Task.a)
      (appendCode (T := Task.T) (a := Task.b) T b) a
    obtain ⟨X,c,s⟩ := locate (A := Task.T) (B := Task.Q)
      (C := fun i ↦ twin i.T i.a i.b) (D := Task.P)
      data.fst T both.fst twinData both.snd Task.exists_sign
    exact ⟨_,c,fun i ↦ ⟨_,(s i).1,(s i).2,rfl⟩⟩
  obtain ⟨_,code,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := Task.dim) (src := Task.src)
    (h := Task.words) (accept := Task.accept) code ok
  refine ⟨q,d,e,?_⟩
  intro n r u v T a b Q P tu link c d' sub eq eq'
  exact run ⟨n,r,u,v,T,a,b,Q,P,layoutMatch T a b _ _ tu link c d' sub eq eq'⟩

end GroupOptimization.DeltaModularIP.Shared.PortSign

end
