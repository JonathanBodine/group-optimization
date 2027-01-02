import GroupOptimization.DeltaModularIP.Shared.BinaryCode.BinaryAffine
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignRegular

/-! # Correctness of one row of the reconstructed signing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem pairSuffices :
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
      (x y : Fin n → ℤ), Signs S x → Signs S y → (stack B x).IsTotallyUnimodular →
      (Local B S y ↔ (stack B y).IsTotallyUnimodular) := pairSuffices_of masked pairRatio

theorem reply_ok :
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)),
      Signs S (choose B S) ∧ ((∃ x, Signs S x ∧ (stack B x).IsTotallyUnimodular) →
        (stack B (choose B S)).IsTotallyUnimodular) := by
  intro r n B S
  refine ⟨signs_write _ _,?_⟩
  rintro ⟨x,hx,tu⟩
  have exists_admit : ∃ v, Admits S (Test B S) v := by
    obtain ⟨v,eq⟩ := exists_write hx
    refine ⟨v,(relative B S v).mp ?_⟩
    rw [eq]
    exact fun a _ b _ _ ↦ masked _ tu _ a b
  have iff := equations_ok S (Test B S) exists_admit
  apply (pairSuffices B S x _ hx (signs_write _ _) tu).mp
  apply (relative B S _).mpr
  apply (iff _).mpr
  apply BinaryCode.affine
  obtain ⟨v,hv⟩ := exists_admit
  exact ⟨v,(iff v).mp hv⟩

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Reconstructing the signing one row at a time -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Matrix Finset
open scoped Classical

variable {r n : ℕ}

private theorem fill_row (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (x : Fin n → ℤ)
    (j : Fin r) : fill B i x j = if j = i then x else B j := rfl

private theorem fill_tu (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (x : Fin n → ℤ)
    (tu : (stack B x).IsTotallyUnimodular) : (fill B i x).IsTotallyUnimodular := by
  let f : Fin r → Fin (r+1) := fun j ↦ if j = i then 0 else j.succ
  have eq : fill B i x = (stack B x).submatrix f id := by
    ext k j
    by_cases h : k = i <;> simp [fill,f,h] <;> rfl
  rw [eq]
  exact tu.submatrix _ _

theorem stages_of (extensible : (
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin r) (Fin n) ℤ)
      (i : Fin r), Signable A → Matches A B i.val → B.IsTotallyUnimodular →
      ∃ x, Signs (BinaryCode.nz (A i)) x ∧ (stack B x).IsTotallyUnimodular)) :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (t : ℕ),
      Matches A (stage A t) t ∧ (Signable A → (stage A t).IsTotallyUnimodular) := by
  intro r n A t
  induction t with
  | zero =>
    rw [stage]
    constructor
    · intro i j
      simp
    rintro ⟨B,tu,_⟩
    have eq : (Matrix.of fun i j ↦ if False then B i j else 0) = 0 := by
      ext
      simp
    rw [← eq]
    exact maskRows tu (fun _ ↦ False)
  | succ t ih =>
    rw [stage]
    by_cases h : t < r
    · rw [dite_eq_left h]
      let i : Fin r := ⟨t,h⟩
      obtain ⟨signs,good⟩ := reply_ok (stage A t) (BinaryCode.nz (A i))
      constructor
      · intro j
        by_cases eq : j = i
        · subst j
          simpa [fill_row,i] using signs
        have ne : j.val ≠ t := fun e ↦ eq (Fin.ext e)
        have lt : j.val < t + 1 ↔ j.val < t := by omega
        simpa [fill_row,show j ≠ ⟨t,h⟩ from eq,lt] using ih.1 j
      intro ok
      exact fill_tu _ _ _ (good (extensible A _ i ok ih.1 (ih.2 ok)))
    rw [dite_eq_right h]
    refine ⟨fun i ↦ ?_,ih.2⟩
    have lt : i.val < t := by omega
    simpa [lt,Nat.lt_succ_of_lt lt] using ih.1 i

theorem stage_bound (h : (
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (t : ℕ),
      Matches A (stage A t) t ∧ (Signable A → (stage A t).IsTotallyUnimodular))) (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (t : ℕ) (i : Fin r) (j : Fin n) : |stage A t i j| ≤ 1 := by
  have sign := (h A t).1 i j
  by_cases hit : j ∈ (if i.val < t then BinaryCode.nz (A i) else ∅)
  · rw [ite_eq_left hit] at sign
    exact sign.le
  rw [ite_eq_right hit] at sign
  rw [sign,abs_zero]
  decide

theorem signing_of (h : (
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (t : ℕ),
      Matches A (stage A t) t ∧ (Signable A → (stage A t).IsTotallyUnimodular))) :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      (signed A).map (Int.castRingHom (ZMod 2)) = A ∧
      (∀ i j, |signed A i j| ≤ 1) ∧ (Signable A ↔ (signed A).IsTotallyUnimodular) := by
  intro r n A
  have eq : (signed A).map (Int.castRingHom (ZMod 2)) = A := by
    ext i j
    change (stage A r i j : ZMod 2) = A i j
    have sign := (h A r).1 i j
    rw [ite_eq_left i.isLt] at sign
    by_cases zero : A i j = 0
    · have e : stage A r i j = 0 := by simpa [BinaryCode.nz,zero] using sign
      simp [zero,e]
    have one : A i j = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ zero
    have unit : |stage A r i j| = 1 := by simpa [BinaryCode.nz,zero] using sign
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp unit with val|val <;>
      simp [val,one,show (-1 : ZMod 2) = 1 by decide]
  exact ⟨eq,stage_bound h A r,(h A r).2,fun tu ↦ ⟨signed A,tu,eq⟩⟩

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Reading the signs from the computed binary solution -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem writeCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i))} {v : ∀ i, Fin (n i) → ZMod 2}
    (live : SP E (fun i ↦ .mask (S i))) (bits : SP E (fun i ↦ BinaryCode.vector (v i))) :
    SP E (fun i ↦ .integerVector (write (S i) (v i))) := by
  refine live.len.vector fun D l j ↦ ?_
  have neg := (bits.pull l).get (i := fun u ↦ u.2) j
  have sign := neg.ite (Run.oneQ D).negQ (Run.oneQ D)
  refine (((live.pull l).mem j).ite sign (Run.zeroQ D)).congr fun i ↦ ?_
  simp only [write]
  split_ifs <;> simp_all only [not_not,Int.cast_zero,Int.cast_one,Int.cast_neg]

theorem replyCode :
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Finset (Fin (n i))}
      {T : ∀ i, labels (n i)}, SP E (fun i ↦ marks (S i)) → SP E (fun i ↦ results (T i)) →
      SP E (fun i ↦ .integerVector (reply (S i) (T i))) := by
  intro Ω E n S T live data
  exact writeCode live (BinaryCode.affineCode live.len (equationsCode live data))

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Tabulating pair tests and computing the chosen signs -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)}

private theorem testCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ .integerMatrix (B i)))
    (live : Binary src (fun i ↦ marks (S i)))
    (left : Binary src (fun i ↦ .idx (a i).val))
    (right : Binary src (fun i ↦ .idx (b i).val)) (t : ZMod 2) :
    Binary src (fun i ↦ .bit (decide (Test (B i) (S i) (a i) (b i) t))) := by
  have width : Binary src (fun i ↦ .idx (n i)) := Binary.map seed live fun _ h ↦ h.len
  refine testTU (A := fun i ↦ trial (B i) (S i) (a i) (b i) t) width ?_
  exact Binary.map seed (mat.pair (live.pair (left.pair right))) fun _ h ↦
    trialCode t h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd

private theorem rowCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ .integerMatrix (B i)))
    (live : Binary src (fun i ↦ marks (S i)))
    (left : Binary src (fun i ↦ .idx (a i).val)) :
    Binary src (fun i ↦ .vec (n i) fun j ↦
      .pair (.bit (decide (Test (B i) (S i) (a i) j 0)))
        (.bit (decide (Test (B i) (S i) (a i) j 1)))) := by
  have width : Binary src (fun i ↦ .idx (n i)) := Binary.map seed live fun _ h ↦ h.len
  refine Binary.tab width ?_
  let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have check := testCode (b := fun i ↦ i.2) (d.fst.seq (seed.pull Sigma.fst))
    (d.fst.seq (mat.pull Sigma.fst)) (d.fst.seq (live.pull Sigma.fst))
    (d.fst.seq (left.pull Sigma.fst)) d.snd
  exact (check 0).pair (check 1)

theorem chooseCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ .integerMatrix (B i)))
    (live : Binary src (fun i ↦ marks (S i))) :
    Binary src (fun i ↦ .integerVector (choose (B i) (S i))) := by
  have width : Binary src (fun i ↦ .idx (n i)) := Binary.map seed live fun _ h ↦ h.len
  have table : Binary src (fun i ↦ results (Test (B i) (S i))) := by
    unfold results
    refine Binary.tab width ?_
    let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
    have row := rowCode (a := fun i ↦ i.2) (d.fst.seq (seed.pull Sigma.fst))
      (d.fst.seq (mat.pull Sigma.fst)) (d.fst.seq (live.pull Sigma.fst)) d.snd
    exact row
  exact Binary.map seed (live.pair table) fun _ h ↦
    replyCode (T := fun i ↦ Test (B i) (S i)) h.fst h.snd

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Adding one signed row at each iteration -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem stages :
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (t : ℕ),
      Matches A (stage A t) t ∧ (Signable A → (stage A t).IsTotallyUnimodular) := stages_of canExtend

theorem signing :
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      (signed A).map (Int.castRingHom (ZMod 2)) = A ∧
      (∀ i j, |signed A i j| ≤ 1) ∧ (Signable A ↔ (signed A).IsTotallyUnimodular) := signing_of stages

private theorem fillCode {D : Env Ω}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {x : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (r i)}
    (data : SP D (fun i ↦ .integerMatrix (B i))) (key : SP D (fun i ↦ .idx (j i).val))
    (value : SP D (fun i ↦ .integerVector (x i))) :
    SP D (fun i ↦ .integerMatrix (fill (B i) (j i) (x i))) := by
  refine data.len.vec fun _ l t ↦ ?_
  have old := (data.pull l).get (i := fun i ↦ i.2) t
  refine ((t.eqFin (key.pull l)).ite (value.pull l) old).congr fun i ↦ ?_
  change _ = Value.integerVector (if i.2 = j i.1 then x i.1 else B i.1 i.2)
  split <;> rfl

theorem signedCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (width : Binary src (fun i ↦ .idx (n i)))
    (data : Binary src (fun i ↦ BinaryCode.matrix (A i))) :
    Binary src (fun i ↦ .integerMatrix (signed (A i))) := by
  let v := fun i t ↦ Value.integerMatrix (stage (A i) t)
  have count : Binary src (fun i ↦ .idx (r i)) := Binary.map seed data fun _ h ↦ h.len
  have init : Binary src (fun i ↦ v i 0) := by
    refine Binary.map seed (count.pair width) fun _ h ↦ ?_
    refine h.fst.vec fun _ l _ ↦ ?_
    refine (h.snd.pull l).vector fun F _ _ ↦ ?_
    exact (Run.zeroQ F).congr fun _ ↦ by simp [stage]
  refine Binary.loop (v := v) count init ?_ ?_
  · exact ternaryTime ((indexBound count).pull Sigma.fst) ((indexBound width).pull Sigma.fst)
      (fun i ↦ stage_bound stages _ _)
  let arg := Binary.arg (fun i : Steps r ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) (v i.1 i.2.val))
  have unit := arg.fst.seq (seed.pull Sigma.fst)
  have mat := arg.fst.seq (data.pull Sigma.fst)
  let S := fun i : Steps r ↦ BinaryCode.nz (A i.1 i.2)
  let B := fun i : Steps r ↦ stage (A i.1) i.2.val
  have live : Binary _ (fun i ↦ marks (S i)) :=
    Binary.map unit (mat.pair arg.snd.fst) fun _ h ↦
      BinaryCode.supportCode ((h.fst).get (i := fun i ↦ i.2) h.snd)
  have chosen := chooseCode (B := B) unit arg.snd.snd live
  refine (Binary.map unit (arg.snd.pair chosen) fun _ h ↦
    fillCode (B := B) (j := fun i ↦ i.2) h.fst.snd h.fst.fst h.snd).congr fun i ↦ ?_
  simp only [v,stage,dite_eq_left i.2.isLt]
  rfl

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Signing and recognizing arbitrary binary presentations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem witness_ok :
    open BinaryCode in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Binary.Regular (space A) ↔ Realizes (space A) (witness A) := witness_ok_of signing

theorem outputCode (arg : Binary src (fun i ↦ source (A i))) :
    Binary src (fun i ↦ output (A i)) := by
  have signedMat := signedCode arg.fst arg.snd.fst arg.snd.snd
  have check := testTU arg.snd.fst signedMat
  refine ((check.congr (z := fun i ↦ .bit (decide (Signable (A i)))) ?_).pair signedMat)
  intro i
  simp only [(signing (A i)).2.2]

theorem answerCode (arg : Binary src (fun i ↦ source (A i))) :
    Binary src (fun i ↦ answer (A i)) := by
  have rows : Binary src (fun i ↦ BinaryCode.matrix (BinaryCode.basis (A i))) :=
    Binary.map arg.fst arg.snd fun _ h ↦ (BinaryCode.basisCode h.fst h.snd).2.2
  have h := outputCode (A := fun i ↦ BinaryCode.basis (A i))
    (arg.fst.pair (arg.snd.fst.pair rows))
  refine h.congr fun i ↦ ?_
  simp only [output,answer,witness,atBasis (A i)]

structure Request where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) (ZMod 2)

def Request.dim (u : Request) := u.r + u.n
def Request.data (u : Request) := source u.A

theorem finish {y : Request → Value} (code : Binary Request.data y) :
    ∃ (q : ICode) (d e : ℕ), ∀ u : Request,
      Runs q d e u.dim u.data (fun z ↦ z = y u) := by
  have time : Time Request.dim (fun u ↦ size u.data) :=
    sourceTime (A := Request.A) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
      (Small.base.mono fun _ ↦ Nat.le_add_left ..)
  have words : Time Request.dim (fun u ↦ u.data.words) :=
    time.mono fun _ ↦ Nat.le_add_right ..
  have proc : Certificates.Act (Certificates.make Request.dim Request.data words) y :=
    code.rescale time
  exact Certificates.Act.finish proc (accept := fun u z ↦ z = y u) (fun _ ↦ rfl)

theorem recognition :
    open BinaryCode in
    ∃ (q : ICode) (d e : ℕ),
      ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
        Runs q d e (r+n) (source A) (fun z ↦ z = answer A) := by
  have arg : Binary Request.data Request.data := Certificates.Act.arg _ rfl
  obtain ⟨q,d,e,run⟩ := finish (answerCode (A := Request.A) arg)
  exact ⟨q,d,e,fun {_ _} A ↦ run ⟨_,_,A⟩⟩

end GroupOptimization.DeltaModularIP.Shared.SignTable

end
