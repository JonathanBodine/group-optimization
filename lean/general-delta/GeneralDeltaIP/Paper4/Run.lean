import GeneralDeltaIP.Paper4.Wing
import GeneralDeltaIP.Regularity.Lift

/-! # Compiling the bounded pruning loop -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Binary DisplayTree BinaryCode RecoverRegular
open scoped Classical

def finished {n m k : ℕ} (A : Tree n m k) (u : Fin m) (L : Rational n)
    (W : DisplayTree.Space n) (y : Value) :=
  ∃ (s : Actions k) (r a : ℕ) (H : Matrix (Fin r) (Fin n) ℤ)
    (B : Matrix (Fin a) (Fin n) (ZMod 2)),
    Trace A u L W s ∧ Cap.rowSpace H = A.follow u L s ∧ space B = A.follow u W s ∧
      y = .pair (record s) (.pair (capSource H) (SignTable.source B))

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a m k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)} {j : ∀ i, Fin (k i)}
    {L : ∀ i, Rational (n i)} {W : ∀ i, DisplayTree.Space (n i)}

theorem noCode (seed : Binary src (fun _ ↦ Seed.seed true)) :
    Binary src (fun _ ↦ .bit false) := Binary.map seed seed fun F _ ↦ Run.no F

private theorem stop (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (B i)))
    (ok : ∀ i l, (A i).meets (u i) l →
      clean (Cap.rowSpace (H i)) (space (B i)) (↑((A i).away (u i) l))) :
    Procedure src (fun i ↦ finished (A i) (u i) (Cap.rowSpace (H i)) (space (B i))) :=
  ((noCode arg.fst).pair (arg.pair bin)).result fun i ↦
    ⟨[],_,_,H i,B i,.done (ok i),rfl,rfl,rfl⟩

def Can (D t : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n r a m k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)},
    Binary src (fun i ↦ capSource (H i)) → Binary src (fun i ↦ SignTable.source (B i)) →
    Binary src (fun i ↦ (A i).encode) → Binary src (fun i ↦ .idx (u i).val) →
    (∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) →
    (∀ i, budget (Cap.rowSpace (H i)) (space (B i)) ≤ t) →
    Procedure src (fun i ↦ finished (A i) (u i) (Cap.rowSpace (H i)) (space (B i)))

private theorem resume {D t : ℕ} (ih : Can D t)
    (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (B i)))
    (tree : Binary src (fun i ↦ (A i).encode)) (ctr : Binary src (fun i ↦ .idx (u i).val))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D)
    (fuel : ∀ i, budget (Cap.rowSpace (H i)) (space (B i)) ≤ t + 1)
    (data : Binary src (fun i ↦ marks (A i) (u i) (Cap.rowSpace (H i)) (space (B i))))
    (ex : ∀ i, ∃ l, trouble (A i) (u i) (Cap.rowSpace (H i)) (space (B i)) l) :
    Procedure src (fun i ↦ finished (A i) (u i) (Cap.rowSpace (H i)) (space (B i))) := by
  obtain ⟨j,p,edge,pin,inc,fail⟩ := chooseWing (A := A) (u := u)
    (L := fun i ↦ Cap.rowSpace (H i)) (W := fun i ↦ space (B i)) arg.fst tree ctr data ex
  have mask := awayCode (A := A) (u := u) (j := j) arg.fst tree ctr edge
  obtain ⟨d,M,C,mat,cmp,em,ec⟩ := update (H := H) (B := B)
    (X := fun i ↦ (A i).away (u i) (j i)) (p := p) arg bin mask pin
  have next := ih (A := A) (u := u) (H := M) (B := C) mat cmp tree ctr
    (fun i ↦ by rw [em]; exact (decrease (fail i)).1.trans (cap i))
    (fun i ↦ by rw [em,ec]; exact Nat.le_of_lt_succ ((decrease (fail i)).2.2.trans_le (fuel i)))
  obtain ⟨_,run,ok⟩ := Procedure.iff_binary.mp next
  choose s r a H' B' trace eH eB eq using ok
  have data' := run.congr eq
  refine (((edge.pair pin).pair data'.fst).pair data'.snd).result fun i ↦ ?_
  have tail := trace i
  rw [em,ec] at tail
  exact ⟨(j i,p i)::s i,_,_,H' i,B' i,.more (inc i) (fail i) tail,
    by rw [eH,em]; rfl,by rw [eB,ec]; rfl,rfl⟩

theorem run (D t : ℕ) : Can D t := by
  induction t with
  | zero =>
    intro Ω src n r a m k H B A u arg bin tree ctr cap fuel
    refine stop (A := A) (u := u) (H := H) (B := B) arg bin fun i j _ ↦ ?_
    by_contra fail
    have lt := (decrease (choose_pin fail)).2.2.trans_le (fuel i)
    exact (Nat.not_lt_zero _ lt).elim
  | succ t ih =>
    intro Ω src n r a m k H B A u arg bin tree ctr cap fuel
    let V := fun i ↦ Cap.rowSpace (H i)
    let U := fun i ↦ space (B i)
    let badAt := fun i ↦ ∃ l, trouble (A i) (u i) (V i) (U i) l
    have data := marksCode D (A := A) (u := u) (H := H) (B := B) arg bin tree ctr cap
    have check := troubleCode (A := A) (u := u) (L := V) (W := U) arg.fst tree ctr data
    refine Procedure.branch (C := badAt) check ?_ ?_
    · exact resume (Ω := {i // badAt i}) (A := fun i ↦ A i.val) (u := fun i ↦ u i.val)
        (H := fun i ↦ H i.val) (B := fun i ↦ B i.val) ih
        (arg.pull Subtype.val) (bin.pull Subtype.val) (tree.pull Subtype.val) (ctr.pull Subtype.val)
        (fun i ↦ cap i.val) (fun i ↦ fuel i.val) (data.pull Subtype.val) (fun i ↦ i.property)
    · exact stop (Ω := {i // ¬ badAt i}) (A := fun i ↦ A i.val) (u := fun i ↦ u i.val)
        (H := fun i ↦ H i.val) (B := fun i ↦ B i.val)
        (arg.pull Subtype.val) (bin.pull Subtype.val)
        (fun i j inc ↦ Classical.byContradiction fun no ↦ i.property ⟨j,inc,no⟩)

theorem comparator {T : ∀ i, Matrix (Fin (a i)) (Fin (n i)) ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (cnt : Binary src (fun i ↦ .idx (n i))) (mat : Binary src (fun i ↦ .integerMatrix (T i)))
    (tu : ∀ i, (T i).IsTotallyUnimodular) :
    ∃ (d : Ω → ℕ) (B : ∀ i, Matrix (Fin (d i)) (Fin (n i)) (ZMod 2)),
      Binary src (fun i ↦ SignTable.source (B i)) ∧ ∀ i, space (B i) = Binary.rowSpace (T i) := by
  have both : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (B : Matrix (Fin d) (Fin (n i)) (ZMod 2)),
        y = BinaryCode.matrix B ∧ space B = Binary.rowSpace (T i)) := by
    refine Gain.Reading.Core.chooseAct seed (cnt.pair mat) fun _ data ↦ ?_
    obtain ⟨B,code,ok⟩ := saturatedCode 1 (H := T) data (fun i ↦ (tu_lift (tu i)).1)
    exact ⟨_,code,fun i ↦ ⟨_,B i,rfl,(ok i).trans (tu_lift (tu i)).2⟩⟩
  obtain ⟨_,code,ok⟩ := both
  choose d B eq span using ok
  exact ⟨d,B,seed.pair (cnt.pair (actCongr code eq)),span⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
