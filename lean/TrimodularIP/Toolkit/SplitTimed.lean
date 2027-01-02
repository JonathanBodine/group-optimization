import TrimodularIP.Toolkit.SplitMachine

/-! # A single literal-free machine for Lemma 2.2(b) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}
open Representatives Sites Circuits RepresentativeCode
variable {p k : ℕ} {S U : Finset (Fin n)}

open Program

/-- The class count is the length of a vector of rational ones. -/
def splitSource (A : Mat ℤ m n) (S : Finset (Fin n)) (p : ℕ) :=
  Value.pair (.integerMatrix A) (.pair (.mask S) (.fractions (integralCost (1 : Vec ℤ p))))

def splitOutput (A : Mat ℤ m n) (S : Finset (Fin n)) (p : ℕ) (y : Value) :=
  ∃ C : Fin p → Finset (Fin n), y = .vec p (fun j ↦ .mask (C j)) ∧ Partitions A S p C

structure SplitRequest where
  m : ℕ
  n : ℕ
  p : ℕ
  A : Mat ℤ m n
  S : Finset (Fin n)
  small : p = 2 ∨ p = 3
  valid : SplitInput A S p

theorem timedSplit :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (A : Mat ℤ m n) (S : Finset (Fin n)) (p : ℕ),
      A.IsTotallyUnimodular → (p = 2 ∨ p = 3) →
      IntegralOn (null A) ((p : ℝ)⁻¹ • marks S) →
      Runs q d e (m+n) (splitSource A S p) (splitOutput A S p) := by
  let N := fun i : SplitRequest ↦ i.m + i.n
  let src := fun i : SplitRequest ↦ splitSource i.A i.S i.p
  have h : Time N (fun i ↦ (src i).words) := by
    have hm : Time N SplitRequest.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N SplitRequest.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have hp : Time N SplitRequest.p := (Small.const 3).mono fun i ↦ by
      have := i.small; omega
    have row := (hn.add hn).add (.const 1)
    have mat := ((hm.mul row).add hm).add (.const 1)
    have cnt := (hp.add hp).add (.const 1)
    have cls := (cnt.add cnt).add (.const 1)
    simp only [src,splitSource,Value.integerMatrix,Value.words,Value.integerVector,
      Value.rats_words,Value.fractions,Value.mask_words,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
    exact (mat.add ((row.add cls).add (.const 1))).add (.const 1)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have u := seedOfFractions (w := fun i : SplitRequest ↦ integralCost (1 : Vec ℤ i.p))
    a.snd.snd (fun i ↦ i.valid.pos)
  have run := splitAct SplitRequest.valid u a.fst a.snd.fst a.snd.snd.fst.len
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ splitOutput i.A i.S i.p) run
      (fun i ↦ ⟨i.valid.pieces,rfl,i.valid.partitions⟩)
  exact ⟨q,d,e,fun {m n} A S p ht hp hi ↦ r ⟨m,n,p,A,S,hp,ht,by omega,hi⟩⟩

end GroupOptimization.TrimodularIP.Toolkit
