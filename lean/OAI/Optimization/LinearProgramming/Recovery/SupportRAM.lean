import OAI.Optimization.LinearProgramming.RAM.Loops
import OAI.Optimization.LinearProgramming.Geometry.MinimalSupport

/-! A fixed scalar-RAM loop for the exact ordered coordinate tests in Section 2.  The
callee reads the *actual* proposed support in a contiguous scalar flag array.  The
current flag is saved across the call and restored precisely on a negative response. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace SupportRAM

open RAM
open _root_.OAI.Optimization.LinearProgramming.Geometry (deleteCoordinates)

/-- Persistent index headers: 150 dimension, 151 flag base, 152 current coordinate,
153 address of its flag. A decision returns its Boolean in index 154. -/
def Layout {K : Type*} [Zero K] [One K] {n : ℕ} (m : Memory K) (base cursor : ℕ)
    (s : Finset (Fin n)) : Prop :=
  m.index 150 = n ∧ m.index 151 = base ∧ m.index 152 = cursor ∧ m.index 153 = base + cursor ∧
    ∀ j : Fin n, m.data (base+j.val) = if j ∈ s then 1 else 0

def clear : Block := .seq (.op (.load 150 153)) (.seq (.op (.const 151 0)) (.op (.store 153 151)))

def applyReply : Block := .seq (.op (.addrConst 155 0))
  (.branch (.addrLT 155 154) .skip (.op (.store 153 150)))

def advance : Block := .seq (.op (.incr 152 152)) (.op (.incr 153 153))

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private abbrev Safe (P : K → Prop) (m : Memory K) := ∀ a, P (m.data a)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem safeWrite {P : K → Prop} {m : Memory K} (hm : Safe P m) (a : ℕ) {v : K} (hv : P v) :
    Safe P (m.putData a v) := by
  intro i
  by_cases h : i=a
  · subst i; simpa
  · simpa [Memory.putData_ne _ h] using hm i

theorem clear_spec {n base : ℕ} {S : Finset (Fin n)} (j : Fin n) (m : Memory K)
    (hq : Layout m base j.val S) (hb : 152 ≤ base) (P : K → Prop) (hs : Safe P m) (h0 : P 0) :
    ∃ t, Block.Eval (Safe P) clear m 3 t ∧ Layout t base j.val (S.erase j) ∧
      t.data 150 = (if j ∈ S then 1 else 0) := by
  rcases hq with ⟨hn,hb',hj,hp,hm⟩
  let a := m.putData 150 (m.data (m.index 153))
  let b := a.putData 151 (0 : K)
  let t := b.putData (b.index 153) (b.data 151)
  have sa : Safe P a := safeWrite hs _ (hs _)
  have sb : Safe P b := safeWrite sa _ h0
  have st : Safe P t := safeWrite sb _ (sb _)
  have e₁ := Block.Eval.op_load m 150 153 hs sa
  have e₂ : Block.Eval (Safe P) (.op (.const 151 0)) a 1 b := by
    simpa only [Rat.cast_zero] using Block.Eval.op_const a 151 0 sa (by simpa only [Rat.cast_zero] using sb)
  have e₃ := Block.Eval.op_store b 153 151 sb st
  refine ⟨t,e₁.seq (e₂.seq e₃),⟨hn,hb',hj,hp,?_⟩,?_⟩
  · intro i
    by_cases hij : i=j
    · subst i; simp [t,b,a,hp]
    · have nd : base+i.val ≠ base+j.val := fun h => hij (Fin.ext (by omega))
      have n150 : base+i.val ≠ 150 := by omega
      have n151 : base+i.val ≠ 151 := by omega
      simp [t,b,a,hp,Memory.putData_ne _ nd,Memory.putData_ne _ n150,
        Memory.putData_ne _ n151,hm,hij]
  · have nd : 150 ≠ base+j.val := by omega
    simp [t,b,a,hp,Memory.putData_ne _ nd,hm]

theorem reply_spec {n base : ℕ} {S : Finset (Fin n)} (j : Fin n) (m : Memory K)
    (hq : Layout m base j.val (S.erase j)) (saved : m.data 150 = if j ∈ S then 1 else 0)
    (ans : Bool) (hans : m.index 154=ans.toNat) (P : K → Prop) (hs : Safe P m) :
    ∃ t, Block.Eval (Safe P) applyReply m 3 t ∧ Layout t base j.val (if ans then S.erase j else S) := by
  rcases hq with ⟨hn,hb,hj,hp,hm⟩
  let a := m.putIndex 155 0
  have sa : Safe P a := hs
  have e := Block.Eval.op_addrConst m 155 0 hs sa
  cases ans with
  | true =>
    have test : (Cond.addrLT 155 154).test a = true := by simp [Cond.test,a,hans]
    refine ⟨a,e.seq (.branchTrue test (.skip sa)),?_⟩
    simpa [Layout,a] using And.intro hn (And.intro hb (And.intro hj (And.intro hp hm)))
  | false =>
    have test : (Cond.addrLT 155 154).test a = false := by simp [Cond.test,a,hans]
    let t := a.putData (a.index 153) (a.data 150)
    have st : Safe P t := safeWrite sa _ (sa _)
    refine ⟨t,e.seq (.branchFalse test (Block.Eval.op_store a 153 150 sa st)),?_⟩
    refine ⟨by simpa [t,a] using hn,by simpa [t,a] using hb,by simpa [t,a] using hj,
      by simpa [t,a] using hp,?_⟩
    intro i
    by_cases hij : i=j
    · subst i; simp [t,a,hp,saved]
    · have nd : base+i.val ≠ base+j.val := fun h => hij (Fin.ext (by omega))
      simp [t,a,hp,Memory.putData_ne _ nd,hm,hij]

theorem advance_spec {n base cursor : ℕ} {S : Finset (Fin n)} (m : Memory K)
    (hq : Layout m base cursor S) (P : K → Prop) (hs : Safe P m) :
    ∃ t, Block.Eval (Safe P) advance m 2 t ∧ Layout t base (cursor+1) S := by
  rcases hq with ⟨hn,hb,hj,hp,hm⟩
  let a := m.putIndex 152 (m.index 152 + 1)
  let t := a.putIndex 153 (a.index 153 + 1)
  have sa : Safe P a := hs
  have st : Safe P t := hs
  refine ⟨t,(Block.Eval.op_incr m 152 152 hs sa).seq (Block.Eval.op_incr a 153 153 sa st),?_⟩
  simp [Layout,t,a,hn,hb,hj,hp,hm,Nat.add_assoc]

/-- Consecutive indices visited by the physical pointer, with its public upper bound. -/
def suffix {n : ℕ} (k count : ℕ) (h : k+count=n) : List (Fin n) :=
  List.ofFn fun i : Fin count => ⟨k+i.val,by omega⟩

theorem suffix_succ {n k l : ℕ} (h : k+(l+1)=n) :
    suffix k (l+1) h = (⟨k,by omega⟩ : Fin n) :: suffix (k+1) l (by omega) := by
  simp only [suffix,List.ofFn_succ]
  congr 1
  congr 1
  funext i
  apply Fin.ext
  simp [Nat.add_comm,Nat.add_left_comm]

end SupportRAM
end Recovery
end LinearProgramming
end Optimization
end OAI
