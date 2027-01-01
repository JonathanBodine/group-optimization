import GeneralDeltaIP.Paper6.PotentialNormalize

/-! # Strong simultaneous lists when all signed-pair bounds have small magnitude -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin TrimodularIP.PriceReduction
  OAI.Optimization.LinearProgramming.Lattice RationalTape

structure SmallJob (r : ℕ) where
  n : ℕ
  C : Stable.Box.System (Fin n)
  w : Fin n → ℤ
  pack : Clause.Packing (signs C) r
  small : (∀ i, |C.upper i| ≤ C.k+1) ∧ (∀ i j, |C.bound i j| ≤ 2*C.k+1)

namespace SmallJob

variable {r : ℕ} (J : SmallJob r)

def size := J.n + J.C.k
def src := smallInput J.C J.w
def cutoff := J.n*(2*J.C.k)+1
def prices := if J.n = 0 then J.w else rounded J.w J.cutoff
def compressed := smallInput J.C J.prices

theorem compare {x y : Fin J.n → ℤ} (hx : holds J.C x) (hy : holds J.C y)
    (h : J.prices ⬝ᵥ x ≤ J.prices ⬝ᵥ y) : J.w ⬝ᵥ x ≤ J.w ⬝ᵥ y := by
  by_cases e : J.n = 0
  · simpa only [prices,ite_eq_left e] using h
  have bound : ∑ i, |(y-x) i| < (J.cutoff : ℤ) := by
    calc
      _ ≤ ∑ _i : Fin J.n, (2*(J.C.k : ℤ)) := by
        refine sum_le_sum fun i _ ↦ ?_
        have := bounds hx i
        have := bounds hy i
        rw [Pi.sub_apply,abs_le]
        omega
      _ < _ := by simp [cutoff]
  have he := (rounded_spec J.w (Nat.pos_of_ne_zero e) (show 0 < J.cutoff from Nat.succ_pos _)).2
    (y-x) bound
  rw [dotProduct_sub,dotProduct_sub,sub_nonneg,sub_nonneg] at he
  rw [prices,ite_eq_right e] at h
  exact he.mp h

theorem words (w : ∀ J : SmallJob r, Fin J.n → ℤ) :
    Time (@size r) (fun J ↦ (smallInput J.C (w J)).words) := by
  have t : Time (@size r) size := Small.base
  refine ((((t.mul t).mul (.const 12)).add (t.mul (.const 20))).add (.const 20)).mono fun i ↦ ?_
  simp only [smallInput,data,Numbering.weights,Numbering.loads,Numbering.node,Numbering.prod,
    Numbering.fin,Numbering.binary,Value.integerMatrix,Value.integerVector,Value.rats_words,
    Value.words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,size]
  nlinarith

theorem sizeBound (j : Fin J.n) :
    (J.prices j).natAbs.size ≤ radixWidth J.n J.cutoff * J.n := by
  have h := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  rw [prices,ite_eq_right h]
  exact Nat.size_le.mpr ((rounded_spec J.w (Nat.pos_of_ne_zero h)
    (show 0 < J.cutoff from Nat.succ_pos _)).1 j)

theorem widthBound :
    J.compressed.width ≤ radixWidth J.n J.cutoff * J.n + 2*J.C.k + 6 := by
  let N := radixWidth J.n J.cutoff * J.n + 2*J.C.k + 6
  have cost : (Value.integerVector J.prices).width ≤ N := by
    refine Value.rats_width fun j ↦ ?_
    have h := J.sizeBound j
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide,N]
    omega
  have bound (x : ℤ) (h : |x| ≤ 2 * (J.C.k:ℤ)+1) : ratSize (x : ℚ) ≤ N := by
    have hx := abs_le.mp h
    have le := Nat.size_le_self x.natAbs
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide,N]
    omega
  have seed : ratSize 1 ≤ 5 := by decide
  simp only [compressed,smallInput,data,Numbering.loads,Numbering.weights,Value.integerMatrix,
    Value.width,max_le_iff,Finset.sup_le_iff]
  refine ⟨⟨by omega,by omega⟩,⟨⟨by omega,Value.rats_width fun i ↦ ?_,fun i _ ↦
    Value.rats_width fun j ↦ ?_⟩,cost⟩⟩
  · exact bound _ ((J.small.1 _).trans (by omega))
  exact bound _ (J.small.2 _ _)

theorem budget : Time (@size r) (fun J ↦ J.compressed.words + J.compressed.width) := by
  have t : Time (@size r) size := Small.base
  have n : Time (@size r) n := t.mono fun i ↦ Nat.le_add_right ..
  have k : Time (@size r) (fun i ↦ i.C.k) := t.mono fun i ↦ Nat.le_add_left ..
  have two := (Small.const 2).mul k
  have a := radixTime n ((n.mul two).add (.const 1))
  exact (words prices).add (((a.add two).add (.const 6)).mono widthBound)

theorem compress {E : Env (SmallJob r)} (arg : Act E src) : Act E compressed := by
  refine mapAct arg.fst arg fun F a ↦ a.fst.both (Q := fun _ _ ↦ True)
    (a.snd.fst.both (Q := fun _ _ ↦ True) ?_)
  have hc : SP F (fun i ↦ .idx i.C.k) := a.snd.fst.fst
  have w : SP F (fun i ↦ .integerVector i.w) := a.snd.snd
  have lim : SP F (fun i ↦ .idx i.cutoff) :=
    (w.len.mul ((Run.const F 2).mul hc)).add (.one F)
  let test := fun i : SmallJob r ↦ i.n = 0
  refine (w.len.eq (Run.zero F)).branch (C := test) ?_ ?_
  · exact (w.pull (F.on_lift test)).congr fun i ↦ by rw [prices,ite_eq_left i.property]
  let l := F.on_lift (fun i ↦ ¬test i)
  exact (roundCode (w.pull l) (lim.pull l) (fun i ↦ Nat.pos_of_ne_zero i.property)
    (fun _ ↦ Nat.succ_pos _)).congr fun i ↦ by rw [prices,ite_eq_right i.property]

theorem solve (g d r : ℕ) : ∃ (p : ICode) (a b : ℕ), ∀ J : SmallJob r,
    Runs p a b J.size J.src fun out ↦ ∃ X, out = encode X ∧ Captures g d J.C J.w X := by
  let E := make (@size r) src (words w)
  have arg : Act E src := Act.arg _ rfl
  have data : Binary (@compressed r) compressed := Binary.arg _ _
  obtain ⟨X,h,code⟩ := catalogue g d (n := n) (C := C) (w := prices) data pack
  obtain ⟨p,a,b,run⟩ := code.finish
  obtain ⟨out,ho,eq⟩ := subroutine (compress arg) budget run
  refine Act.finish (N := size) (src := src) (h := words w)
    (accept := fun i : SmallJob r ↦ fun v ↦ ∃ Y, v = encode Y ∧ Captures g d i.C i.w Y)
    ho fun i ↦ ⟨X i,eq i,(h i).1,?_⟩
  intro H add fin f sz loc x hx
  obtain ⟨a,mem,yes,tag,le⟩ := (h i).2 f sz loc x hx
  exact ⟨a,mem,yes,tag,i.compare hx ((h i).1 a mem yes) le⟩

end SmallJob

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
