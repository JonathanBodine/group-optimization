import TrimodularIP.Timing.Input
import TrimodularIP.Timing.SmallOrders
import TrimodularIP.Program

/-!
Implementation of the binary TU optimization used in Section 3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical



section
variable {m n : ℕ} (P : Label (Fin m) n) (c : Fractions m)

def accepts (out : Value) : Prop :=
  ∃ r, out = .ipAnswer (asIP r) ∧ P.Answer (prices c) r

end

open Program

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {P : ∀ u, Label (Fin (m u)) (n u)} {c : ∀ u, Fractions (m u)} {K : Ω → ℕ}

/-- Action on registers. No restriction on either matrix dimension. -/
theorem optimizeAct (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (P i).input (c i) (K i)))
    (hk : ∀ i, K i = 2 ∨ K i = 3)
    (hm : ∀ i, (P i).modulus = (K i : ℤ))
    (ht : ∀ i, TotallyUnimodular (P i).D) :
    Computes E (fun i ↦ (P i).accepts (c i)) := by
  let _ : ∀ i, NeZero (K i) := fun i ↦ ⟨by have := hk i; omega⟩
  have hx : Act E (fun i ↦ ((P i).trial (c i) (K i)).input) :=
    computeAct u arg fun _ hs a ↦ trialCode (P := P) (c := c) hs a
  have hp := indexBound arg.snd.fst.len
  have hn := indexBound arg.snd.snd.snd.fst.len
  have hs := ((hp.add hp).add hn).add (indexBound arg.fst)
  obtain ⟨q,d,e,run⟩ := smallOrders
  obtain ⟨z,hz,correct⟩ := subroutine hx hs (fun i ↦
    run (K i) ((P i).trial (c i) (K i)) (hk i) rfl (AddEquiv.refl _) ((P i).trial_tu _ _ (ht i)))
  refine ⟨z,hz,fun i ↦ ?_⟩
  obtain ⟨a,ha,hc⟩ := correct i
  obtain ⟨r,rfl,hr⟩ := (P i).trial_correct (c i) (K i) (hm i) hc
  exact ⟨r,ha,hr⟩

/-- The raw bit-mask and the target expose no additional long index. -/
theorem rawWords (P : ∀ u, Label (Fin (m u)) (n u)) (c : ∀ u, Fractions (m u))
    (hk : ∀ i, K i = 2 ∨ K i = 3) :
    Time (fun u ↦ m u + n u) (fun u ↦ ((P u).input (c u) (K u)).words) := by
  let sz := fun u ↦ m u + n u
  have hp : Time sz m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time sz n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have ht : Time sz K := (Small.const 3).mono fun i ↦ by have := hk i; omega
  have row := (hn.add hn).add (.const 1)
  have mat := ((hp.mul row).add hp).add (.const 1)
  have rhs := (hp.add hp).add (.const 1)
  have cost := (rhs.add rhs).add (.const 1)
  have last := ((Small.const (N := sz) 1).add cost).add (.const 1)
  simp only [input,mask,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Value.fractions,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact ((ht.add (.const 1)).add ((mat.add ((rhs.add ((row.add last).add (.const 1))).add
    (.const 1))).add (.const 1))).add (.const 1)

structure Request where
  m : ℕ
  n : ℕ
  K : ℕ
  P : Label (Fin m) n
  c : Fractions m
  pos : 0 < m
  orders : K = 2 ∨ K = 3
  modulus : P.modulus = (K : ℤ)
  tu : TotallyUnimodular P.D

/-- Strongly polynomial search for a minimum and then for minimum weight.
Nonempty prices supply a legal starting unit in the model without literals.
`optimizeAct` covers empty vectors inside a program that already has a unit. -/
theorem timedLabel :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n K : ℕ} (P : Label (Fin m) n) (c : Fractions m),
      0 < m → (K = 2 ∨ K = 3) → P.modulus = (K : ℤ) → TotallyUnimodular P.D →
      Runs q d e (m+n) (P.input c K) (P.accepts c) := by
  let N := fun i : Request ↦ i.m + i.n
  let src := fun i : Request ↦ i.P.input i.c i.K
  have h : Time N (fun i ↦ (src i).words) := rawWords Request.P Request.c Request.orders
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have u := seedOfFractions (w := Request.c) a.snd.snd.snd.snd.snd Request.pos
  obtain ⟨z,hz,ok⟩ := optimizeAct (P := Request.P) (c := Request.c) u a
    Request.orders Request.modulus Request.tu
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ i.P.accepts i.c) hz ok
  exact ⟨q,d,e,fun {m n K} P c hp ho hm ht ↦ r ⟨m,n,K,P,c,hp,ho,hm,ht⟩⟩

end GroupOptimization.TrimodularIP.Label
