import TrimodularIP.Timing.Direct

/-!
A strongly polynomial implementation of (tu-label) with arbitrary cost row.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical



variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {P : ∀ u, Label (Fin (m u)) (n u)} {w : ∀ u, Fractions (n u)} {K : Ω → ℕ}

theorem directCode [∀ u, NeZero (K u)] (hs : ∀ u, E.oracle u = silent)
    (hin : SP E (fun u ↦ (P u).directInput (w u) (K u))) :
    ISP E (fun u ↦ ((P u).direct (w u) (K u)).input) := by
  have hm := hin.snd.fst.len
  have hn := hin.snd.snd.snd.fst.len
  have lo := bottomCode hm
  have hi := topCode (P := P) hin.snd.snd.fst
  have ht := tagsCode (P := P) hs hin.fst hin.snd.snd.snd.fst hin.snd.snd.snd.snd.fst
  have ha := SignedRows.signedMat lo hi hin.snd.fst hn
  have hb := SignedRows.rhsProgram lo hi
  have hc := hin.snd.snd.snd.snd.snd
  have hnone : SP E (fun u ↦ .ends (fun _ : Fin (n u) ↦ none)) :=
    hn.vec fun D _ _ ↦ SignedRows.none D
  have heq : SP E (fun u ↦ .vec (m u + m u) fun _ ↦ .bit false) :=
    (hm.add hm).vec fun D _ _ ↦ .no D
  exact (ht.pair ((ha.both (hb.both (hnone.both (hnone.both hc)))).integer hs)).pair
    (heq.integer hs)

open Program

def directAccepts {m n} (P : Label (Fin m) n) (w : Fractions n) (out : Value) : Prop :=
  ∃ a, out = .ipAnswer a ∧ Outcome P.Feasible P.recession (evaluate w.val) a

theorem directAct (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (P i).directInput (w i) (K i)))
    (hk : ∀ i, K i = 2 ∨ K i = 3)
    (hm : ∀ i, (P i).modulus = (K i : ℤ))
    (ht : ∀ i, TotallyUnimodular (P i).D) :
    Computes E (fun i ↦ (P i).directAccepts (w i)) := by
  let _ : ∀ i, NeZero (K i) := fun i ↦ ⟨by have := hk i; omega⟩
  have hx : Act E (fun i ↦ ((P i).direct (w i) (K i)).input) :=
    computeAct u arg fun _ hs a ↦ directCode (P := P) (w := w) hs a
  have hp := indexBound arg.snd.fst.len
  have hn := indexBound arg.snd.snd.snd.fst.len
  have hs := ((hp.add hp).add hn).add (indexBound arg.fst)
  obtain ⟨q,d,e,run⟩ := smallOrders
  obtain ⟨z,hz,correct⟩ := subroutine hx hs (fun i ↦
    run (K i) ((P i).direct (w i) (K i)) (hk i) rfl (AddEquiv.refl _) ((P i).trial_tu (Short.integers 0) (K i) (ht i)))
  refine ⟨z,hz,fun i ↦ ?_⟩
  obtain ⟨a,ha,hc⟩ := correct i
  exact ⟨a,ha,((P i).direct_correct (w i) (hm i) a).mp hc⟩

theorem directWords (P : ∀ u, Label (Fin (m u)) (n u)) (c : ∀ u, Fractions (n u))
    (hk : ∀ i, K i = 2 ∨ K i = 3) :
    Time (fun u ↦ m u + n u) (fun u ↦ ((P u).directInput (c u) (K u)).words) := by
  let sz := fun u ↦ m u + n u
  have hp : Time sz m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time sz n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have ht : Time sz K := (Small.const 3).mono fun i ↦ by have := hk i; omega
  have row := (hn.add hn).add (.const 1)
  have mat := ((hp.mul row).add hp).add (.const 1)
  have rhs := (hp.add hp).add (.const 1)
  have cost := (row.add row).add (.const 1)
  have last := ((Small.const (N := sz) 1).add cost).add (.const 1)
  simp only [directInput,mask,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Value.fractions,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact ((ht.add (.const 1)).add ((mat.add ((rhs.add ((row.add last).add (.const 1))).add
    (.const 1))).add (.const 1))).add (.const 1)

structure VariableRequest where
  m : ℕ
  n : ℕ
  K : ℕ
  P : Label (Fin m) n
  c : Fractions n
  pos : 0 < n
  orders : K = 2 ∨ K = 3
  modulus : P.modulus = (K : ℤ)
  tu : TotallyUnimodular P.D

theorem timedDirect :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n K : ℕ} (P : Label (Fin m) n) (c : Fractions n),
      0 < n → (K = 2 ∨ K = 3) → P.modulus = (K : ℤ) → TotallyUnimodular P.D →
      Runs q d e (m+n) (P.directInput c K) (P.directAccepts c) := by
  let N := fun i : VariableRequest ↦ i.m + i.n
  let src := fun i : VariableRequest ↦ i.P.directInput i.c i.K
  have h : Time N (fun i ↦ (src i).words) := directWords VariableRequest.P VariableRequest.c VariableRequest.orders
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have u := seedOfFractions (w := VariableRequest.c) a.snd.snd.snd.snd.snd VariableRequest.pos
  obtain ⟨z,hz,ok⟩ := directAct (P := VariableRequest.P) (w := VariableRequest.c) u a
    VariableRequest.orders VariableRequest.modulus VariableRequest.tu
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ i.P.directAccepts i.c) hz ok
  exact ⟨q,d,e,fun {m n K} P c hp ho hm ht ↦ r ⟨m,n,K,P,c,hp,ho,hm,ht⟩⟩

end GroupOptimization.TrimodularIP.Label
