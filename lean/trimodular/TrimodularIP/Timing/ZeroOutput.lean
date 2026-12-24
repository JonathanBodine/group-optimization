import TrimodularIP.Timing.DirectCode

/-! # Literal-free optimal zero answer for the TU programs

The answer bits use index equality and negation. Tabulation repeats
the computed rational zero and also permits a vector of length zero.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Label

open IP Polyhedra GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine

theorem zeroOutput {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    (hn : Act E (fun i ↦ .idx (n i))) (hz : Act E (fun _ ↦ .rat 0)) :
    Act E (fun i ↦ .ipAnswer (IP.Answer.optimal (0 : Vec ℤ (n i)))) := by
  have hv : Act E (fun i ↦ .vec (n i) fun _ ↦ .rat 0) := by
    have ht := Program.indexBound hn
    have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
      (ht.pull Sigma.fst).mono fun i ↦ i.2.isLt
    have fit : Seed.Integral.Fits (fun i : Steps n ↦ E.N i.1) (fun i ↦ E.pre i.1)
        (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) :=
      ⟨((E.words.pull Sigma.fst).add hi).add (.const 1),
        (E.width.pull Sigma.fst).max (.const 0)⟩
    obtain ⟨q,t,hq,hqt,hqw⟩ := hz
    have zero : Seed.Integral.Runs (fun i : Steps n ↦ E.N i.1) (fun i ↦ E.pre i.1)
        (fun i ↦ E.src i.1) q (fun _ ↦ .rat 0) :=
      ⟨t ∘ Sigma.fst,fun i ↦ hq i.1,hqt.pull Sigma.fst,hqw.pull Sigma.fst⟩
    obtain ⟨b,hb,hbt,hbw⟩ := fit.first.comp zero
    obtain ⟨p,a,hp,hpt,hpw⟩ := hn
    have tm := (Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) hbt ht).add ((ht.add (.const 1)).pow 2)
    have bw := Small.sup (P := E.pre) (f := fun i j ↦ (b ⟨i,j⟩).bits) hbw
    exact ⟨.tab p (.comp (.rational (.prim .fst)) q),
      fun i ↦ (a i).join (.many fun j ↦ b ⟨i,j⟩),
      fun i ↦ .tab (hp i) (fun j ↦ hb ⟨i,j⟩),(hpt.add tm).add (.const 1),hpw.max bw⟩
  have h0 : Act E (fun i ↦ .integerVector (0 : Vec ℤ (n i))) := by
    simpa [Value.integerVector,Value.rats] using hv
  exact (hn.bool true).pair ((hn.bool false).pair h0)

end GroupOptimization.TrimodularIP.Label

