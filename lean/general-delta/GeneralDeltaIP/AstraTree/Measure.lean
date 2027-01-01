import GeneralDeltaIP.AstraTree.Counter

/-! # Theorem 1.3. Counting the tests, then running the unrooted solver -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program Finset

variable {g D k : ℕ} {I : RawBox} {l u : Vec ℤ I.n}


theorem measured (g : ℕ) : ∃ p a b, ∀ (I : RawBox) (l u : Vec ℤ I.n),
    I.lower = (fun i ↦ some (l i)) → I.upper = (fun i ↦ some (u i)) →
    I.L.m ≤ g → Measure p a b (univ.sup fun i ↦ (u i - l i).toNat) I := by
  obtain ⟨p,d,e,run⟩ := Probe.test g
  have base : Time (Probe.N (g := g)) Probe.N := Small.base
  have idx : Time (Probe.N (g := g)) Probe.j :=
    base.mono fun _ ↦ Nat.le_add_left _ _
  have oh := (Small.const 4).mul (((Probe.inputWords.add idx).add (.const 10)).pow 2)
  obtain ⟨a,limit⟩ := ((idx.add (.const 2)).pow 2).add
    ((idx.add (.const 1)).mul (((base.add (.const 2)).pow d).add oh))
  refine ⟨p,a,e,?_⟩
  intro I l u lo hi size
  let W := univ.sup fun i ↦ (u i - l i).toNat
  let x (j : ℕ) : Probe g := ⟨I,l,u,lo,hi,size,j⟩
  have R (j : Fin (W+1)) : ∃ t, IExec p (.pair I.input (.idx j.val)) t
      (.bit (decide (j.val = W))) ∧ t.calls = 0 ∧
      t.bits ≤ (I.n + I.m + W + I.input.width + 2)^e ∧
      t.time ≤ (I.n + I.m + W + 2)^d := by
    obtain ⟨t,_,h,c,s,b,rfl⟩ := run (x j)
    have eq : (x j).width ≤ (x j).j ↔ j.val = W := by change W ≤ j.val ↔ _; omega
    rw [decide_eq_decide.mpr eq] at h
    refine ⟨t,h,c,?_,?_⟩
    · simp only [one_mul,Probe.src,Probe.N,Value.width,max_eq_left (Nat.zero_le _),x] at b
      exact b.trans (Nat.pow_le_pow_left (by omega) _)
    simp only [one_mul,Probe.N,x] at s
    exact s.trans (Nat.pow_le_pow_left (by omega) _)
  choose t h c b s using R
  refine ⟨t,fun j ↦ ⟨h j,c j,b j⟩,?_⟩
  have hlim := limit (x W) 0 trivial
  simp only [Nat.add_zero] at hlim
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j _ ↦
    Nat.add_le_add_right (s j) (4*(I.input.words+W+10)^2))) _) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact hlim

theorem spacesAlongTree : SpacesAlongTree := by
  refine ⟨?_,Tree.lightCriterion⟩
  intro D g k pos gpos
  obtain ⟨q,d,e,run⟩ := onTreesProof D g k pos gpos
  obtain ⟨p,a,b,measure⟩ := measured g
  refine ⟨p,q,a,b,d,e,?_⟩
  intro I T F h t
  have r := run I T F h t
  cases F with
  | finite l u lo hi => exact ⟨_,measure I l u lo hi h,rfl,r⟩
  | infinite _ _ _ => exact r

end GroupOptimization.GeneralDeltaIP.Astra.Shore
