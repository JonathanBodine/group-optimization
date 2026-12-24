import TrimodularIP.SearchCode.Adaptive

/-!
# A single unpadded threshold test for Lemma 3.5

The trial bound affects the polynomial estimates only. The program itself
uses the trial index to construct the enumeration quota by multiplication.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin
  Certificates Program
open scoped Classical

/-- The code is fixed before the bound on the trials is chosen. -/
def UniformTests : Prop :=
  ∃ q : ICode, ∀ bound : ℕ, ∃ d e : ℕ, ∀ {m n : ℕ}
    (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ), 2 ≤ T → T ≤ bound →
    (overQ X.Q).rank = n → RankMinors X.Q 3 →
    GroupConstrainedIP.Runs q d e (m + n + (X.encoded w).width + (Value.rat t).width)
      (.pair (Seed.seed true) (.pair (X.encoded w) (.pair (.rat t) (.idx T))))
      (fun out ↦ ∃ b, out = .bit b ∧ X.TrialAnswer w t T b)

theorem tokenUniform {Ω : Type} {E : Env Ω} {m T : Ω → ℕ}
    (hm : SP E (fun i ↦ .idx (m i))) (ht : SP E (fun i ↦ .idx (T i)))
    (hs : Time E.N (fun i ↦ quota (m i) (T i))) :
    SP E (fun i ↦ token (m i) (T i)) := by
  refine ht.both (Q := fun _ _ ↦ True) ?_
  let s := fun i j ↦ Value.idx (quota (m i) j)
  refine ht.fold (s := s) (tokenFixed 0 hm).snd ⟨?_,.const 0⟩ ?_
  · refine ((hs.add (.const 1)).pull Sigma.fst).mono fun i ↦ Nat.succ_le_succ ?_
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 2340 i.2.isLt.le)
  · intro D l _ state
    exact (state.mul ((tokenFixed 1 hm).snd.pull l)).congr fun i ↦ by
      simp only [s,quota,Nat.mul_add,pow_add]

namespace Test

def bare (j : Test) := Value.pair (Seed.seed true) (.pair j.data (.pair (.rat j.t) (.idx j.T)))

/-- An analysis parameter, absent from the input registers. -/
def scale (j : Test) := size j.bare + quota j.m j.T + 2

theorem paddedSize (j : Test) : size j.src ≤ j.scale := by
  simp only [scale,bare,src,size,Value.words,Value.width,token]
  omega

theorem unpaddedProgram (h : PaddedTests) :
    ∃ (q : ICode) (d e : ℕ), ∀ j : Test, GroupConstrainedIP.Runs q d e j.scale j.bare j.ok := by
  have words : Time scale (fun j ↦ j.bare.words) := Small.base.mono fun j ↦ by
    unfold scale size
    omega
  let E := make scale bare words
  have a : Act E bare := Act.arg _ rfl
  have hs : Time scale (fun j ↦ quota j.m j.T) := Small.base.mono fun j ↦ by
    unfold scale
    omega
  have prepared : Act E src := by
    obtain ⟨_,hu⟩ := a.fst
    obtain ⟨_,hx⟩ := a
    let D : Env Test := ⟨fun _ ↦ silent,E.N,bare,E.pre,hx.out.1,hx.out.2⟩
    have g : SP D bare := Run.arg D
    have t := tokenUniform (m := Test.m) (T := Test.T) g.snd.fst.snd.fst.len g.snd.snd.snd hs
    have r : SP D src := g.fst.both (g.snd.fst.both (g.snd.snd.fst.both t))
    obtain ⟨_,run⟩ := Seed.Integral.simulated (r.integer (fun _ ↦ rfl))
    exact ⟨_,(hu.pair hx).comp run⟩
  obtain ⟨q,d,e,run⟩ := h
  have hz : Time scale (fun j ↦ size j.src) := Small.base.mono paddedSize
  obtain ⟨y,hy,ok⟩ := subroutine (P := Test.ok) prepared hz fun i ↦
    run i.X i.w i.t i.T i.lower i.rank i.minors
  exact Act.finish (N := scale) (src := bare) (h := words) (accept := Test.ok) hy ok

theorem Bounded.scale_time (B : ℕ) : Time (@Bounded.budget B) (fun i ↦ i.toTest.scale) := by
  have hm : Time (@Bounded.budget B) (fun j ↦ j.m) := Small.base.mono fun j ↦ by
    unfold Bounded.budget
    omega
  have hq : Time (@Bounded.budget B) (fun j ↦ quota j.m j.T) :=
    ((hm.add (.const 1)).pow (2340*B)).mono fun j ↦
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ j.upper)
  exact (Bounded.sized.add hq).add (.const 2)

end Test

theorem uniformTests_of_paddedTests (h : PaddedTests) : UniformTests := by
  obtain ⟨q,d,e,r⟩ := Test.unpaddedProgram h
  refine ⟨q,fun B ↦ ?_⟩
  have hs := Test.Bounded.scale_time B
  obtain ⟨a,ht⟩ := (hs.add (.const 2)).pow d
  have width : Time (@Test.Bounded.budget B) (fun j ↦ j.src.width) :=
    Test.Bounded.sized.mono fun _ ↦ Nat.le_add_left ..
  obtain ⟨b,hb⟩ := ((hs.add width).add (.const 2)).pow e
  refine ⟨a,b,fun {m n} X w t T lo hi hr hm ↦ ?_⟩
  let i : Test.Bounded B := ⟨⟨m,n,X,w,t,T,lo,hr,hm⟩,hi⟩
  obtain ⟨c,y,he,hc,h1,h2,ok⟩ := r i.toTest
  refine ⟨c,y,he,hc,?_,?_,ok⟩
  · rw [one_mul] at h1 ⊢
    exact h1.trans (ht i 0 trivial)
  · rw [one_mul] at h2 ⊢
    exact h2.trans (hb i i.src.width trivial)

theorem uniformTests : UniformTests := uniformTests_of_paddedTests paddedTests

end GroupOptimization.TrimodularIP.UnitBox
