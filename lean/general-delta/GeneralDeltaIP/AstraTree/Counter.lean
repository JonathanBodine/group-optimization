import GeneralDeltaChallenges.AstraMeasure
import GeneralDeltaIP.AstraTree.Theorem

/-! # Theorem 1.3. Testing the counter against every difference of endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program Finset

variable {g D k : ℕ} {I : RawBox} {l u : Vec ℤ I.n}


structure Probe (g : ℕ) where
  I : RawBox
  l : Vec ℤ I.n
  u : Vec ℤ I.n
  lower : I.lower = fun i ↦ some (l i)
  upper : I.upper = fun i ↦ some (u i)
  size : I.L.m ≤ g
  j : ℕ

namespace Probe

variable (x : Probe g)

def width := univ.sup fun i ↦ (x.u i - x.l i).toNat
def N := x.I.n + x.I.m + x.j
def src := Value.pair x.I.input (.idx x.j)

theorem inputWords : Time (N (g := g)) (fun i ↦ i.I.input.words) := by
  refine RawBox.words (U := I) (g := g) ?_ (fun i ↦ i.size)
  exact Small.base.mono fun i ↦ Nat.le_add_right _ _

theorem words : Time (N (g := g)) (fun i ↦ i.src.words) := by
  refine ((inputWords.add Small.base).add (.const 3)).mono fun i ↦ ?_
  simp only [src,Value.words,N]
  omega

theorem test (g : ℕ) : ∃ p d e, ∀ x : Probe g,
    Runs p d e x.N x.src (fun y ↦ y = .bit (decide (x.width ≤ x.j))) := by
  let E := make (N (g := g)) src words
  have arg : Act E src := Act.arg _ rfl
  have code : Act E (fun i ↦ .bit (decide (i.width ≤ i.j))) := by
    refine mapAct arg.fst.fst arg fun _ h ↦ ?_
    have a := h.fst.snd.snd.snd.snd
    refine (a.fst.len.all (R := fun i j ↦ (i.u j - i.l j).toNat ≤ i.j) ?_).iff
      fun i ↦ by simp [width, Finset.sup_le_iff]
    intro V r j
    have lo : SP V (fun i ↦ .rat (i.1.l i.2 : ℚ)) :=
      ((a.fst.pull r).get (i := fun i ↦ i.2) j).snd.congr fun i ↦ by rw [i.1.lower]; rfl
    have hi : SP V (fun i ↦ .rat (i.1.u i.2 : ℚ)) :=
      ((a.snd.fst.pull r).get (i := fun i ↦ i.2) j).snd.congr fun i ↦ by rw [i.1.upper]; rfl
    exact ((hi.subQ lo).leQ (h.snd.pull r).castQ).iff fun i ↦ by norm_cast; omega
  exact Act.finish (N := N) (src := src) (h := words) code fun _ ↦ rfl

end Probe

end GroupOptimization.GeneralDeltaIP.Astra.Shore
