import TrimodularIP.RecoveryCode.History

/-! # A counted restart loop independent of the structural constant -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

namespace Driver

variable (D : Driver)

def state (J : Search) (i : ℕ) := (D.history J i).pack J.m

theorem counter : Binary Search.input (fun J ↦ .idx (rounds J)) := by
  have a : Binary Search.input Search.input := Act.arg _ rfl
  have m : Binary Search.input (fun J ↦ .idx J.m) := Act.len a.snd.fst.fst
  exact Binary.map a.fst m fun E h ↦ h.add (Run.one E)

theorem start : Binary Search.input (fun J ↦ D.state J 0) := by
  have a : Binary Search.input Search.input := Act.arg _ rfl
  have m : Binary Search.input (fun J ↦ .idx J.m) := Act.len a.snd.fst.fst
  exact Binary.map a.fst m fun E h ↦ (Run.no E).both (tokenTwo h)

theorem body : Binary
    (fun p : Steps rounds ↦ .pair p.1.input (.pair (.idx p.2.val) (D.state p.1 p.2.val)))
    (fun p ↦ D.state p.1 (p.2.val+1)) := by
  have a := Binary.arg (fun p : Steps rounds ↦ p.1.input)
    (fun p ↦ .pair (.idx p.2.val) (D.state p.1 p.2.val))
  exact (a.fst.pair a.snd.snd).seq (D.transition.pull fun p : Steps rounds ↦
    (p.1,D.history p.1 p.2.val))

include D in
theorem runExact (mass : WeightOfChargedCircuits) :
    Binary Search.input (fun J ↦ (D.history J (rounds J)).data) := by
  have final := Binary.loop (v := D.state) counter D.start (D.store mass) D.body
  exact final.snd.congr fun J ↦ ite_eq_left (D.terminal J mass).1

include D in
theorem run (mass : WeightOfChargedCircuits) :
    Computes (binaryEnv Search.input) (fun J ↦ J.X.reply J.w) :=
  ⟨_,D.runExact mass,fun J ↦ (D.terminal J mass).2⟩

end Driver

variable {Ω : Type} {m n : Ω → ℕ} {X : ∀ i, UnitBox (Fin (m i)) (n i)}
  {w : ∀ i, Vec ℤ (n i)} {a b : Ω → ℤ} {k : Ω → ℕ} {src : Ω → Value}

theorem doubled (tests : PaddedTests) (mass : WeightOfChargedCircuits)
    (hx : ∀ i, (X i).Admissible)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (h : Binary src (fun i ↦ .integerPair (a i) (b i))) (hk : Binary src (fun i ↦ .idx (k i)))
    (hw : ∀ i, Window (X i) (w i) (a i) (b i) (k i)) :
    Computes (binaryEnv src) (fun i ↦ (X i).reply (w i)) := by
  obtain ⟨D⟩ := driver tests
  let J := fun i ↦ Search.mk (m i) (n i) (X i) (w i) (a i) (b i) (k i) (hx i) (hw i)
  obtain ⟨y,hy,ok⟩ := D.run mass
  exact ⟨fun i ↦ y (J i),(seed.pair (arg.pair (h.pair hk))).seq (Binary.pull hy J),
    fun i ↦ ok (J i)⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
