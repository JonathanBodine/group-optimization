import TrimodularIP.RecoveryCode.Midpoint

/-! # One threshold computation per iteration of a counted bisection loop -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem searchCode {q : Tester} (test : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (hT : Binary src (fun i ↦ token (m i) (T i)))
    (h : Binary src (fun i ↦ .integerPair (a i) (b i))) (hk : Binary src (fun i ↦ .idx (k i)))
    (hab : ∀ i, a i < b i) :
    Binary src (fun i ↦ .rat (interval (fun t ↦ q (X i) (w i) t (T i)) (a i) (b i) (k i)).1) := by
  let v := fun i ↦ interval (fun t ↦ q (X i) (w i) t (T i)) (a i) (b i)
  have out : Binary src (fun i ↦ pack (v i (k i))) := by
    refine Binary.loop (v := fun i j ↦ pack (v i j)) hk h ?_ ?_
    · exact (h.sized.pull Sigma.fst).mono fun i ↦ interval_size (hab i.1) _ _
    let π := Sigma.fst (β := fun i ↦ Fin (k i))
    have d := Binary.arg (fun i : Steps k ↦ src i.1)
      (fun i ↦ .pair (.idx i.2.val) (pack (v i.1 i.2.val)))
    exact advanceCode (Ω := Steps k) (m := fun i ↦ m i.1) (n := fun i ↦ n i.1)
      (X := fun i ↦ X i.1) (T := fun i ↦ T i.1)
      (a := fun i ↦ (v i.1 i.2.val).1) (b := fun i ↦ (v i.1 i.2.val).2)
      (w := fun i ↦ w i.1) test (fun i ↦ hx i.1) (fun i ↦ hl i.1)
      (d.fst.seq (seed.pull π)) (d.fst.seq (arg.pull π)) (d.fst.seq (hT.pull π)) d.snd.snd
  exact out.fst

end GroupOptimization.TrimodularIP.UnitBox.Recovery
