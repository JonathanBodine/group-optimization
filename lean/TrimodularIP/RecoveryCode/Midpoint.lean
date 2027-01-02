import TrimodularIP.RecoveryCode.Halve
import TrimodularIP.RecoveryCode.Access

/-! # Integer midpoints and width of the stored search interval -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

open RationalTape

theorem abs_width {x y : ℤ} (h : |x| ≤ |y|) :
    (Value.rat x).width ≤ (Value.rat y).width := by
  have hn : x.natAbs ≤ y.natAbs := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h
    exact_mod_cast h
  simp only [Value.width,ratSize,Rat.num_intCast,Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size hn) _) _

theorem pair_width {a b x : ℤ} (hl : a ≤ x) (hu : x ≤ b) :
    (Value.rat x).width ≤ (Value.integerPair a b).width := by
  rcases le_total 0 x with h|h
  · exact (abs_width (show |x| ≤ |b| by rw [abs_of_nonneg h]; exact hu.trans (le_abs_self _))).trans
      (le_max_right ..)
  exact (abs_width (show |x| ≤ |a| by rw [abs_of_nonpos h]; exact (neg_le_neg hl).trans (neg_le_abs _))).trans (le_max_left ..)

def pack (v : ℤ × ℤ) := Value.integerPair v.1 v.2

theorem interval_size {a b : ℤ} (hab : a < b) (q : ℤ → Bool) (j : ℕ) :
    size (pack (interval q a b j)) ≤ size (Value.integerPair a b) := by
  obtain ⟨hl,hm,hu⟩ := nested (q := q) hab j
  exact Nat.add_le_add le_rfl (max_le (pair_width hl (hm.le.trans hu))
    (pair_width (hl.trans hm.le) hu))

theorem midCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (h : Binary src (fun i ↦ .integerPair (a i) (b i))) :
    Binary src (fun i ↦ .rat (mid (a i) (b i))) := by
  refine computeAct seed h fun D hs g ↦ ISP.quotientZ (a := fun i ↦ a i+b i) hs ?_
    (Run.literalInt D 2)
  exact (g.fst.addQ g.snd).congr fun _ ↦ by simp

theorem advanceCode {q : Tester} (test : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (hT : Binary src (fun i ↦ token (m i) (T i)))
    (h : Binary src (fun i ↦ .integerPair (a i) (b i))) :
    Binary src (fun i ↦ pack (advance (fun t ↦ q (X i) (w i) t (T i)) (a i) (b i))) := by
  let C := fun i ↦ b i ≤ a i + 1
  have done : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed h fun D g ↦ (g.snd.leQ (g.fst.addQ (Run.oneQ D))).iff ?_
    intro i
    unfold C
    norm_cast
  refine Binary.split (C := C) done ?_ ?_
  · exact (h.pull Subtype.val).congr fun i ↦ by rw [advance,ite_eq_left i.property]; rfl
  let π := Subtype.val (p := fun i ↦ ¬ C i)
  have hm := midCode seed h
  have ht := invoke test hx hl seed arg hm hT
  refine Binary.map (seed.pull π) ((h.pair (hm.pair ht)).pull π) fun D g ↦ ?_
  have yes : SP D (fun i ↦ .bit (decide (q (X i.val) (w i.val) (mid (a i.val) (b i.val)) (T i.val) = true))) :=
    g.snd.snd.congr fun _ ↦ by simp [π]
  have next := yes.ite (g.snd.fst.both g.fst.snd) (g.fst.fst.both g.snd.fst)
  refine next.congr fun i ↦ ?_
  rw [advance,ite_eq_right i.property]
  dsimp only [π,pack,Value.integerPair]
  split <;> rfl

end GroupOptimization.TrimodularIP.UnitBox.Recovery
