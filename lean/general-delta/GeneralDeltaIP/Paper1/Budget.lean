import GeneralDeltaIP.Paper1.WindowCode

/-! # Charging the entire pricing request to dimension alone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Normalize
open TrimodularIP.PriceReduction

variable {Ω : Type} {E : Env Ω} {D g : ℕ} {I : Ω → Box} {a : ∀ i, Window (I i) D g}

namespace Window

open RationalTape
open OAI.Optimization.LinearProgramming.Lattice (radixWidth)
open private register_size from GeneralDeltaIP.Pricing.Size

def widthLimit (D g n : ℕ) :=
  let t := D.factorial * D
  let b := Layout.bound t (constant D g) n
  t + b + 2 * delta D g n + radixWidth n (cut D g n) * n + 4

theorem width_le {I : Box} (a : Window I D g) (h : I.Promised D g) :
    a.source.input.width ≤ widthLimit D g I.N := by
  let t := D.factorial * D
  let b := Layout.bound t (constant D g) I.N
  have mat : (Value.integerMatrix a.source.H).width ≤ t + 2 :=
    Finset.sup_le fun i _ ↦ Value.rats_width fun j ↦
      (register_size (a.B.small i j)).trans (Nat.add_le_add_right (Nat.size_le_self t) 2)
  have hb : (Value.integerVector a.source.b).width ≤ b + 2 :=
    Value.rats_width fun i ↦ (register_size (Layout.price_bound (a.valid_source h)
      a.B.small a.inside i)).trans (Nat.add_le_add_right (Nat.size_le_self b) 2)
  have hu : (Value.integerVector a.source.u).width ≤ 2 * delta D g I.N + 2 := by
    refine Value.rats_width fun j ↦ ?_
    have e := a.width j
    have n : 0 ≤ a.u j := a.nonneg j
    exact (register_size ((abs_of_nonneg n).trans_le e)).trans
      (Nat.add_le_add_right (Nat.size_le_self _) 2)
  have cost : (Value.integerVector a.source.c).width ≤ radixWidth I.N (cut D g I.N)*I.N + 3 := by
    refine Value.rats_width fun j ↦ ?_
    have z := (short (D := D) (g := g) a.w).1 j
    change ratSize (price D g a.w j : ℚ) ≤ _
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,Nat.size_one]
    omega
  have seed : (Value.pair (.idx 1) (.rat 1)).width ≤ 3 := by decide
  change max (Value.pair (.idx 1) (.rat 1)).width
      (max (max (Value.integerMatrix a.source.H).width (Value.integerVector a.source.b).width)
        (max a.source.L.input.width (max (Value.integerVector a.source.u).width
          (max (Value.integerVector a.source.c).width 0)))) ≤ t + b + _ + _ + 4
  rw [Pricing.labelling_width]
  omega

theorem time (a : ∀ i, Window (I i) D g) (h : ∀ i, (I i).Promised D g)
    (n : Time E.N (fun i ↦ (I i).N)) (input : Act E fun i ↦ (a i).source.input) :
    Time E.N fun i ↦ Gain.cost (a i).source.input := by
  let t := D.factorial * D
  have b := ((Small.const (t * constant D g)).mul (n.add (.const 1))).mul (n.add (.const 1))
  have r := (Small.const 2).mul ((n.add (.const g)).mul (.const D))
  have c := radixTime n ((n.mul r).add (.const 1))
  have w := ((((Small.const t).add b).add r).add c).add (.const 4)
  exact (wordBound input).add (w.mono fun i ↦ (a i).width_le (h i))

end Window
end Normalize

end GroupOptimization.GeneralDeltaIP.Paper.S1
