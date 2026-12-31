import GeneralDeltaIP.Encoding.Box
import GeneralDeltaIP.Reading.Binary
import GeneralDeltaIP.Pricing.Weights

/-!
# Reading any correct answer to the compressed query

Only the optimal branch contains a vector to decode. Its grouped bits
specify the increments of the original row values. Solve the square
pivot system after adding back the lower endpoint.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

open GeneralDeltaIP.Lattice Pricing

theorem decodeCode {z : ∀ i, Vec ℤ (I i).m} (h : ∀ i, (F i).Valid Δ)
    (hs : ∀ i, E.oracle i = silent) (fp : SP E (fun i ↦ (F i).input))
    (hz : SP E (fun i ↦ .integerVector (z i))) :
    ISP E (fun i ↦ .integerVector ((F i).decode (z i))) := by
  have inv := fp.fst.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (h i).nonsingular)
  exact inv.latticeSolve (fp.snd.fst.matrixVecZ hz) hs

theorem pointAct (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (q : Act E (fun i ↦ (Q i).input))
    {y : ∀ i, Vec ℤ (Bits.total (width (Q i).lower (Q i).upper))}
    (hy : Act E (fun i ↦ .integerVector (y i))) :
    Act E (fun i ↦ .integerVector ((F i).decode ((Q i).lower +
      Bits.collect (width (Q i).lower (Q i).upper) (y i)))) := by
  have c := Pricing.collectAct (w := fun i ↦ width (Q i).lower (Q i).upper) seed
    q.snd.snd.snd.snd.snd hy
  have a := fp.pair (q.snd.snd.snd.fst.pair c)
  exact computeAct seed a fun _ hs x ↦ decodeCode h hs x.fst (x.snd.fst.addHeights x.snd.snd)

theorem splitAnswer {I : Instance} {F : Data I} {R : Labelling.{0} I.n}
    {Q : Window.Query I Δ} {a : ℕ} {v : Value}
    (h : F.Valid Δ) (ht : IsTable F.B R) (hq : Q.Valid)
    (ok : Eligible Δ Δ a (F.binary R Q))
    (hv : reply (some (compress (F.binary R Q))) v) :
    ∃ (b : Bool) (y : Vec ℤ (Bits.total (width Q.lower Q.upper))),
      v = .pair (.bit b) (if b then .pair (.bit false) (.integerVector y) else .bit false) ∧
      (b = true → Q.Best (some (F.decode (Q.lower + Bits.collect (width Q.lower Q.upper) y)))) ∧
      (¬ b = true → Q.Best none) := by
  obtain ⟨z, rfl, hz⟩ := hv
  have res := F.binary_correct h ht hq z ((correct_compress ok z).mp hz)
  cases z with
  | infeasible => exact ⟨false, 0, rfl, by simp, fun _ ↦ res⟩
  | optimal y => exact ⟨true, y, rfl, fun _ ↦ res, by simp⟩
  | unbounded _ _ => exact False.elim res

theorem restoreAct {a : ℕ} {v : Ω → Value}
    (seed : Act E (fun _ ↦ Seed.seed true))
    (fp : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ)
    (ht : ∀ i, IsTable (F i).B (R i)) (q : Act E (fun i ↦ (Q i).input))
    (hq : ∀ i, (Q i).Valid) (ok : ∀ i, Eligible Δ Δ a ((F i).binary (R i) (Q i)))
    (rv : Act E v) (hv : ∀ i, reply (some (compress ((F i).binary (R i) (Q i)))) (v i)) :
    Computes E fun i out ↦ ∃ z, out = Window.Query.vector z ∧ (Q i).Best z := by
  choose b y eq point empty using fun i ↦ splitAnswer (h i) (ht i) (hq i) (ok i) (hv i)
  have tagged := actCongr rv eq
  let C := fun i ↦ b i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr tagged.fst fun i ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · have data := actCongr (actOn tagged.snd C) fun i ↦ ite_eq_left i.2
    have x := pointAct (Q := fun i : {i // C i} ↦ Q i.val) (y := fun i ↦ y i.val)
      (actOn seed C) (actOn fp C) (fun i ↦ h i.val) (actOn q C) data.snd
    have tag := actCongr (actOn tagged.fst C) fun i ↦ congrArg Value.bit (show b i.1 = true from i.2)
    exact ⟨_, tag.pair x, fun i ↦ ⟨some _, rfl, point i.1 i.2⟩⟩
  refine ⟨_, actOn rv (fun i ↦ ¬ C i), fun i ↦ ⟨none, ?_, empty i.1 i.2⟩⟩
  have hb : b i.val = false := Bool.eq_false_iff.mpr i.2
  rw [eq, hb]
  rfl

end GroupOptimization.GeneralDeltaIP.Pivot.Data
