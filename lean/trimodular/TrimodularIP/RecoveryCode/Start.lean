import TrimodularIP.RecoveryCode.Weights
import GroupOptimization.Minimization.Seed.Layers

/-! # Initializing a literal-free solver on an unaugmented integer matrix -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem discrete {f : ∀ i, Fin (m i) → Value} {v y : Ω → Value}
    (hv : Act E v) (arr : Act E (fun i ↦ .vec (m i) (f i))) (hm : ∀ i, 0 < m i)
    (body : ∀ D : Env Ω, Seed.SP D v → Seed.SP D y) : Act E y := by
  obtain ⟨_,h⟩ := hv
  obtain ⟨_,a⟩ := arr
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,v,E.pre,h.out.1,h.out.2⟩
  obtain ⟨q,hq⟩ := Seed.Integral.discrete (E := D) (fun _ ↦ rfl) (body D (Seed.Run.arg D))
  have pad := h.pair (a.pair h)
  have k := pad.comp (Seed.Integral.start hm pad.out)
  exact ⟨_,((k.comp k.out.first).pair h).comp hq⟩

theorem exists_reading {m n : ℕ} {X : UnitBox (Fin m) n} (h : X.Admissible) (j : Fin n) :
    ∃ i, X.Q i j ≠ 0 := by
  by_contra! he
  have hz : (realMat X.Q).col j = 0 := by ext i; simp [realMat,he]
  exact h.full.ne_zero j hz

theorem matrixSeed (h : ∀ i, (X i).Admissible) (hn : ∀ i, 0 < n i)
    (ha : Seed.SP E (fun i ↦ .integerMatrix (X i).Q)) :
    Seed.SP E (fun _ ↦ Seed.seed true) := by
  let j := fun i ↦ (⟨0,hn i⟩ : Fin (n i))
  have ex := fun i ↦ exists_reading (h i) (j i)
  have hi := ha.len.selectIndex (R := fun i r ↦ (X i).Q r (j i) ≠ 0) ex (by
    intro D t hr
    have val := ((ha.pull t).get (i := fun u ↦ u.2) hr).get
      (i := fun u ↦ j u.1) (Seed.Run.zero D)
    exact (val.eqQ (val.subQ val)).neg.iff fun _ ↦ by simp)
  have v := (ha.get (i := fun i ↦ Machine.pick (ex i)) hi).get (i := j) (Seed.Run.zero E)
  have ne (i) : ((X i).Q (Machine.pick (ex i)) (j i) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Machine.pick_spec (ex i))
  exact (Seed.Run.one E).both ((v.divQ v ne).congr fun i ↦ by simp [div_self (ne i)])

theorem seedOfBox (h : ∀ i, (X i).Admissible) (hn : ∀ i, 0 < n i)
    (arg : Act E (fun i ↦ (X i).encoded (w i))) :
    Act E (fun _ ↦ Seed.seed true) :=
  discrete arg.fst arg.snd.snd.snd hn fun _ a ↦ matrixSeed h hn a

end GroupOptimization.TrimodularIP.UnitBox.Recovery
