import TrimodularIP.RepresentativeCode.Trial

/-! # Computing and testing the two circuit decompositions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit GroupConstrainedIP.Certificates

def charge (b : Fin n → ℚ) := row (fun i ↦ (b i : ℝ))

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {T : ∀ u, Mat ℤ (m u) (n u)} {x g z q : ∀ u, Fin (n u) → ℤ}
    {S : ∀ u, Finset (Fin (n u))} {b : ∀ u, Fin (n u) → ℚ} {δ : Ω → ℚ}

theorem trialCode (hT : SP E (fun u ↦ .integerMatrix (T u)))
    (hX : SP E (fun u ↦ .integerVector (x u))) (hZ : SP E (fun u ↦ .integerVector (z u)))
    (ht : ∀ u, (T u).IsTotallyUnimodular) (hx : ∀ u, T u *ᵥ x u = 0)
    (hz : ∀ u, BestBox (T u) 0 0 (-x u) (x u) (g u) (z u)) :
    SP E (fun u ↦ .integerMatrix (trials (ht u) (hx u) (hz u))) := by
  have a : SP E (fun u ↦ .integerVector (x u + z u)) := by
    refine hX.len.vector fun _ l hi ↦ ?_
    exact (((hX.pull l).entry hi).addQ ((hZ.pull l).entry hi)).congr fun _ ↦ by simp
  have s : SP E (fun u ↦ .integerVector (x u - z u)) := by
    refine hX.len.vector fun _ l hi ↦ ?_
    exact (((hX.pull l).entry hi).subQ ((hZ.pull l).entry hi)).congr fun _ ↦ by simp
  exact stackProgram (directionsProgram hT a ht fun u ↦ plusNull (hx u) (hz u))
    (directionsProgram hT s ht fun u ↦ minusNull (hx u) (hz u))

theorem offendCode (hs : SP E (fun u ↦ .mask (S u))) (hb : SP E (fun u ↦ .rats (b u)))
    (hd : SP E (fun u ↦ .rat (δ u))) (hg : SP E (fun u ↦ .integerVector (g u)))
    (hq : SP E (fun u ↦ .integerVector (q u))) :
    SP E (fun u ↦ .bit (decide (Offends (S u) (charge (b u)) (δ u) (g u) (q u)))) := by
  have h : SP E (fun u ↦ .bit (decide (∀ i, q u i ≠ 0 → i ∈ S u))) := by
    refine hq.len.all fun D l hi ↦ ?_
    exact ((((hq.pull l).entry hi).eqQ (Run.zeroQ D)).neg.imp ((hs.pull l).mem hi)).iff
      fun _ ↦ by simp
  have hc : SP E (fun u ↦ .bit (decide (charge (b u) (realVec (q u)) < δ u))) := by
    refine ((hb.dot hq).ltQ hd).iff fun u ↦ ?_
    rw [← Rat.cast_lt (K := ℝ)]
    simp [charge,Representatives.row,dotProduct]
  have he : SP E (fun u ↦ .bit (decide (g u ⬝ᵥ q u ≠ 0))) := by
    refine ((hg.dot hq).eqQ (Run.zeroQ E)).neg.iff fun u ↦ ?_
    rw [Ne,← Int.cast_inj (α := ℚ)]
    simp only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_zero]
  exact (h.conj (hc.conj he)).iff fun _ ↦ Iff.rfl

theorem findCode (hs : SP E (fun u ↦ .mask (S u))) (hb : SP E (fun u ↦ .rats (b u)))
    (hd : SP E (fun u ↦ .rat (δ u))) (hg : SP E (fun u ↦ .integerVector (g u)))
    (hT : SP E (fun u ↦ .integerMatrix (T u))) :
    SP E (fun u ↦ .integerVector (findTrial (T u) (S u) (charge (b u)) (δ u) (g u))) := by
  let R := fun u i ↦ Offends (S u) (charge (b u)) (δ u) (g u) (T u i)
  have h : SP E (fun u ↦ .bit (decide (∃ i, R u i))) := by
    refine hT.len.any fun D l hi ↦ ?_
    exact offendCode (hs.pull l) (hb.pull l) (hd.pull l) (hg.pull l)
      ((hT.pull l).get (i := fun j ↦ j.2) hi)
  refine h.branchOn ?_ ?_
  · intro D l
    have idx := (hT.len.pull l).selectIndex (R := fun u j ↦ R u.1 j)
      (fun u ↦ u.property) fun F k hi ↦ offendCode (hs.pull (k.trans l))
        (hb.pull (k.trans l)) (hd.pull (k.trans l)) (hg.pull (k.trans l))
          ((hT.pull (k.trans l)).get (i := fun j ↦ j.2) hi)
    exact ((hT.pull l).get (i := fun u ↦ Machine.pick u.property) idx).congr
      fun u ↦ by rw [findTrial,dite_eq_left u.property]
  intro D l
  exact (zeroProgram (hg.len.pull l)).congr fun u ↦ by rw [findTrial,dite_eq_right u.property]

end GroupOptimization.TrimodularIP.RepresentativeCode
