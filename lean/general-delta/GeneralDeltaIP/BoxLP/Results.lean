import GeneralDeltaIP.BoxLP.Encode
import GeneralDeltaIP.BoxCover.Results
import TrimodularIP.SearchCode.Compose
import GroupOptimization.RAM.Division

/-! # Returning a doubled half-grid optimizer

The solver supplies one positive common denominator in either status.
On a nonempty box, separation makes twice every coordinate integral, so
the integer divisions used to recover the doubled grid point are exact.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}

namespace BoxLP

private theorem divide {p : Ω → ℕ} {x : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (reply : Binary src (fun i ↦ .pair (.rat (p i)) (.integerVector (x i))))
    (pos : ∀ i, 0 < p i) :
    Binary src (fun i ↦ .integerVector fun j ↦ 2 * x i j / (p i : ℤ)) := by
  refine Binary.integer seed reply fun E silent' h ↦ ?_
  have num : SP E (fun i ↦ .heights fun j ↦ 2 * x i j) := by
    refine h.snd.len.vector fun _ l j ↦ ?_
    have a := (h.snd.pull l).entry j
    exact (a.addQ a).congr fun _ ↦ by simp [two_mul]
  have den : SP E (fun i ↦ .heights fun _ : Fin (n i) ↦ (p i : ℤ)) := by
    refine h.snd.len.vector fun _ l _ ↦ ?_
    exact (h.fst.pull l).congr fun _ ↦ by simp
  have both := num.divArrayPass den silent' fun i _ ↦ by exact_mod_cast pos i
  exact both.share silent' fun _ l a ↦ a.fst.integer (l.silent silent')

private theorem recover {m p : ℕ} {C : System (Fin m)} {d : Literal (Fin m) → ℤ}
    {w x : Fin m → ℤ} (sep : separates C.k w) (pos : 0 < p)
    (opt : best C d w (fun j ↦ (x j : ℚ) / (p : ℚ))) :
    best C d w (grid fun j ↦ 2 * x j / (p : ℤ)) := by
  obtain ⟨t, _, eq⟩ := halfGrid _ _ _ _ sep opt
  have clear (j) : 2 * x j = (p : ℤ) * t j := by
    have h : (x j : ℚ) / (p : ℚ) = (t j : ℚ) / 2 := congrFun eq j
    have cross := (div_eq_div_iff (by exact_mod_cast pos.ne') (by norm_num)).mp h
    rw [mul_comm, mul_comm (t j : ℚ)] at cross
    exact_mod_cast cross
  have exactDiv : (fun j ↦ 2 * x j / (p : ℤ)) = t := by
    funext j
    rw [clear]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast pos.ne')
  rw [exactDiv, ← eq]
  exact opt

end BoxLP

open BoxLP

theorem gridCode {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {d : ∀ i, Literal (Fin (n i)) → ℤ}
    (seed : Binary src (fun _ ↦ Value.pair (.idx 1) (.rat 1)))
    (info : Binary src (fun i ↦ data (C i)))
    (lim : Binary src (fun i ↦ (Numbering.fin (n i)).node.weights (d i)))
    (cost : Binary src (fun i ↦ .integerVector (w i)))
    (sep : ∀ i, separates (C i).k (w i)) :
    ∃ t : ∀ i, Fin (n i) → ℤ,
      (∀ i, (∃ x, region (C i) (d i) x) → best (C i) (d i) (w i) (grid (t i))) ∧
      Binary src (fun i ↦ .integerVector (t i)) := by
  let P := fun i ↦ model (C i) (d i) (w i)
  have mat := Binary.map seed cost fun _ h ↦ matrixCode (n := n) h.len
  have b := Binary.map seed (cost.pair (info.pair lim)) fun _ h ↦
    boundsCode (C := C) (d := d) h.fst.len h.snd.fst h.snd.snd
  have arg : Binary src (fun i ↦ (P i).input) := seed.pair (mat.pair (b.pair cost))
  obtain ⟨q,a,e,run⟩ := FiniteLP.optional 2
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := a) (e := e) arg arg.sized fun i ↦
    run (P i) (small _ _ _) (noRay _ _ _)
  choose p x pos opt he using reply
  refine ⟨_, ?_, divide (p := p) (x := x) seed (actCongr code he) pos⟩
  rintro i ⟨z,hz⟩
  have ok := opt i ⟨z, (BoxLP.feasible _ _ _ _).mpr hz⟩
  exact recover (sep i) (pos i) (decode _ _ _ _ ok)

end GroupOptimization.GeneralDeltaIP.Stable.Box
