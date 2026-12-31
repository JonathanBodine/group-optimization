import GeneralDeltaIP.WiredSheet.Read
import GeneralDeltaIP.Pulse.Results
import GeneralDeltaIP.InteriorHull.Comparison

/-!
# Building the support and pinning interface from a literal wiring

Positive literal heights recover the potential part. A path from each
literal to ground bounds both the heights on a box and the number of
pins needed to make any selected height vanish.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

namespace Wiring

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}

theorem Represents.reference (rep : D.Represents T B) (path : D.Grounded A)
    (face : ∃ y, InFace T univ d y) {E : Patch V l} (e : E.arc = D.Arc) :
    E.Reference (fraction d) (A+1 : ℝ) := by
  obtain ⟨y,_,box,ker⟩ := face
  have delta := Hull.frac_pos d
  have sep (i) : fraction d ≤ y i := by
    have lo : 2 * fraction d ≤ y i := by
      rw [show 2 * fraction d = 1 / (2 * (d.factorial : ℝ)) by unfold fraction; ring]
      exact (box i (mem_univ i)).1
    linarith
  obtain ⟨u,p,hu,odd,eq,_,le⟩ := rep.parts ker (fun i ↦ delta.le.trans (sep i))
  refine ⟨p,bounded path odd (fun i ↦ ⟨(le i).1,(le i).2.trans ?_⟩),?_⟩
  · linarith [(box i (mem_univ i)).2]
  rw [e]
  exact fun _ _ ↦ increment rep.1 hu.1 odd eq sep

theorem Represents.pulse [Fintype V] (rep : D.Represents T B) {E : Patch V l}
    (arc : E.arc = D.Arc) (blk : E.blocked = D.Blocked)
    (coh : ∀ i, D.graph.Coherent (E.sheet i)) (i : Fin (l+1)) (X : Finset V)
    (test : E.Test i X) :
    let z := ∑ v ∈ X, D.pulse v
    On univ z ∧ (∀ j, z j = 0 ∨ z j = 1) ∧ T *ᵥ z = 0 := by
  have good : D.graph.Coherent X :=
    ⟨fun v hv ne mem ↦ (coh i).1 v (test.1 hv) ne (test.1 mem),
      fun v hv w adj mem ↦ (coh i).2 v (test.1 hv) w adj (test.1 mem)⟩
  obtain ⟨p,odd,eq,bin⟩ := pulseWords D X good
    (by rw [← blk]; exact test.2.1) (by rw [← arc]; exact test.2.2)
  let z := ∑ v ∈ X, D.pulse v
  refine ⟨by simp [On],bin,?_⟩
  have ker := (rep.2.2 (realGain z)).mpr ⟨0,p,by simp [On],mulVec_zero _,odd,
    by rw [zero_add]; exact eq.symm⟩
  have cast : realMatrix T *ᵥ realGain z = realGain (T *ᵥ z) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec T z j).symm
  rw [cast] at ker
  simpa [realGain,funext_iff,z] using ker

end Wiring

theorem wiredSheet : WiredSheet := by
  intro N h d l A V _ D T B rep path face E arc blk good coh
  choose S hs guard using groundAnchors D path
  refine ⟨{
    V := V, core := B, subset := subset_univ _, regular := rep.2.1,
    chart := E, good := by simpa using good, ref := by simpa using rep.reference path face arc,
    term := D.pulse, anchor := S, size := fun v ↦ (hs v).trans (Nat.le_succ _),
    word := rep.pulse arc blk coh, read := ?_ }⟩
  intro x hx
  obtain ⟨u,p,hu,odd,eq,le,box⟩ := rep.parts hx.2.2 hx.2.1
  let z := fun v ↦ max 0 (p v)
  have pos {v} (hz : 0 < z v) : 0 < p v := by simpa [z] using hz
  have safe (v) (hz : 0 < z v) : ¬ E.blocked v := by
    rw [blk]
    exact Wiring.allowed odd (fun i ↦ (box i).1) (pos hz)
  refine ⟨u,z,hu,le,eq.trans (congrArg (u + ·) (pulseExpansion D p odd)),
    fun _ ↦ le_max_left ..,fun v hv ↦ ⟨safe v hv,?_⟩,?_,?_⟩
  · intro w step
    rw [arc] at step
    have hi := Wiring.increment rep.1 hu.1 odd eq hx.2.1 step
    rw [add_zero] at hi
    exact ((pos hv).trans_le hi).trans_le (le_max_right ..)
  · intro v off
    have val := guard v p odd 0 le_rfl fun i hi ↦ by
      rw [abs_of_nonneg (box i).1]
      exact (box i).2.trans_eq (off i hi)
    simp only [mul_zero,abs_nonpos_iff] at val
    simp [z,val]
  intro margin
  constructor
  · intro v
    have bound := Wiring.bounded path odd (fun i ↦ ⟨(box i).1,
      (box i).2.trans (margin i (mem_univ i)).2⟩) v
    push_cast
    exact ⟨le_max_left ..,max_le (by positivity) ((le_abs_self _).trans bound)⟩
  intro v hv
  refine ⟨safe v hv,fun w step ↦ ?_⟩
  rw [arc] at step
  have hi := Wiring.increment rep.1 hu.1 odd eq (fun i ↦ (margin i (mem_univ i)).1) step
  exact (show z v + fraction d ≤ p w by rw [show z v = p v from max_eq_right (pos hv).le]; exact hi).trans
    (le_max_right ..)

end GroupOptimization.GeneralDeltaIP.Gain
