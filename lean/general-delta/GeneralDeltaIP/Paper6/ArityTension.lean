import GeneralDeltaIP.Paper6.ArityKey
import GeneralDeltaIP.ShoreSound.Results
import GeneralDeltaIP.PathGraphic.Results
import GeneralDeltaIP.PortBlockProgram.Results
import GeneralDeltaIP.SignLift.Results

/-! # Exact graphic coefficient spaces, without the distance approximation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Subdivision

namespace Path
variable {q k f : ℕ} {H : Mat ℤ q k} {S : Shore.Family k} {p : Fin k → ℕ}
  {D : Boards (Shore.Domain S) p} {e : Fin k ≃ Shore.Cells S}
  {G : PortMap.Panel k (k*3) f}

theorem present (good : Shore.Correct (Cap.rowSpace H) S D) (eq : ⇑e.symm = Shore.physical S)
    (panel : panelMatches D (Shore.ports k) e G)
    (cap : Cap.rho (Cap.rowSpace H) ≤ 1)
    (view : Shore.graphic (Cap.rowSpace H) (modTwo (Cap.rowSpace H)) S) :
    Cap.rho (Cap.rowSpace (H * G.X)) ≤ 1 ∧
      PathTest.IsGraphic (modTwo (Cap.rowSpace (H * G.X))) := by
  have val (i) := (good i).1
  have fit := Shore.fittedSpace _ _ _ good e eq
  have compat := Shore.compatibleSpace _ _ _ _ good view
  rw [← eq,← modTwo_copies e.symm.surjective] at compat
  have bound : Cap.rho (copies (Cap.rowSpace H) e.symm) ≤ 1 := by
    rwa [rho_copies e.symm.surjective]
  have out := start (h := 1) (k := 0) val (Shore.ports k) _ _ fit bound
    (distance_self _).le compat
  rw [forward _ _ _ panel H]
  obtain ⟨r,a,z,hz⟩ := out.2.1
  exact ⟨out.1,r,a,z,(distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hz)⟩

def volts {v : ℕ} (a z : Fin k → Fin v) : Mat ℤ v k :=
  Matrix.of fun i j ↦ (if i = z j then 1 else 0) - (if i = a j then 1 else 0)

theorem voltage {v : ℕ} (a z : Fin k → Fin v) :
    Cap.rowSpace (volts a z) = tension ℚ a z := by
  have eval (x : Fin v → ℚ) :
      (∑ i, x i • ((volts a z).map (Int.castRingHom ℚ)).row i) =
        Subdivision.diff ℚ a z x := by
    ext j
    simp [Finset.sum_apply, volts, Subdivision.diff, mul_sub, Finset.sum_sub_distrib, mul_ite]
  ext y
  simp only [Cap.rowSpace, Submodule.mem_span_range_iff_exists_fun, eval, tension,
    LinearMap.mem_range]

theorem signing {v : ℕ} (a z : Fin k → Fin v)
    (cap : Cap.rho (Cap.rowSpace H) ≤ 1)
    (view : modTwo (Cap.rowSpace H) = tension F a z) :
    ∃ X, Matches X (Cap.rowSpace H) (Cap.rowSpace (volts a z)) := by
  obtain ⟨s,eq⟩ := SignLift.graphic a z _ cap view
  rw [voltage]
  let X := {i | s i = true}
  have invol (w : Fin k → ℚ) :
      RationalWall.turn s (RationalWall.turn s w) = w := by
    ext i
    by_cases h : s i <;> simp [RationalWall.turn,h]
  refine ⟨X,fun w ↦ ?_⟩
  have sf : PortSign.flip X w = RationalWall.turn s w := by
    ext i
    simp [PortSign.flip,X,RationalWall.turn]
  rw [eq,sf]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [invol]
  intro hw
  exact ⟨_,hw,invol w⟩

def swap {v : ℕ} (a b : Fin k → Fin v) (X : Set (Fin k)) (i : Fin k) :=
  if i ∈ X then b i else a i

theorem signed {v : ℕ} {a z : Fin k → Fin v} {X : Set (Fin k)}
    (matchX : Matches X (Cap.rowSpace H) (Cap.rowSpace (volts a z))) :
    Cap.rowSpace H = tension ℚ (swap a z X) (swap z a X) := by
  rw [voltage] at matchX
  ext y
  have turn (u : Fin v → ℚ) : Subdivision.diff ℚ a z u = PortSign.flip X y ↔
      Subdivision.diff ℚ (swap a z X) (swap z a X) u = y := by
    rw [funext_iff,funext_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases h : i ∈ X <;> simp [PortSign.flip,swap,Subdivision.diff,h]
    constructor <;> intro eq <;> linarith
  rw [matchX,tension,tension,LinearMap.mem_range,LinearMap.mem_range]
  exact exists_congr turn

end Path

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
