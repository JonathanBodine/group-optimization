import GeneralDeltaIP.MirrorDiameter.Results
import GeneralDeltaIP.WiredSheet.Read
import GeneralDeltaIP.ThinLift.Transfer

/-!
# Integer levels and short routes to ground

Each unit reading fixes an integral potential difference. Grounding
propagates integrality to every literal. A component diameter bound
can be applied before the last, unary step to ground.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Wiring

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}
variable {n k : ℕ} {v w : V}

theorem Rooted.integral (ground : D.Rooted n v) (odd : D.Odd p)
    (measured : ∀ i, ∃ z : ℤ, D.read p i = z) :
    ∃ z : ℤ, p v = z := by
  induction ground with
  | root fix => exact ⟨0,by simp [odd.zero fix]⟩
  | @step k u v i link path ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := measured i
    rcases link with e|e
    · rw [e.read odd] at hb
      exact ⟨a-b,by push_cast; linarith⟩
    rw [e.read odd] at hb
    exact ⟨a+b,by push_cast; linarith⟩

theorem Represents.levels (rep : D.Represents T B) (gr : D.Grounded A)
    (word : T *ᵥ (1 : Fin N → ℤ) = 0) : ∃ p, D.UnitLevels B p := by
  have ker : realMatrix T *ᵥ realGain (1 : Fin N → ℤ) = 0 := by
    rw [real_image,word]
    ext
    simp [realGain]
  obtain ⟨u,p,supp,_,odd,eq⟩ := (rep.2.2 _).mp ker
  have out (i) (hi : i ∉ B) : D.read p i = 1 := by
    simpa [realGain,supp i hi] using (congrFun eq i).symm
  refine ⟨p,odd,fun v ↦ ?_,out⟩
  obtain ⟨n,_,path⟩ := gr v
  refine path.integral odd fun i ↦ ?_
  by_cases hi : i ∈ B
  · exact ⟨0,by simp [rep.1.zero p hi]⟩
  exact ⟨1,by simp [out i hi]⟩

variable [Fintype V]

theorem Rooted.last (path : D.Rooted k v) (live : D.rev v ≠ v) :
    ∃ n w, D.graph.Walk univ n v w ∧ D.Rooted 1 w := by
  induction path with
  | root eq => exact (live eq).elim
  | @step k u v i link tail ih =>
    by_cases fix : D.rev v = v
    · exact ⟨0,u,.here (mem_univ _),.step link (.root fix)⟩
    obtain ⟨n,w,walk,last⟩ := ih fix
    have e : D.graph.adj u v := link.elim
      (fun h ↦ Or.inl ⟨live,fix,i,h⟩) (fun h ↦ Or.inr ⟨fix,live,i,h⟩)
    exact ⟨n+1,w,.step (mem_univ _) e walk,last⟩

theorem prepend (path : D.graph.Walk univ n v w) (last : D.Rooted 1 w) :
    D.Rooted (n+1) v := by
  induction path with
  | here _ => exact last
  | @step k u v w _ e _ ih =>
    rcases e with ⟨_,_,i,step⟩|⟨_,_,i,step⟩
    · exact .step (Or.inl step) (ih last)
    exact .step (Or.inr step) (ih last)

theorem ground_of_diameter (gr : D.Grounded A)
    (diam : ∀ n u v, D.graph.Walk univ n u v → D.graph.Near univ k u v) :
    D.Grounded (k+1) := by
  intro v
  by_cases fix : D.rev v = v
  · exact ⟨0,Nat.zero_le _,.root fix⟩
  obtain ⟨_,_,path⟩ := gr v
  obtain ⟨n,w,walk,last⟩ := path.last fix
  obtain ⟨j,le,short⟩ := diam n v w walk
  exact ⟨j+1,Nat.succ_le_succ le,prepend short last⟩

end GroupOptimization.GeneralDeltaIP.Gain.Wiring
