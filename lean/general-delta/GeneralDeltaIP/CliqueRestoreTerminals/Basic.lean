import GeneralDeltaChallenges.CliqueSample
import GeneralDeltaIP.CliqueAnchor.Results
import GeneralDeltaIP.CliqueReadPair.Results
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.Replication.Read

/-! # Representing individual terminal evaluations on the sample -/

namespace GroupOptimization.GeneralDeltaIP.Clique.RestoreTerminals

open Relations Replication Function
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {a : Set M} {p : a → a}
    {H : Relations.Rel E M}

/-- The physical unit word of a terminal pair already has minimal support. -/
theorem unit {i j : M} {e : E}
    (edge : ∀ x ∈ H, x (.inl e) = x (.inr i) + x (.inr j)) :
    Pair.Elementary (insideWords H) (Pi.single e 1) := by
  have live : (Pi.single e 1 : Bits E) e ≠ 0 := by simp
  refine ⟨(mem_insideWords _ _).mpr ?_,fun eq ↦ live (congrFun eq e),?_⟩
  · intro x hx zero
    have left : x (.inr i) = 0 := congrFun zero i
    have right : x (.inr j) = 0 := congrFun zero j
    rw [single_dotProduct,one_mul]
    exact (edge x hx).trans (by rw [left,right,zero_add])
  · intro y _ ne sub
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    have only (u : E) (hu : u ∈ support (Pi.single e (1 : ZMod 2))) : u = e :=
      by_contra fun diff ↦ hu (Pi.single_eq_of_ne diff _)
    intro u hu
    rw [only u hu,← only k (sub hk)]
    exact hk

theorem lift (sampled : Sampled H a p) (v : Bits a) :
    ∃ x ∈ H, sample E a x = read (ZMod 2) p v := by
  have mem : read (ZMod 2) p v ∈ copies ⊤ p := ⟨v,Submodule.mem_top,rfl⟩
  rw [← sampled.1] at mem
  exact mem

/-- After composing with the replication map, each terminal is a linear
functional of freely chosen potentials on the sample. -/
theorem represent (sampled : Sampled H a p) (pairs : SamplePairs H a)
    (complete : ∀ i j : M, i ≠ j → ∃ e : E, ∀ x ∈ H, x (.inl e) = x (.inr i) + x (.inr j))
    (i : M) : ∃ j : a, ∀ x ∈ H, x (.inr i) = x (.inr j.val) := by
  by_cases mem : i ∈ a
  · exact ⟨⟨i,mem⟩,fun _ _ ↦ rfl⟩
  let eval : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (.inr i)
  have kill (x) (hx : x ∈ H) (zero : sample E a x = 0) : eval x = 0 :=
    congrFun (sampled.2.1 x hx zero) i
  obtain ⟨σ,dot⟩ := Scalar.potential kill
  let h := (dotProductBilin (ZMod 2) (ZMod 2) σ).comp (read (ZMod 2) p)
  have value (v : Bits a) (x) (hx : x ∈ H) (eq : sample E a x = read (ZMod 2) p v) :
      h v = x (.inr i) := by
    change σ ⬝ᵥ read (ZMod 2) p v = eval x
    rw [dot x hx,eq,dotProduct_comm]
  have test (j : a) : ∃ b c, ∀ v, h v + v (p j) = v (p b) + v (p c) := by
    obtain ⟨e,edge⟩ := complete i j.val (fun eq ↦ mem (eq.symm ▸ j.property))
    obtain ⟨b,c,hbc⟩ := pairs _ (unit edge)
    refine ⟨b,c,fun v ↦ ?_⟩
    obtain ⟨x,hx,eq⟩ := lift sampled v
    have atSample (u : a) : v (p u) = x (.inr u.val) := congrFun eq.symm u
    rw [value v x hx eq,atSample,atSample,atSample,← hbc x hx,single_dotProduct,one_mul]
    exact (edge x hx).symm
  obtain ⟨j,rep⟩ := anchor p h sampled.2.2 test
  refine ⟨j,fun x hx ↦ ?_⟩
  have image : sample E a x ∈ copies ⊤ p :=
    sampled.1 ▸ (show sample E a x ∈ H.map (sample E a) from ⟨x,hx,rfl⟩)
  obtain ⟨v,_,eq⟩ := image
  exact (value v x hx eq.symm).symm.trans ((rep v).trans (congrFun eq j))

end GroupOptimization.GeneralDeltaIP.Clique.RestoreTerminals
