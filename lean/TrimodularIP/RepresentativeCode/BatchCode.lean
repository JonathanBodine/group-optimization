import TrimodularIP.RepresentativeCode.Batch

/-! # Machine code for one switch batch -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {I : ∀ u, Finset (Fin (n u))}
    {x : ∀ u, Fin (n u) → ℤ} {B : Ω → Batch}

theorem hideCode (hi : SP E (fun u ↦ .mask (I u))) (hx : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .integerVector (hide (I u) (x u))) := by
  refine hi.len.vector fun D l hj ↦ ?_
  exact (((hi.pull l).mem hj).iteQ (Run.zeroQ D) ((hx.pull l).entry hj)).congr fun u ↦ by
    by_cases h : u.2 ∈ I u.1 <;> simp [hide,h]

structure BatchAvailable {Ω : Type} (E : Env Ω) (B : Ω → Batch) : Prop where
  m : SP E (fun u ↦ .idx (B u).m)
  p : SP E (fun u ↦ .idx (B u).p)
  A : SP E (fun u ↦ .mat (B u).A)
  I : SP E (fun u ↦ .mask (B u).I)
  r : SP E (fun u ↦ .integerVector (B u).r)
  b : SP E (fun u ↦ .rats (B u).b)
  x : SP E (fun u ↦ .integerVector (B u).x)

/-- Expose the mask of discarded components and the actual projected-box
guarantee of the computed color form for use by the final minimization. -/
theorem projectedBatchCode (H : BatchAvailable E B) :
    SP E (fun u ↦ .mask (B u).D) ∧
    ∃ g : ∀ u, Fin (B u).n → ℤ, SP E (fun u ↦ .integerVector (g u)) ∧
      ∀ u, (B u).Result (g u) ∧ (∀ i ∈ (B u).D, g u i = 0) ∧
        Bound (project (project (image (B u).A) (B u).I) (B u).D)
          (B u).x (g u) (Function.support (B u).r)ᶜ (charge (B u).b) (1/12) := by
  have hs : SP E (fun u ↦ .mask (B u).S) := by
    refine H.r.len.mask fun D l hi ↦ ?_
    exact (((H.r.pull l).entry hi).eqQ (Run.zeroQ D)).iff fun u ↦ by simp [Batch.S]
  have ht := removedCode H.A H.m H.p H.I hs H.r (fun u ↦ (B u).setup) (fun u ↦ (B u).desc)
  have hd : SP E (fun _ ↦ .rat (1/12)) :=
    ((Run.oneQ E).divQ (Run.const E 12).castQ (fun _ ↦ by norm_num)).congr fun _ ↦ by norm_num
  have ha : Available E (fun u ↦ (B u).job) :=
    ⟨H.m,H.p,Run.const E 0,eraseCode H.A ht H.m,H.I,hs,H.r,H.b,hd,hideCode ht H.x⟩
  obtain ⟨c,hc,hv⟩ := Toolkit.initialCode ha.A ha.m ha.I ha.p
  obtain ⟨f,_,hg,he⟩ := recolor ha hc hv
  exact ⟨ht,_,hideCode ht hg,fun u ↦ ⟨(B u).result (he u).1 (he u).2.1,
    fun _ hi ↦ hide_of_mem _ hi,(B u).projectedBound (he u).2.1⟩⟩

theorem batchCode (H : BatchAvailable E B) :
    ∃ g : ∀ u, Fin (B u).n → ℤ, SP E (fun u ↦ .integerVector (g u)) ∧
      ∀ u, (B u).Result (g u) := by
  obtain ⟨_,g,hg,he⟩ := projectedBatchCode H
  exact ⟨g,hg,fun u ↦ (he u).1⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
