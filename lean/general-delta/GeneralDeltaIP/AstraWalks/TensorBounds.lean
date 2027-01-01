import GeneralDeltaIP.AstraWalks.Pools

/-! # The iterated test recurrence with either starting bound -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks
open Finset PolyHit Paper.S5
open scoped Classical

theorem testsOfBound (b : ℕ → ℕ → ℕ) (bound : ∀ d D, 1 ≤ d → threshold D d ≤ b d D) :
    Tests b := by
  intro d D p q qs hd hp hq
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  induction qs using List.reverseRecOn with
  | nil =>
    intro _ nodup V _ _ many A g diag ok
    have ne : p ≠ q := by simpa using (List.nodup_cons.mp nodup).1
    obtain ⟨deg,start⟩ := ok q (by simp)
    obtain ⟨z,h,k⟩ := tensorSharp ne d hd ((bound d D hd).trans many) A (g q) diag deg start
    exact ⟨z,h,by simpa using k⟩
  | append_singleton qs r ih =>
    intro pr nodup V _ _ many A g diag ok
    letI : Fact r.Prime := ⟨pr r (by simp)⟩
    let s := qs.foldl (grow (b d) d D) (b d D)
    let t := b d ((r-1)*D*(1+d*s)^D)
    have h : Fintype.card (Fin s × Fin t) ≤ Fintype.card V := by
      simpa [s,t,List.foldl_append,grow] using many
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    let B (u : Fin d → Fin s × Fin t) := A (e ∘ u)
    let F (r : ℕ) (X : Finset (Fin d × Fin s × Fin t)) := g r (X.map (coordMap d e))
    have dg (r' : ℕ) (m : r' ∈ q :: (qs ++ [r])) : Degree D (F r') :=
      substitution (ok _ m).1 (embedUnary (coordMap d e))
    have ne : p ≠ r := fun eq ↦ (List.nodup_cons.mp nodup).1 (by simp [eq])
    obtain ⟨L,nz,fixed⟩ := fixedPools ne hd B (fun v ↦ diag (e v)) (F r)
      (dg r (by simp)) (s := s) (bound d _ hd)
    have nd : (p :: q :: qs).Nodup :=
      (List.nodup_append.mp (show ((p :: q :: qs) ++ [r]).Nodup from nodup)).1
    have lift (i : ℕ) (m : i ∈ q :: qs) : i ∈ q :: (qs ++ [r]) :=
      List.mem_append_left _ m
    obtain ⟨z,h,k⟩ := ih (fun i m ↦ pr i (List.mem_append_left _ m)) nd (V := Fin s)
      (by rw [Fintype.card_fin]) (pooled B L) (fun i T ↦ F i (setting L T)) nz
      (fun i m ↦ ⟨substitution (dg _ (lift i m)) (settingUnary L),
        by simpa [F,setting] using (ok i (lift i m)).2⟩)
    refine ⟨(setting L z).map (coordMap d e),?_,?_⟩
    · rw [tensorEmbed]
      exact (poolTensor B L z).trans_ne h
    intro i m
    change i ∈ (q :: qs) ++ [r] at m
    rcases List.mem_append.mp m with m | m
    · exact k i m
    obtain rfl := List.mem_singleton.mp m
    exact (fixed z).trans_ne (by simpa [F] using (ok i (by simp)).2)

theorem severalTests : SeveralTests := testsOfBound _ (fun _ _ _ ↦ le_rfl)
theorem tensorTests : TensorTests := testsOfBound _ (fun _ _ h ↦ thresholdBound _ _ h)

end GroupOptimization.GeneralDeltaIP.AstraWalks
