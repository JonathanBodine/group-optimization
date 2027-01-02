import GroupOptimization.DeltaModularIP.Shared.RecoverGraph.GraphDistanceIP
import GroupOptimization.DeltaModularIP.SignedSumTrees.GraphicApproximationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section GraphicProgram

private structure graphicApproximation_aux_data where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) (ZMod 2)

private def graphicApproximation_aux_input (u : graphicApproximation_aux_data) :=
  start (binaryInput u.A)

private def graphicApproximation_aux_dim (u : graphicApproximation_aux_data) := u.r + u.n

private def graphicApproximation_aux_reply (u : graphicApproximation_aux_data) (b : ℕ) (y : Value) :=
  (¬ (∃ V', GraphicSpace V' ∧ dsym (binarySpan u.A) V' ≤ b) ∧ y = noResult) ∨
    ∃ (p : ℕ) (a c : Fin u.n → Fin p),
      dsym (binarySpan u.A) (cutSpace a c) ≤ graphicBound b ∧ y = withResult (graphInput a c)

private theorem graphicApproximation_aux_renumber
    {E : Env graphicApproximation_aux_data} {x : graphicApproximation_aux_data → Value} {b : ℕ}
    (hx : SP E x) (hr : ∀ u, graphicApproximation_aux_reply u b (x u)) :
    ∃ y, SP E y ∧ ∀ u, GraphicReply (binarySpan u.A) b (y u) := by
  let ok := fun u ↦ x u ≠ noResult
  have found (u : Subtype ok) :
      ∃ (p : ℕ) (a c : Fin u.val.n → Fin p),
        dsym (binarySpan u.val.A) (cutSpace a c) ≤ graphicBound b ∧
        x u.val = withResult (graphInput a c) :=
    (hr u.val).resolve_left fun h ↦ u.property h.2
  choose p a c dist eq using found
  let y := fun u ↦ if h : ok u then withResult (indexedGraph (a ⟨u,h⟩) (c ⟨u,h⟩)) else noResult
  have tag : SP E (fun u ↦ .bit (decide (ok u))) := by
    let payload := fun u ↦ if h : ok u then graphInput (a ⟨u,h⟩) (c ⟨u,h⟩) else Value.bit false
    have he : SP E (fun u ↦ .pair (.bit (decide (ok u))) (payload u)) := by
      apply hx.congr
      intro u
      by_cases h : ok u
      · exact (eq ⟨u,h⟩).trans (by simp [payload,h,withResult])
      · have e : x u = noResult := not_not.mp h
        simp [payload,h,e,noResult]
    exact he.fst
  refine ⟨y,?_,?_⟩
  · refine tag.branch ?_ ?_
    · have raw : SP (E.on ok) (fun i ↦ withResult (graphInput (a i) (c i))) :=
        (hx.pull (E.on_lift ok)).congr eq
      have encoded := graphicApproximation_aux_graph (a := a) (c := c) raw.snd
      exact ((Run.yes _).both encoded).congr fun i ↦ by
        dsimp only [y]
        rw [dite_eq_left i.property]; rfl
    · exact ((Run.no _).both (Run.no _)).congr fun i ↦ by
        dsimp only [y]
        rw [dite_eq_right i.property]; rfl
  · intro u
    unfold y
    split
    · rename_i h
      exact Or.inr ⟨_,_,_,dist ⟨u,h⟩,rfl⟩
    · rename_i h
      have e : x u = noResult := not_not.mp h
      rcases hr u with ⟨h',_⟩|⟨_,_,_,_,eq⟩
      · exact .inl ⟨h',rfl⟩
      · simp [e,noResult,withResult] at eq

private theorem graphicApproximation_aux_finish (b : ℕ) (q : ICode) (d e : ℕ)
    (run : ∀ u, GroupConstrainedIP.Runs q d e (graphicApproximation_aux_dim u)
      (graphicApproximation_aux_input u) (graphicApproximation_aux_reply u b)) :
    ∃ (p : Program) (j k : ℕ), ∀ u, StrongRun p j k (graphicApproximation_aux_dim u)
      (binaryInput u.A) (GraphicReply (binarySpan u.A) b) := by
  let N := graphicApproximation_aux_dim
  let src := graphicApproximation_aux_input
  choose t x ex calls time bits hr using run
  have charge : Seed.Integral.Runs N (fun u B ↦ (src u).width ≤ B) src q x := by
    refine ⟨t,ex,⟨d,fun u B _ ↦ ?_⟩,⟨e,fun u B h ↦ ?_⟩⟩
    · exact (time u).trans (by rw [one_mul]; exact Nat.pow_le_pow_left (by dsimp [N]; omega) _)
    · exact (bits u).trans (by
        rw [one_mul]
        exact Nat.pow_le_pow_left (by change N u + (src u).width + 2 ≤ _; omega) _)
  have words : Time N (fun u ↦ (src u).words) := by
    obtain ⟨s,he,ht,_⟩ := charge
    exact ht.mono fun u ↦ (Seed.Euclidean.integer_sized (he u)).2.1
  let D := Certificates.make N src words
  let E : Env graphicApproximation_aux_data :=
    ⟨fun _ ↦ silent,N,x,D.pre,charge.out.1,charge.out.2⟩
  obtain ⟨y,post,ok⟩ := graphicApproximation_aux_renumber (E := E) (Run.arg E) hr
  obtain ⟨_,enc⟩ := Seed.Integral.simulated (post.integer fun _ ↦ rfl)
  have arg := Certificates.Act.arg (a := fun _ ↦ .pair (.idx 1) (.rat 1))
    (b' := fun u ↦ binaryInput u.A) D rfl
  have first : Certificates.Act D x := ⟨q,charge⟩
  obtain ⟨_,hp⟩ := arg.fst.pair first
  have act : Certificates.Act D y := ⟨_,hp.comp enc⟩
  obtain ⟨p,j,k,hp⟩ := Certificates.Act.finish (N := N) (src := src) (h := words)
    (accept := fun u ↦ GraphicReply (binarySpan u.A) b) act ok
  exact ⟨.code p,j,k,fun u ↦ strongRun_code.mpr (hp u)⟩

end GraphicProgram

/-- Theorem B.21 (Graphic approximation). For fixed b, return a graph encoded by `indexedGraph`
within symmetric distance c_b or report failure. Failure is impossible if some cut space is
within b. The binary basis has constant width and r ≤ N, so bit time is polynomial in N + 1. -/
theorem graphicApproximation (b : ℕ) :
    ∃ (q : Program) (d e : ℕ), ∀ {r N : ℕ} (A : Matrix (Fin r) (Fin N) (ZMod 2)),
      LinearIndependent (ZMod 2) A.row →
      StrongRun q d e (r + N) (binaryInput A) (GraphicReply (binarySpan A) b) := by
  obtain ⟨q, d, e, run⟩ := Shared.RecoverGraph.recovery b
  obtain ⟨p,j,k,hp⟩ := graphicApproximation_aux_finish b q d e (fun u ↦ run u.A)
  exact ⟨p,j,k,fun {r N} A _ ↦ hp ⟨r,N,A⟩⟩

end GroupOptimization.DeltaModularIP
end
