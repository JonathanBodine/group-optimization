import GeneralDeltaChallenges.JourneyFamily
import GeneralDeltaIP.CompletePorts.Arcs

/-! # Reading the roads and heights of a timed linkage -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Function DirectedPaths Flow.LinkCover
open scoped Classical

variable {E V : Type} {d : ℕ} {a b : E → V}

private theorem indexed (L : Linkage (graph a b) d) (i : Fin d) :
    ∃ P : Road a b, P.pos 0 = (L.paths i).start ∧
      P.pos (Fin.last P.n) = (L.paths i).finish ∧
      (∀ x, x ∈ P.used ↔ x ∈ (L.paths i).verts) ∧
      ∀ j : Fin P.n, L.arcGraph.Adj (P.pos j.castSucc) (P.pos j.succ) := by
  let n := (L.paths i).verts.length - 1
  have pos := List.length_pos_iff.mpr (L.paths i).nonempty
  have len : (L.paths i).verts.length = n+1 := by unfold n; omega
  let f (t : Fin (n+1)) := (L.paths i).verts[t.val]'(by omega)
  have inj : Injective f := fun _ _ eq ↦ Fin.ext ((L.paths i).nodup.getElem_inj_iff.mp eq)
  have step (j : Fin n) : Next L (f j.castSucc) (f j.succ) :=
    .inr ⟨i,j.val,by omega,rfl,rfl⟩
  have diff (j : Fin n) : f j.castSucc ≠ f j.succ := inj.ne Fin.castSucc_lt_succ.ne
  refine ⟨⟨n,f,inj,fun j ↦ (step j).adj.resolve_left (diff j)⟩,
    List.getElem_zero pos,?_,?_,fun j ↦ (step j).arc.resolve_left (diff j)⟩
  · exact (List.getLast_eq_getElem (L.paths i).nonempty).symm
  · intro x
    constructor
    · rintro ⟨t,rfl⟩
      exact List.getElem_mem _
    · intro mem
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
      exact ⟨⟨j,by change j < n+1; omega⟩,rfl⟩

private theorem order (L : Linkage (graph a b) d) (p : Fin d → V)
    (starts : (L.starts : Set V) = Set.range p) :
    ∃ e : Equiv.Perm (Fin d), ∀ i, (L.paths (e i)).start = p i := by
  have hit (i) : (L.paths i).start ∈ Set.range p := by
    rw [← starts]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  choose r hr using hit
  have inj : Injective r := by
    intro i j eq
    have same : (L.paths i).start = (L.paths j).start :=
      (hr i).symm.trans ((congrArg p eq).trans (hr j))
    by_contra ne
    exact L.disjoint ne (show (L.paths i).start ∈ (L.paths i).verts from List.head_mem _)
      (same.symm ▸ (show (L.paths j).start ∈ (L.paths j).verts from List.head_mem _))
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm, fun i ↦ (hr (e.symm i)).symm.trans ?_⟩
  exact congrArg p (e.apply_symm_apply i)

theorem ofLinkage : OfLinkage := by
  intro E V d a b p Y L H u v starts ends time
  obtain ⟨e,he⟩ := order L p starts
  choose P first last used arc using indexed L
  let Q : Family a b p Y := {
    line := P ∘ e
    start := fun i ↦ (first _).trans (he i)
    finish := fun i ↦ ends (mem_image.mpr ⟨e i,mem_univ _,(last _).symm⟩)
    dis := by
      intro i j ne
      exact Set.disjoint_left.mpr fun x hx hy ↦
        L.disjoint (e.injective.ne ne) ((used _ x).mp hx) ((used _ x).mp hy) }
  refine ⟨Q,time.node,?_,?_,?_⟩
  · intro x lt
    obtain ⟨j,hj⟩ := time.jumps x lt
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,(used _ x).mpr hj⟩
  · intro x y hx hy
    rw [← starts] at hy
    exact time.free x y (fun h ↦ hx (ends h)) hy
  · intro i j
    exact ⟨time.step (arc (e i) j),time.paid (arc (e i) j)⟩

end GroupOptimization.GeneralDeltaIP.Journey
