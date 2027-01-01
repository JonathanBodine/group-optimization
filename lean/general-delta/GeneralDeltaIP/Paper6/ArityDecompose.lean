import GeneralDeltaIP.Paper6.ArityFrame

/-! # The computed cells simultaneously have regular tags and a graphic rendering -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E H R M : Type} [Fintype H] {A : Space E} {U : Space H} {K : Set H}
  {g : Bits E →ₗ[F] Bits R} {u : E → H} {q p : H → H}

theorem Frame.levels (h : Frame A g U u K) (upper : Upper U K q p)
    (a : Anchors U K) (reg : Regular U) : Levels A g (q ∘ u) (p ∘ u) := by
  refine ⟨h.ker,fun _ _ eq ↦ upper.coarse eq,?_,?_,?_,?_,?_⟩
  · intro j
    rw [h.order,h.trim]
    exact (h.red.trim (upper.lower.anchor j)).trans (upper.lower.thin j)
  · intro j
    rw [h.order,h.trim]
    exact (upper.physical a h.red reg j).1
  · intro j
    rcases upper.keep j with l|⟨out,t⟩
    · exact .inl (l.single (by rw [h.trim]; exact Set.sdiff_subset))
    exact .inr (h.three out t)
  · intro j D sub whole low
    have inc : u '' D ⊆ fiber p j :=
      Set.image_subset_iff.mpr sub
    rcases upper.keep j with l|⟨out,_⟩
    · exact l.single inc
    rw [h.order] at low
    have w := h.cover sub whole upper.coarse out
    have one : One K (u '' D) :=
      fun _ hx ↦ (Set.disjoint_left.mp (h.dis D) hx.1 hx.2).elim
    exact (upper.lower.done _ w low one).single Set.Subset.rfl
  intro D whole small miss
  have w := h.collection upper whole miss
  rw [h.order] at small ⊢
  by_cases tr : Three (q ∘ u) D
  · exact .inl ((upper.done _ w small (h.dis D) tr.push).single Set.Subset.rfl)
  by_cases tiny : cutOrder U (u '' D) ≤ 1
  · have one : One K (u '' D) :=
      fun _ hx ↦ (Set.disjoint_left.mp (h.dis D) hx.1 hx.2).elim
    have lower := upper.lower.done _ (fun _ _ eq ↦ w (upper.coarse eq)) tiny one
    exact .inl (fun _ hi _ hj ↦ upper.coarse (lower ⟨_,hi,rfl⟩ ⟨_,hj,rfl⟩))
  exact .inr ⟨tr,by omega⟩

theorem Frame.decompose [Fintype E] [Fintype R] [Fintype M] {r n : ℕ}
    {B : S2.PivotSearch.Chart F r n} {e : H ≃ Fin n} (std : S2.PivotSearch.Standard B)
    (h : Frame A g (host B e) u K) (a : Anchors (host B e) K)
    (reg : Regular (host B e)) {f : Bits E →ₗ[F] Bits M}
    (ker : LinearMap.ker g = A ⊓ LinearMap.ker f) (pair : Pair.Mapping A f)
    (four : 4 ≤ Fintype.card M) :
    let p := upper B e K ∘ u
    (∀ j, let D := u '' fiber p j
          cutOrder (host B e) D ≤ 2 ∧ PortChart.tagged (sectionSpace (host B e) D)
            (project (host B e) D)) ∧
    ∃ (V : Type) (_ : Fintype V) (t : Bits E →ₗ[F] Bits (M ⊕ V)),
      (∀ x z, x ∈ splitSpace A p ∧ t x = terminal M V z ↔ x ∈ A ∧ f x = z) ∧
      Pair.Cells (splitSpace A p) p t := by
  have ok := upper_ok std e K
  refine ⟨fun j ↦ ?_,(h.levels ok a reg).graphic ker pair four⟩
  dsimp only
  rw [h.trim]
  exact ok.physical a h.red reg j

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
