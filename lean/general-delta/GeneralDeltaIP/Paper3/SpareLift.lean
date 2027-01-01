import GeneralDeltaChallenges.Paper3Spares
import GeneralDeltaIP.RouteContract.Results
import GeneralDeltaIP.RouteCross.Results

/-! # Pulling rooted branches and adjacent spares through contraction and a tight cut -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Signed Routing
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B : Set V}
  {t : ℕ} {u v : V} {b : ZMod 2}

theorem lift_spares (edge : G.adj u v b) (ok : Eligible C Z u v) (hz : Z.Nonempty)
    (h : WithSpares (G.image (sink u v)) Z t) : WithSpares G Z t := by
  obtain ⟨L, _, apart, conn, link, root⟩ := h
  let π := sink u v
  have root' (z : Z) : π z.val ∈ L (.inl z) := by
    rw [show π z.val = z.val from Contraction.terminal ok z.property]
    exact root z
  refine ⟨fun i ↦ π ⁻¹' L i, ?_, ?_, ?_, ?_, root'⟩
  · rintro (z | a)
    · exact ⟨z.val, root' z⟩
    obtain ⟨x,hx⟩ := hz
    obtain ⟨_, y, hy, _⟩ :=
      Contraction.lift_link π (link a (.inl ⟨x,hx⟩) (by simp))
    exact ⟨y,hy⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (apart ne) hx hy
  · intro i x hx y hy
    exact Contraction.lift_reach edge hx (conn i (π x) hx (π y) hy).reaches y rfl
  exact fun a j ne ↦ Contraction.lift_link π (link a j ne)

theorem reroot_spares [Fintype V] (free : Free G C Z) (tight : Tight G C Z A B)
    (hz : Z.Nonempty) (h : WithSpares (mask G B) (A ∩ B) t) : WithSpares G Z t := by
  obtain ⟨e, L, apart, info⟩ := crossCut G C Z A B free tight
  obtain ⟨D, active, sep, connected, link, root⟩ := h
  let f : (Z ⊕ Fin t) ≃ (↥(A ∩ B) ⊕ Fin t) := Equiv.sumCongr e (Equiv.refl _)
  let add : (Z ⊕ Fin t) → Set V := Sum.elim L (fun _ ↦ ∅)
  have inside (j) : D j ⊆ B := by
    intro x hx
    cases j with
    | inl z =>
      obtain ⟨_, _, _, path⟩ := connected _ x hx _ (root z)
      exact Crossing.in_mask path z.property.2
    | inr a =>
      obtain ⟨z,hz'⟩ := hz
      obtain ⟨_, y, hy, _, _, edge⟩ := link a (.inl (e ⟨z,hz'⟩)) (by simp)
      obtain ⟨_, _, _, path⟩ := connected _ x hx _ hy
      exact Crossing.in_mask path edge.2.1
  have extra : Pairwise (fun i j ↦ Disjoint (add i) (add j)) := by
    rintro (i | i) (j | j) ne
    · exact apart (fun eq ↦ ne (congrArg Sum.inl eq))
    all_goals simp [add]
  have avoid (i j : Z ⊕ Fin t) (ne : i ≠ j) : Disjoint (add i) (D (f j)) := by
    cases i with
    | inr => simp [add]
    | inl z =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      have mem : x ∈ L z ∩ B := ⟨hx, inside _ hy⟩
      rw [(info z).2.2.2] at mem
      have eq : x = (e z).val := mem
      exact Set.disjoint_left.mp (sep (f.injective.ne ne)) (eq.symm ▸ root (e z)) hy
  let R (i) := D (f i) ∪ add i
  refine ⟨R, fun i ↦ (active _).mono Set.subset_union_left, ?_, ?_, ?_,
    fun z ↦ .inr (info z).2.1⟩
  · intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (sep (f.injective.ne ne)) (avoid j i ne.symm).symm)
      (Disjoint.sup_right (avoid i j ne) (extra ne))
  · intro i
    have conn := Crossing.unmask (connected (f i))
    cases i with
    | inr => simpa only [R, add, Sum.elim_inr, Set.union_empty] using conn
    | inl z =>
      have hit : (e z).val ∈ L z ∩ B :=
        (info z).2.2.2.symm ▸ Set.mem_singleton _
      exact conn.union (info z).1 ⟨_, root (e z), hit.1⟩
  intro a j ne
  obtain ⟨b, x, hx, y, hy, edge⟩ := link a (f j) (f.injective.ne ne)
  exact ⟨b, x, .inl hx, y, .inl hy, edge.1⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
