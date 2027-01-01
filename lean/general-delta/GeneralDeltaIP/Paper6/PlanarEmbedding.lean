import GeneralDeltaIP.Paper6.PlanarConnected

/-! # Abstract planar duality for the two networks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Data

variable (D : Data)

theorem flow_euler : Fintype.card D.Site + Fintype.card D.Face = Fintype.card D.Edge + 2 := by
  simp [Site,Face,Edge,n,a]
  ring

theorem compact_euler :
    Fintype.card (Option (Fin D.n)) + Fintype.card D.Corner = Fintype.card D.Edge + 2 := by
  simp [Corner,Face,Edge,n,a]
  ring

theorem tension_image (x : D.Edge → ℤ) :
    (∃ y, D.mesh.gradient y = D.inside x) ↔ ∃ y, D.tension.gradient y = x := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨Sum.elim a (fun i ↦ x (.inr i) + a (D.anchor i)),?_⟩
    funext j
    rcases j with j|i
    · exact congrFun h j
    simp [Graph.gradient,tension]
  rintro ⟨y,h⟩
  exact ⟨y ∘ Sum.inl,funext fun j ↦ congrFun h (.inl j)⟩

end Data

variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

theorem compact_tension (L : Layout) : (data L).compact.dual (data L).tension := by
  refine Graph.duality none (compact_connected L) (data L).tension_connected
    (data L).compact_euler ?_
  intro x
  exact ((data L).compact_zero x).trans ((integrates_iff L _).trans ((data L).tension_image x))

theorem flow_ring (f : L.Fits T) : (data L).flow.dual (data L).ring := by
  refine Graph.duality none (flow_connected L) (data L).ring_connected
    (data L).flow_euler ?_
  intro x
  rw [Data.flow_zero]
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨y,eq⟩ := (integrates_iff L _).mp h
    refine ⟨y,?_⟩
    funext e
    rcases e with j|i
    · exact congrFun eq j
    have t := b i
    rw [← eq,boundary_eq f] at t
    change y ((data L).anchor i) - y ((data L).anchor (i+1)) = x (.inr i)
    omega
  rintro ⟨y,rfl⟩
  refine ⟨(integrates_iff L _).mpr ⟨y,rfl⟩,?_⟩
  intro i
  change (data L).boundary ((data L).mesh.gradient y) i +
    (y ((data L).anchor i) - y ((data L).anchor (i+1))) = 0
  rw [boundary_eq f]
  ring

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
