import GeneralDeltaIP.Paper6.PlanarMesh

/-! # Every integral internal flow, with no capacity restriction, is a corner tension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Data

variable (D : Data)

def internal (x : Fin D.a → ℤ) := ∀ i : Fin D.n, net D.tail D.head x (i.natAdd 3) = 0

def boundary (x : Fin D.a → ℤ) (i : Fin 3) := net D.tail D.head x (i.castAdd D.n)

theorem integrated (y : D.Face → ℤ) :
    Integrates (D.mesh.gradient y ∘ D.index) (D.heights y) := by
  have bound (r a) (h : D.p ≤ r ∨ D.m ≤ a) : D.heights y r a = 0 := by
    simp [heights,cell,show ¬(r < D.p ∧ a < D.m) by omega]
  rw [← wire_grad]
  refine ⟨bound,fun r a ↦ ?_⟩
  by_cases u : D.p ≤ r ∨ D.m ≤ a
  · simp [outside _ r a _ u,bound r a u,bound (r+1) a (by omega),bound r (a+1) (by omega),
      bound (r+1) (a+1) (by omega)]
  simp [line,wire,show r < D.p by omega,show a < D.m by omega]

end Data

variable (L : Layout) (x : Fin L.mArcs → ℤ)

theorem clean (h : (data L).internal x) :
    ∀ b r a, net tail head (L.expand x) (.inr (b,r,a)) = 0 := by
  intro b r a
  by_cases valid : r < L.p ∧ a < L.m
  · exact (L.private_net x b ⟨r,valid.1⟩ ⟨a,valid.2⟩).symm.trans (h _)
  have zero (i j k) (hr : r ≤ i) (ha : a ≤ j) : line (L.expand x) i j k = 0 :=
    outside _ _ _ _ (by omega)
  cases b
  · rw [net_input,zero _ _ _ le_rfl le_rfl,zero _ _ _ (by omega) le_rfl,
      zero _ _ _ le_rfl le_rfl]
    simp
  rw [net_output,zero _ _ _ le_rfl le_rfl,zero _ _ _ le_rfl le_rfl,zero _ _ _ le_rfl (by omega)]
  simp

theorem integrates_iff :
    (data L).internal x ↔ ∃ y, (data L).mesh.gradient y = x := by
  constructor
  · intro h
    obtain ⟨H,ok⟩ := integrate (clean L x h)
    refine ⟨(data L).values H,?_⟩
    have eq := (data L).wire_grad ((data L).values H)
    rw [(data L).heights_values ok.1] at eq
    exact (data L).index.surjective.injective_comp_right (eq.symm.trans ok.wire_eq)
  rintro ⟨y,rfl⟩ i
  obtain ⟨⟨r,a,b⟩,rfl⟩ := (cellId L.p L.m).surjective i
  let z := (data L).mesh.gradient y
  have h : Integrates (L.expand z) ((data L).heights y) := (data L).integrated y
  change net L.gadget.tail L.gadget.head z _ = 0
  erw [L.private_net z b r a]
  cases b
  · rw [net_input,(h.2 _ _).1,(h.2 _ _).2.1,(h.2 _ _).2.2]
    ring
  rw [net_output,(h.2 _ _).2.2,(h.2 _ _).2.1,(h.2 _ _).1]
  ring

theorem rim_net (y : (data L).Face → ℤ) (k : ℕ) :
    net tail head (L.expand ((data L).mesh.gradient y)) (.inl k) =
      y ((data L).rim (k+1)) - y ((data L).rim k) := by
  have h : Integrates (L.expand ((data L).mesh.gradient y)) ((data L).heights y) :=
    (data L).integrated y
  by_cases small : k < L.p
  · rw [net_west _ _ small,(h.2 _ _).1]
    simp only [Data.heights,Data.rim,show (data L).p = L.p from rfl,
      show k+1-L.p = 0 by omega,show k-L.p = 0 by omega,show L.p-1-k = L.p-(k+1) by omega,
      show L.p-(k+1)+1 = L.p-k by omega]
    ring
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  rw [net_south,(h.2 _ _).2.1]
  simp only [Data.heights,Data.rim,show (data L).p = L.p from rfl,
    show L.p-(L.p+a+1) = 0 by omega,show L.p-(L.p+a) = 0 by omega,
    show L.p+a+1-L.p = a+1 by omega,show L.p+a-L.p = a by omega]
  ring

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
