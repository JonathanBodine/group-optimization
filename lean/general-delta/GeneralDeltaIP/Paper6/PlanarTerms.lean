import GeneralDeltaIP.Paper6.PlanarEmbedding

/-! # Fixed boundary arcs restore the original key coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Data

variable (D : Data) (x : D.Edge → ℤ) (q : Triple)

def matchesKey (f : Triple) := D.allowed f x ∧ D.internal (D.inside x) ∧
  ∀ i, D.base i + D.boundary (D.inside x) i = q i

theorem inflow_iff (b : D.base ∈ W) :
    D.inflow q x ↔ D.matchesKey x q D.base := by
  have pr (i : Fin D.n) : ∑ j, q j * unit (D.port j) (some (i.natAdd 3)) = 0 := by
    have ne (j : Fin 3) : j.castAdd D.n ≠ i.natAdd 3 := by simp [Fin.ext_iff]; omega
    simp [unit,port,ne]
  have pub (i) : ∑ j, q j * unit (D.port j) (D.port i) = q i := by
    have eq (j : Fin 3) : j.castAdd D.n = i.castAdd D.n ↔ j = i := by simp [Fin.ext_iff]
    simp [unit,port,eq,mul_ite]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun i ↦ (D.private_net x i).symm.trans ((h _).trans (pr i)),fun i ↦ ?_⟩
    rw [← ((D.bounds x _).mp ok).2 i,add_comm,← public_net,h,pub]
  rintro ⟨ok,g,h⟩
  refine ⟨ok,?_⟩
  rintro (_|v)
  · rw [center_net]
    simp only [((D.bounds x _).mp ok).2,Fin.sum_univ_three]
    rw [show D.base 0 + D.base 1 + D.base 2 = 0 from b]
    simp [unit,port]
  induction v using Fin.addCases with
  | left i =>
    change D.flow.balance x (D.port i) = _
    rw [public_net,((D.bounds x _).mp ok).2 i,add_comm,h i]
    exact (pub i).symm
  | right i => rw [private_net,g i,pr]

theorem body_iff (f : Triple) : D.matchesKey x q f ↔
    D.body.Allowed (D.inside x) ∧ D.body.key (D.inside x) = q ∧ ∀ i, x (.inr i) = f i := by
  unfold matchesKey
  rw [D.bounds]
  exact ⟨fun ⟨⟨b,h⟩,k,t⟩ ↦ ⟨⟨b,k⟩,funext t,h⟩,fun ⟨⟨b,k⟩,t,h⟩ ↦
    ⟨⟨b,h⟩,k,congrFun t⟩⟩

end Data

variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

theorem potential_iff (f : L.Fits T) (x : (data L).Edge → ℤ) (q : Triple) :
    (data L).potential q x ↔ (data L).matchesKey x q (data L).shift := by
  have key (ok : (data L).allowed (data L).shift x) (y : (data L).Corner → ℤ)
      (eq : (data L).tension.gradient y = x) :
      ∀ i, y (.inr (i+1)) - y (.inr i) =
        (data L).base i + (data L).boundary ((data L).inside x) i := by
    let a : (data L).Face → ℤ := y ∘ Sum.inl
    have m : (data L).mesh.gradient a = (data L).inside x :=
      funext fun j ↦ congrFun eq (.inl j)
    have t (i) : y (.inr i) - a ((data L).anchor i) = (data L).shift i :=
      (congrFun eq (.inr i)).trans ((((data L).bounds x _).mp ok).2 i)
    intro i
    rw [← m,boundary_eq f]
    linarith [t i,t (i+1),shift_diff f i]
  constructor
  · rintro ⟨ok,y,eq,qeq⟩
    refine ⟨ok,(integrates_iff L _).mpr (((data L).tension_image x).mpr ⟨y,eq⟩),
      fun i ↦ (key ok y eq i).symm.trans (qeq i)⟩
  rintro ⟨ok,h,qeq⟩
  obtain ⟨y,e⟩ := ((data L).tension_image x).mp ((integrates_iff L _).mp h)
  exact ⟨ok,y,e,fun i ↦ (key ok y e i).trans (qeq i)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
