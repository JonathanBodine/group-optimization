import TrimodularIP.Caps.Leaves
import TrimodularIP.Linkage.Next

/-! # Joint lifts at one endpoint and the exposed direction -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {i j k : ι} {c : Form n} {p : τ → ι} [Fintype τ]

theorem exposeJoint (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i)
    (hx' : 0 ≤ realMat D *ᵥ (x + d)) (hd : d ∈ kernel D I) (he : Incident D i x d)
    (hf : Free D I c) (hc : c d = 0) (hlo : Lower D I c i (c x))
    (hp : ∀ t, p t ∈ I) (hp' : Injective p) (hne : ∀ t, i ≠ p t)
    (hn : NoMulti D I (insert i (univ.image p))) :
    ∃ u, Selected D I p u c ∧ Edge D p u d ∧ Joint D (attachDir x u) := by
  let Z := {k | position D k x = 0 ∧ position D k d = 0}
  obtain ⟨g,hg,hz,hr,hf',hmin⟩ := refineLifts h hf Z
  have hxe : g x = c x := hz x (fun _ hk ↦ hk.1)
  have hde : g d = 0 := (hz d fun _ hk ↦ hk.2).trans hc
  let q : Option τ → ι := fun t ↦ t.elim i p
  have hxg : Lower D I g i (g x) :=
    fun y hy ↦ hxe.le.trans ((hlo y hy).trans (hg y hy.1))
  obtain ⟨g',hgen,hgfree,hRef,hRef'⟩ := prescribeLift h hf' hi hx hxg
  obtain ⟨w,hw⟩ := best_exists h hgfree hi
  have hxg' : Lower D I g' i (g' x) := by
    rw [← hRef' w hw.1 hw.2]
    exact hw.2
  obtain ⟨u,hu,_,hu''⟩ := selectLifts h hp hp' hgfree
  have hu' (t) := hRef (p t) (hp t) (u t) (hu.lifts t) (hu'' t)
  have hs : Selected D I q (attachDir x u) g := by
    refine ⟨⟨?_,?_,?_⟩,hf',?_⟩
    · rintro (_|t)
      · exact hi
      · exact hp t
    · rintro (_|s) (_|t) hst
      · rfl
      · exact (hne t hst).elim
      · exact (hne s hst.symm).elim
      exact congrArg some (hp' hst)
    · rintro (_|t)
      · exact hx
      · exact hu.lifts t
    rintro (_|t)
    · intro y hy
      exact hxe.le.trans ((hlo y hy).trans (hg y hy.1))
    exact hu' t
  have hm : univ.image q = insert i (univ.image p) := by
    ext a
    simp [q,Option.exists,eq_comm]
  have hs' : Selected D I q (attachDir x u) g' := by
    refine ⟨hs.1,hgfree,?_⟩
    rintro (_|t)
    · exact hxg'
    exact hu'' t
  have hj := vertexJoint (hs'.1.unit h)
    (optimalVertex h hs'.1 hgen (hs'.optimal h (K := univ) (hm.symm ▸ hn)))
  have ho := hs.optimal h (K := univ) (hm.symm ▸ hn)
  rw [Fintype.sum_option] at ho
  refine ⟨u,⟨hu,hf,fun t ↦ hmin _ (hp t) _ (hu.lifts t) (hu' t)⟩,
    tiedLine h hi ?_ hx' hd he hu hde hr ho,hj⟩
  obtain ⟨r,hray,rfl⟩ := hx
  exact hray.1.nonneg

end GroupOptimization.TrimodularIP.Caps


