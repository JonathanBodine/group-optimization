import GeneralDeltaChallenges.AstraPlanarNetworks
import GeneralDeltaIP.Paper6.PlanarSolve

/-! # Decoding the fixed triangle and its deletion -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
variable (D : Data)

open Finset

theorem arc_shift (b : D.base ∈ W) (v : Site D) :
    ∑ i, (unit (port D (i+1)) v - unit (port D i) v) * fixed D i =
      ∑ i, D.base i * unit (port D i) v := by
  have h : D.base 0 + D.base 1 + D.base 2 = 0 := b
  simp only [Fin.sum_univ_three,show (0:Fin 3)+1 = 1 by decide,show (1:Fin 3)+1 = 2 by decide,
    show (2:Fin 3)+1 = 0 by decide,show fixed D 0 = -D.base 0 by rfl,
    show fixed D 1 = -D.base 0 - D.base 1 by rfl,show fixed D 2 = 0 by rfl]
  linear_combination -unit (port D 2) v * h

theorem full_iff (b : D.base ∈ W) (x : D.Edge → ℤ) (q : Triple) :
    full D q x ↔ D.matchesKey x q (fixed D) := by
  unfold full Data.matchesKey
  refine and_congr_right fun ok ↦ ?_
  have eq (v : Site D) : (triangle D).balance x v =
      net D.tail D.head (D.inside x) v + ∑ i, D.base i * unit (port D i) v := by
    rw [← arc_shift D b v,Paper.S6.Planar.Graph.balance,net,Fintype.sum_sum_type]
    simp only [triangle,Sum.elim_inl,Sum.elim_inr,inc,net,Data.inside,Function.comp_apply,((D.bounds x _).mp ok).2]
  have priv (i : Fin D.n) (a : Triple) :
      ∑ j, a j * unit (port D j) (i.natAdd 3) = 0 := by
    have ne (j) : port D j ≠ i.natAdd 3 := by simp [port,Fin.ext_iff]; omega
    simp [unit,ne]
  have pub (i : Fin 3) (a : Triple) : ∑ j, a j * unit (port D j) (port D i) = a i := by
    have same (j) : port D j = port D i ↔ j = i := by simp [port,Fin.ext_iff]
    simp [unit,same,mul_ite]
  constructor
  · intro h
    constructor
    · intro i
      have := h (i.natAdd 3)
      rw [eq,priv,priv,add_zero] at this
      exact this
    · intro i
      have := h (port D i)
      rw [eq,pub,pub,add_comm] at this
      exact this
  · rintro ⟨h,g⟩ v
    rw [eq]
    induction v using Fin.addCases with
    | left i =>
      change D.boundary (D.inside x) i + (∑ j, D.base j * unit (port D j) (port D i)) =
        ∑ j, q j * unit (port D j) (port D i)
      rw [pub,pub,add_comm,g i]
    | right i => rw [priv,priv,add_zero,h i]

theorem binary_iff (q : Triple) (x : Fin D.a → ℤ) :
    binary D q x ↔ D.body.Allowed x ∧ D.body.key x = D.base + q := by
  have eq (i j : Fin 3) : port D j = port D i ↔ j = i := by simp [port,Fin.ext_iff]
  have ne (i : Fin D.n) (j) : port D j ≠ i.natAdd 3 := by simp [port,Fin.ext_iff]; omega
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨hx,fun i ↦ ?_⟩,funext fun i ↦ ?_⟩
    · change Fin D.n at i
      change (bare D).balance x (i.natAdd 3) = 0
      rw [h _]
      simp [unit,ne]
    · change D.base i + (bare D).balance x (port D i) = D.base i + q i
      rw [h (port D i)]
      simp [unit,eq,mul_ite]
  rintro ⟨⟨b,h⟩,g⟩
  refine ⟨b,fun v ↦ ?_⟩
  induction v using Fin.addCases with
  | left i =>
    have hi : D.base i + (bare D).balance x (port D i) = D.base i + q i := congrFun g i
    change (bare D).balance x (port D i) = ∑ j, q j * unit (port D j) (port D i)
    simp [add_left_cancel hi,unit,eq,mul_ite]
  | right i => exact (h i).trans (by simp [unit,ne])

theorem connected (L : Layout) : (triangle (data L)).connected := by
  intro y hy a b
  have edge (j) : y ((triangle (data L)).t j) = y ((triangle (data L)).h j) :=
    (sub_eq_zero.mp (congrFun hy j)).symm
  have ht (i : Fin 3) : y (i.castAdd L.n) = y ((0 : Fin 3).castAdd L.n) := by
    have ab : y ((0 : Fin 3).castAdd L.n) = y ((1 : Fin 3).castAdd L.n) := edge (.inr 0)
    have bc : y ((1 : Fin 3).castAdd L.n) = y ((2 : Fin 3).castAdd L.n) := edge (.inr 1)
    fin_cases i
    · rfl
    · exact ab.symm
    · exact (ab.trans bc).symm
  have h := body_const L y _ ht (fun j ↦ edge (.inl j))
  exact (h a).trans (h b).symm

theorem private_end (L : Layout) (j) :
    (data L).tail j ∉ Set.range (port (data L)) ∨ (data L).head j ∉ Set.range (port (data L)) := by
  let e := (arcId L.p L.m).symm j
  have avoid {u} (hu : Visible L.p L.m u) (b : Bool × ℕ × ℕ) (h : u = .inr b) :
      L.addr u ∉ Set.range (port (data L)) := by
    rcases b with ⟨b,r,a⟩
    subst u
    change r < L.p ∧ a < L.m at hu
    rw [L.addr_at b ⟨r,hu.1⟩ ⟨a,hu.2⟩]
    rintro ⟨i,hi⟩
    replace hi := congrArg Fin.val hi
    simp [port] at hi
    omega
  obtain ⟨ht,hh,_,b,h⟩ := endpoints e
  exact h.imp (avoid ht b) (avoid hh b)

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
