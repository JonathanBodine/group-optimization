import GeneralDeltaIP.AstraWalks.GoodBalls

/-! # The ball intersection determined by a maximal profile -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable {P : Family n k C} {A : Config n k} {s : Fin k → ℚ}
    {i j l : Fin k} {v x y : Fin n} {t q : ℕ}

theorem current_head (u : active P A i) : head P A i = P.x i (A.cur i) := by
  rw [head,min_eq_left u]

theorem in_picked : l ∈ picked P A s j ↔ active P A l ∧ head P A l ∈ region P A s j := by
  simp [picked]

theorem in_profile : i ∈ profile P A s j ↔ active P A i ∧ head P A j ∈ ball P A i (s i) := by
  simp [profile]

theorem in_region : v ∈ region P A s j ↔ ∀ i ∈ profile P A s j, v ∈ ball P A i (s i) := by
  simp [region]

namespace Choice

variable (h : Choice P A s j)
include h

theorem own (u : active P A i) : i ∈ profile P A s i :=
  in_profile.mpr ⟨u,ball_mem.mpr (by rw [P.diag]; linarith [(h.good i u).lo])⟩

theorem main : j ∈ picked P A s j :=
  in_picked.mpr ⟨h.current,in_region.mpr fun _ p ↦ (in_profile.mp p).2⟩

theorem sub : region P A s j ⊆ ball P A j (s j) :=
  fun _ p ↦ in_region.mp p _ (h.own h.current)

theorem reverse (u : l ∈ picked P A s j) : l ∈ profile P A s j := by
  obtain ⟨a,b⟩ := in_picked.mp u
  refine h.maximal l a ?_ (h.own a)
  exact fun i m ↦ in_profile.mpr ⟨(in_profile.mp m).1,in_region.mp b i m⟩

theorem close (u : l ∈ picked P A s j) :
    rho P (head P A j) (head P A l) ≤ 3/16 ∧ rho P (head P A l) (head P A j) ≤ 3/16 := by
  obtain ⟨a,b⟩ := in_profile.mp (h.reverse u)
  exact ⟨(ball_mem.mp b).trans (h.good _ a).hi,
    (ball_mem.mp (h.sub (in_picked.mp u).2)).trans (h.good _ h.current).hi⟩

theorem no : NoEntry P A (region P A s j) := by
  intro l t b p e
  exact in_region.mpr fun i m ↦
    (h.good i (in_profile.mp m).1).no l t b p (in_region.mp e i m)

theorem far (v : y ∉ region P A s j) (u : l ∈ picked P A s j) :
    3*a C < rho P y (head P A l) := by
  by_contra! z
  obtain ⟨a,b⟩ := in_picked.mp u
  refine v (in_region.mpr fun i m ↦ ball_mem.mpr ?_)
  have p := (h.good i (in_profile.mp m).1).slack l a (in_region.mp b i m)
  linarith [P.triangle y (head P A l) (head P A i)]

theorem initial (u : position P A l q) (p : P.x l q ∈ region P A s j) :
    l ∈ picked P A s j ∧ ∀ t, A.cur l ≤ t → t ≤ q → P.x l t ∈ region P A s j := by
  have a : active P A l := u.1.trans u.2
  have aux (t) (g : A.cur l ≤ t) (d : t ≤ q) : P.x l t ∈ region P A s j := by
    induction q,d using Nat.le_induction with
    | base => exact p
    | succ q v ih =>
      have b : q+1 ≤ P.last l := u.2
      exact ih ⟨g.trans v,by omega⟩ (h.no l q (g.trans v) b p)
  exact ⟨in_picked.mpr ⟨a,by rw [current_head a]; exact aux _ le_rfl u.1⟩,aux⟩

end Choice

theorem selectedHeads : SelectedHeads := by
  intro n k C P A s j inv h
  refine ⟨⟨mem_inter.mpr ⟨h.own h.current,h.main⟩,h.sub⟩,fun _ ↦ h.close,h.no,
    fun _ v _ ↦ h.far v,fun l a ↦ ⟨in_picked.trans (and_iff_right a),fun _ ↦ h.initial⟩,?_⟩
  intro v
  constructor
  · rintro ⟨⟨l,t,e,rfl⟩,m,b⟩
    have p : position P A l t := ⟨(inv.suffix l t e).mp m,e⟩
    exact ⟨l,(h.initial p b).1,t,p,b,rfl⟩
  rintro ⟨l,_,t,g,b,rfl⟩
  exact ⟨⟨l,t,g.2,rfl⟩,(inv.suffix l t g.2).mpr g.1,b⟩

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
