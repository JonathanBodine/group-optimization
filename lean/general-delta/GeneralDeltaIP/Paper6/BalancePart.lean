import GeneralDeltaIP.Paper6.BalanceSites

/-! # Restricting the original signed-balance instance to one component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

open ResiduePatterns

theorem oneStep {G : Type} [AddCommGroup G] {T : Menu G}
    (small : ∀ i j, T.q j - T.q i ∈ UnitTransferOrZero) : T.Exchange := by
  intro i j
  refine ⟨1,fun _ ↦ T.q j - T.q i,fun _ ↦ T.h j - T.h i,fun _ ↦ T.c j - T.c i,
    by simp,by simp,by simp,fun _ ↦ ⟨small i j,fun k ↦ ⟨id,mul_self_nonneg _⟩⟩,?_⟩
  intro S
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact ⟨T.c i,⟨i,by simp⟩,by simp⟩
  obtain ⟨k,hk⟩ := h
  have e : S = univ := eq_univ_of_forall fun l ↦ by rw [Subsingleton.elim l k]; exact hk
  subst S
  exact ⟨T.c j,⟨j,by simp⟩,by simp⟩

def dummy (G : Type) [AddCommGroup G] : Menu G where
  size := 1
  q := fun _ ↦ 0
  h := fun _ ↦ 0
  c := fun _ ↦ 0
  valid := fun _ ↦ by simp [W]
  distinct := fun _ _ _ ↦ Subsingleton.elim ..

namespace Task

variable (J : Task) (b : J.Piece)

def partPath (j : Fin J.s) : Path J.n := if J.owns b j then J.A j else fun _ ↦ none

def partMenu (j : Fin J.s) : Menu J.L.G := if J.owns b j then J.T j else dummy J.L.G

def partDemand (v : Fin J.n) : ℤ := if J.site b v then J.d v else 0

theorem part_live (j) : 0 < (J.partMenu b j).size := by
  unfold partMenu
  split
  · exact J.live j
  exact Nat.one_pos

def part (t : Fin J.L.m) : Task :=
  ⟨J.n,J.s,{ J.L with r := J.L.e t },J.partPath b,J.partMenu b,J.partDemand b,J.part_live b⟩

theorem part_endpoint {j k x a} (e : J.partPath b j k = some (x,a)) :
    J.owns b j ∧ J.A j k = some (x,a) ∧ J.site b x := by
  by_cases h : J.owns b j
  · rw [partPath,ite_eq_left h] at e
    exact ⟨h,e,(J.own_site ⟨k,a,e⟩).mp h⟩
  simp [partPath,h] at e

theorem part_pack {p : ℕ} (ok : J.localPack p) :
    Flow.Tables.pack (J.partPath b) p := by
  intro r B dis bad
  let W := fun i ↦ (B i).filter (J.site b)
  have neg (i) : ¬ balance J.A (W i) := by
    rintro ⟨f,h⟩
    apply bad i
    refine ⟨f,?_⟩
    intro j k l x a y c u v hx hy
    have e := J.part_endpoint b u
    have d := J.part_endpoint b v
    exact h _ _ _ _ _ _ _ e.2.1 d.2.1 (mem_filter.mpr ⟨hx,e.2.2⟩)
      (mem_filter.mpr ⟨hy,d.2.2⟩)
  by_cases live : ∃ x, J.site b x
  · obtain ⟨x,hx⟩ := live
    obtain ⟨U,xu,closedU,pack⟩ := ok x
    exact pack W (fun i j ne ↦ Disjoint.mono (filter_subset _ _) (filter_subset _ _) (dis ne))
      fun i ↦ ⟨fun v hv ↦ J.in_component hx closedU xu v (mem_filter.mp hv).2,neg i⟩
  by_cases pos : 0 < r
  · let i : Fin r := ⟨0,pos⟩
    refine False.elim (neg i ⟨fun _ ↦ true,?_⟩)
    intro j k l x a y c _ _ hx
    exact False.elim (live ⟨x,(mem_filter.mp hx).2⟩)
  omega

theorem part_valid {p g : ℕ} (ok : J.Suitable p g) :
    Valid (J.partPath b) (J.partMenu b) p := by
  refine ⟨J.part_live b,?_,?_,?_,J.part_pack b ok.packing⟩
  · intro j
    unfold partMenu
    split
    · exact ok.exchange j
    exact oneStep fun _ _ ↦ by simp [dummy,UnitTransferOrZero,W]
  · intro j k l x a c u v
    exact ok.separate _ _ _ _ _ _ (J.part_endpoint b u).2.1 (J.part_endpoint b v).2.1
  intro j k
  by_cases h : J.owns b j
  · rw [partPath,partMenu,ite_eq_left h,ite_eq_left h]
    exact ok.missing j k
  rw [partMenu,ite_eq_right h]
  exact fun _ _ ↦ rfl

end Task
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
