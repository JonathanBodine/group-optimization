import GeneralDeltaIP.Paper6.ArityAnchor

/-! # No surviving direction is shared by two first-round classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {K D I R : Set E} {q : E → E}

def Live (U : Rows E) (i : E) := ∃ x ∈ U, x i ≠ 0

def Tests (U : Rows E) (D : Set E) (i : E) :=
  ∀ x ∈ U, x i = 0 → ∀ j ∈ D, x j = 0

theorem Tests.union {B : Set E} {i : E} (d : Tests U D i) (b : Tests U B i) :
    Tests U (D ∪ B) i := by
  intro x hx z j hj
  exact Or.elim hj (d x hx z j) (b x hx z j)

variable [Fintype E]

theorem Live.tests {i : E} (hi : i ∈ D) (hl : Live U i)
    (thin : finrank F (project U D) ≤ 1) : Tests U D i := by
  obtain ⟨x,hx,ne⟩ := hl
  let r := restrictCoords F D
  have live : r x ≠ 0 := fun e ↦ ne (congrFun e ⟨i,hi⟩)
  have span : Submodule.span F {r x} = project U D := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_project.mpr ⟨x,hx,rfl⟩))
    rwa [finrank_span_singleton live]
  intro y hy vanish j hj
  have mem : r y ∈ Submodule.span F {r x} :=
    span.symm ▸ (show r y ∈ project U D from mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  have prod : a * x i = 0 := (congrFun ha ⟨i,hi⟩).trans vanish
  have az : a = 0 := (mul_eq_zero.mp prod).resolve_right ne
  rw [az,zero_smul] at ha
  exact congrFun ha.symm ⟨j,hj⟩

theorem Tests.bound {i : E} (h : Tests U D i) : finrank F (project U D) ≤ 1 := by
  let A : Set (↥({i} : Set E)) := Set.univ
  have det : Determines U A D :=
    fun x hx zero ↦ h x hx (zero ⟨i,rfl⟩ (Set.mem_univ _))
  refine det.rank.trans (Submodule.finrank_le _ |>.trans ?_)
  simp [A]

omit [Fintype E] in
theorem Tests.agree {i j : E} (h : Tests U D i) (hj : j ∈ D) (live : Live U j)
    (x : E → F) (hx : x ∈ U) : x i = x j := by
  by_cases zero : x i = 0
  · exact zero.trans (h x hx zero j hj).symm
  obtain ⟨y,hy,ne⟩ := live
  have ny : y i ≠ 0 := fun eq ↦ ne (h y hy eq j hj)
  have bit : ∀ a : F, a ≠ 0 → a = 1 := by decide
  have yi := bit _ ny
  have xi := bit _ zero
  have z := h (x-y) (U.sub_mem hx hy) (by simp [xi,yi]) j hj
  exact xi.trans ((bit _ ne).symm.trans (sub_eq_zero.mp z).symm)

namespace Lower

variable (l : Lower U K q) (a : Anchors U K) (hp : Pivots U q I)
include l a hp

theorem same (i j : E) {u : E} (hi : Tests (center U I) (fiber q (q i)) u)
    (hj : Tests (center U I) (fiber q (q j)) u) : q i = q j := by
  let X := fiber q (q i) ∪ fiber q (q j)
  have w : Whole q X := by
    intro s t eq hs
    rcases hs with h|h
    · exact Or.inl (eq.symm.trans h)
    exact Or.inr (eq.symm.trans h)
  have small : cutOrder U X ≤ 1 := by
    rw [← (clear_eq _ _ _ _ hp w).2]
    exact (cutOrder_le_finrank_project _ _).trans (hi.union hj).bound
  have one := (l.anchor (q i)).union a (l.anchor (q j)) small
  exact l.done _ w small one (show i ∈ X from .inl rfl) (show j ∈ X from .inr rfl)

theorem local_copy (i j : E) (live : Live (center U I) j)
    (eq : ∀ x ∈ center U I, x i = x j) : q i = q j := by
  have li : Live (center U I) i := by
    obtain ⟨x,hx,ne⟩ := live
    exact ⟨x,hx,(eq _ hx).trans_ne ne⟩
  have ti := li.tests (D := fiber q (q i)) rfl ((hp.fiber_rank _).trans_le (l.thin _))
  have tj := live.tests (D := fiber q (q j)) rfl ((hp.fiber_rank _).trans_le (l.thin _))
  exact l.same a hp i j ti (fun x hx z ↦ tj x hx ((eq x hx).symm.trans z))

theorem visible (r : Simplifies (center U I) R) (i : E) :
    ∃ j ∈ R, q j = q i := by
  by_cases h : ∃ v ∈ fiber q (q i), Live (center U I) v
  · obtain ⟨v,hv,x,hx,ne⟩ := h
    obtain ⟨j,hj,eq⟩ := (r.cover v).resolve_left (fun all ↦ ne (all x hx))
    exact ⟨j,hj,(l.local_copy a hp v j (r.live j hj) eq).symm.trans hv⟩
  exfalso
  have any (j : E) : q i = q j := by
    have none (u : E) : Tests (center U I) (fiber q (q i)) u :=
      fun x hx _ v hv ↦ by_contra fun ne ↦ h ⟨v,hv,x,hx,ne⟩
    by_cases hit : ∃ v ∈ fiber q (q j), Live (center U I) v
    · obtain ⟨v,hv,lv⟩ := hit
      exact l.same a hp i j (none v) (lv.tests hv ((hp.fiber_rank _).trans_le (l.thin _)))
    exact l.same a hp i j (none i)
      (fun x hx _ v hv ↦ by_contra fun ne ↦ hit ⟨v,hv,x,hx,ne⟩)
  have one : K.Subsingleton :=
    fun x hx y hy ↦ l.anchor (q i) ⟨hx,(any x).symm⟩ ⟨hy,(any y).symm⟩
  have := Set.ncard_le_one_iff_subsingleton.mpr one
  have many : 6 ≤ K.ncard := a.large
  omega

end Lower

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
