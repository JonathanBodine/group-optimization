import GeneralDeltaChallenges.FlowJourney
import GeneralDeltaIP.FlowBusy.Results
import GeneralDeltaIP.FlowOverlay.Results
import GeneralDeltaIP.FlowPartition.Cover

/-! # An optimal trace and its records along the chain of remaining vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

structure Plan (J : Instance G) (E : Type) (m : ℕ) where
  r : ℕ
  P : ℕ
  M : ℕ
  B : ℕ
  D : ℕ
  N : ℕ
  R : J.Roots E
  H : AddSubgroup G
  A : Atlas J.n G
  τ : ℚ
  b : ℚ
  y : J.Word
  Ls : List (SimpleCycle R.graph)
  W : List (Walk R.graph)
  F : Finset (Fin J.s)
  w : Fin m → J.Offer
  ready : J.Ready r
  trace : Trace R y Ls
  good : A.Good R H b P M B
  complete : Complete w (J.setAside F y) R A H τ b D N B
  len : W.length ≤ M
  sum : ((W.flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum ≤ M
  both : ∀ e ∈ Ls.flatMap (fun c ↦ c.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs
  small : ∀ i ∉ F, y i ≠ J.x i →
    i ∉ J.rare H τ ∧ J.move i (y i) ≠ 0 ∧
    (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
    (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧
    (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
    ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → ∀ s, A.y (v,s) < 1/16

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s}

def d := J.setAside s.F s.y
def u := J.setAside s.Fᶜ s.y
def Q := board s.w s.d

def hist (X : J.Level) : J.Word := fun i ↦ if J.paid X i then s.u i else J.x i
def node (X : J.Level) : J.Node := (X,J.front X s.u,J.net (s.hist X))
def busy (X Y : J.Level) := s.R.busy s.W X ∪ s.R.busy s.W Y

def guess (X Y : J.Level) := J.setAside (s.busy X Y) s.u
def localPart (X Y : J.Level) := J.token X Y (J.setAside (s.busy X Y)ᶜ s.u)

def trial (X Y : J.Level) : J.Trial :=
  ⟨X,Y,J.net (s.hist X),J.net (s.hist Y),s.guess X Y⟩

theorem disjoint : J.separate s.d s.u := by
  intro i ne
  by_cases hi : i ∈ s.F
  · simp [u,setAside,hi]
  exact (ne (by simp [d,setAside,hi])).elim

theorem combine : J.overlay s.d s.u = s.y := by
  funext i
  by_cases h : i ∈ s.F
  · by_cases eq : s.y i = J.x i <;> simp [overlay,d,u,setAside,h,eq]
  simp [overlay,d,u,setAside,h]

theorem changed (h : s.u i ≠ J.x i) : i ∉ s.F ∧ s.u i = s.y i ∧ s.y i ≠ J.x i := by
  by_cases hi : i ∈ s.F
  · exact (h (by simp [u,setAside,hi])).elim
  have eq : s.u i = s.y i := by simp [u,setAside,hi]
  exact ⟨hi,eq,eq ▸ h⟩

theorem disjoint_guess (X Y : J.Level) : J.separate s.d (s.guess X Y) := by
  intro i ne
  simp [guess,setAside,s.disjoint i ne]

theorem few (x : Atlas.hits s.R.graph s.W X ≤ s.B) (y : Atlas.hits s.R.graph s.W Y ≤ s.B) :
    (univ.filter fun i ↦ s.guess X Y i ≠ J.x i).card ≤ 2 * s.B := by
  have sub : (univ.filter fun i ↦ s.guess X Y i ≠ J.x i) ⊆ s.busy X Y := by
    intro i hi
    by_contra out
    exact (mem_filter.mp hi).2 (by simp [guess,setAside,out])
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((s.R.busy_card _ _).trans x) ((s.R.busy_card _ _).trans y)))

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
