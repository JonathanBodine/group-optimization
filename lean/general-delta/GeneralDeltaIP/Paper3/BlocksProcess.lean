import GeneralDeltaChallenges.Paper3BlocksAlgorithm
import GeneralDeltaIP.Paper3.Blocks
import GeneralDeltaIP.Paper3.BlocksGauss
import GeneralDeltaIP.Paper3.BlocksShortest

/-!
# Correctness and termination of the deterministic witness loop
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


namespace Code

variable {I E K W J : Type}

variable [Fintype W]

theorem first_single (X : Set W) :
    first (fun i ↦ X = {i}) = label X := by
  cases pick : first (fun i ↦ X = {i}) with
  | none =>
    have hn : ¬∃ i, X = {i} := by rintro ⟨i,hi⟩; exact first_none pick i hi
    rw [label,dite_eq_right hn]
  | some i =>
    have eq : X = {i} := first_some (P := fun j ↦ X = {j}) pick
    rw [eq,label_single]

variable [Fintype E] [Field K] {P H S T : Set E} {s : W → Set E}
  {L D : Set W} {a b : E → E → K}

def routes (P H : Set E) (s : W → Set E) (a b : E → E → K) :=
  fun i y ↦ findPath P H (s i) a b y

theorem classify_eq :
    classify s L D (routes P H s a b) = label ∘ origins P H s L D a b := by
  funext e
  simp only [classify,routes,find_hit,first_single,origins,Function.comp_apply]

theorem stopped_of_none
    (none' : first (route s L (touched s S T) (routes P H s a b)) = none) :
    Stopped P H S T s L a b := by
  intro i li fi j ne fj y mem path
  exact first_none none' (i,j,y) ⟨li,fi,ne,fj,mem,find_hit.mpr path⟩

variable [Fintype I] {M : Matrix I E K} {p : I → E}

def Current (M : Matrix I E K) (p : I → E) (P : Set E)
    (s : W → Set E) (L : Set W) (u : State E) :=
  ∃ m, Witness M P u.S u.T m u.H ∧ Allowed s L u.S u.T ∧ History M p P s L u.S u.T m u.H

def Progress (M : Matrix I E K) (p : I → E) (P : Set E)
    (s : W → Set E) (L : Set W) (u : State E) : State E ⊕ Assignment E W → Prop
  | .inl v => Current M p P s L v ∧ v.H.ncard < u.H.ncard
  | .inr v => EndTest M p P s L v.discard v.tag

theorem decision_ok {u : State E} (lay : Layout P s) (now : Current M p P s L u)
    (ca : Coeff M (u.H ∪ u.S) a) (cb : Coeff M (u.H ∪ u.T) b) :
    Progress M p P s L u (decision s L u (routes P u.H s a b)) := by
  obtain ⟨m,wit,old,past⟩ := now
  unfold decision
  dsimp only
  cases pick : first (route s L (touched s u.S u.T) (routes P u.H s a b)) with
  | none =>
    exact ⟨_,_,_,_,_,_,old,wit,past,ca,cb,stopped_of_none pick,rfl,classify_eq⟩
  | some r =>
    obtain ⟨i,j,y⟩ := r
    obtain ⟨li,fi,ne,fj,hit,has⟩ := first_some pick
    change (findPath P u.H (s i) a b y).out.isSome at has
    cases eq : (findPath P u.H (s i) a b y).out with
    | none => simp [eq] at has
    | some q =>
      have path := find_some eq
      have nw := path.augment wit ca cb (fun h ↦ fi ⟨_,Or.inl h,path.start⟩)
        (fun h ↦ fj ⟨_,Or.inr h,hit⟩)
      have al := insert_allowed lay old li ne fi fj path.start hit
      simp only [routes,eq]
      exact ⟨⟨_,nw,al,.next past ca cb li fi ne fj hit path⟩,path.gains_one⟩

theorem attempt_ok {u : State E} (lay : Layout P s) (now : Current M p P s L u) :
    Progress M p P s L u (attempt M P s L u).out := by
  have wit := now.choose_spec.1
  have left := gauss_table wit.first ((Set.ncard_union_le _ _).trans
    (by rw [wit.a,wit.size]))
  have right := gauss_table wit.second ((Set.ncard_union_le _ _).trans
    (by rw [wit.b,wit.size]))
  exact decision_ok lay now left right

theorem iterate_ok {u : State E} (lay : Layout P s) (now : Current M p P s L u)
    (fuel : ℕ) (enough : u.H.ncard < fuel) :
    let v := (iterate M P s L u fuel).out
    EndTest M p P s L v.discard v.tag := by
  induction fuel generalizing u with
  | zero => omega
  | succ fuel ih =>
    have h := attempt_ok lay now
    rw [iterate]
    cases eq : (attempt M P s L u).out with
    | inr result =>
      rw [eq] at h
      exact h
    | inl v =>
      rw [eq] at h
      obtain ⟨ok,drop⟩ := h
      exact ih ok (by omega)

theorem process_ok (id : Identity M p) (inside : Set.range p ⊆ P)
    (lay : Layout P s) (L : Set W) :
    let v := (process M p P s L).out
    EndTest M p P s L v.discard v.tag := by
  have init : Current M p P s L ⟨∅,∅,Set.range p⟩ :=
    ⟨0,exists_empty id inside,by simp [Allowed],.initial⟩
  apply iterate_ok lay init
  have sz := (exists_empty id inside).size
  simp only [add_zero] at sz
  exact Nat.lt_succ_of_le sz.le

end Code

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
