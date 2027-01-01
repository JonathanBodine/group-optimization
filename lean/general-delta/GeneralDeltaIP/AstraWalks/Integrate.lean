import GeneralDeltaChallenges.AstraWalksShifts
import GeneralDeltaIP.ClipMinimal.Lists

/-! # Integrating edge costs on a linkage -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}



open Clip

variable [AddCommGroup G] {c : State V → State V → G} {R W : State V → G}
    {P Q : DirPath D}

def Flat (c : State V → State V → G) (R : State V → G) (x y : State V) :=
  c x y + R x - R y = 0

private theorem change_values {L : List (State V)}
    (h : L.IsChain (Flat c R)) (u : G) (a : ∀ x ∈ L, W x = R x - u) :
    L.IsChain (Flat c W) := by
  refine chain_iff.mpr ?_
  intro x y m
  obtain ⟨l,r⟩ := List.of_mem_zip m
  unfold Flat
  rw [a x l,a y (List.mem_of_mem_tail r)]
  convert chain_iff.mp h x y m using 1
  unfold Flat
  abel

private theorem line (c : State V → State V → G) (L : List (State V)) (nd : L.Nodup) :
    ∃ R, L.IsChain (Flat c R) := by
  induction L with
  | nil => exact ⟨fun _ ↦ 0,by simp⟩
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    obtain ⟨R,h⟩ := ih b
    cases L with
    | nil => exact ⟨R,by simp⟩
    | cons y L =>
      let W (v) := if v = x then R y - c x y else R v
      have same (v) (u : v ∈ y :: L) : W v = R v := ite_eq_right (fun e : v = x ↦ a (e ▸ u))
      refine ⟨W,List.isChain_cons_cons.mpr ⟨?_,change_values h 0
        (fun v u ↦ by rw [same v u,sub_zero])⟩⟩
      unfold Flat
      rw [same y (by simp),show W x = _ from ite_eq_left rfl]
      abel

theorem glue (L : Linkage D n) (v : Fin n → State V → G) :
    ∃ W : State V → G, ∀ i, ∀ x ∈ (L.paths i).verts, W x = v i x := by
  refine ⟨fun x ↦ if h : L.UsesVertex x then v h.choose x else 0,?_⟩
  intro i x hx
  have u : L.UsesVertex x := ⟨i,hx⟩
  have e : u.choose = i := by
    by_contra ne
    exact L.disjoint ne u.choose_spec hx
  simp only [dite_eq_left u,e]

theorem integrate (c : State V → State V → G) (L : Linkage D n) :
    ∃ R, ∀ i, (L.paths i).verts.IsChain (Flat c R) := by
  choose v h using fun i ↦ line c _ (L.paths i).nodup
  obtain ⟨W,u⟩ := glue L v
  exact ⟨W,fun i ↦ change_values (h i) 0 (fun x m ↦ by rw [u i x m,sub_zero])⟩

theorem constant (h : P.verts.IsChain (Flat c R)) (k : P.verts.IsChain (Flat c W)) :
    ∀ x ∈ P.verts, R x - W x = R P.start - W P.start := by
  let A : Set (State V) := {x | R x - W x = R P.start - W P.start}
  have both : P.verts.IsChain (fun x y ↦ Flat c R x y ∧ Flat c W x y) :=
    chain_iff.mpr fun x y a ↦ ⟨chain_iff.mp h x y a,chain_iff.mp k x y a⟩
  refine propagate (A := A) both ?_ P.nonempty rfl
  intro x y a u
  have r := sub_eq_zero.mp a.1
  have s := sub_eq_zero.mp a.2
  change R y - W y = _
  rw [← r,← s,add_sub_add_left_eq_sub]
  exact u

theorem follow (h : P.verts.IsChain (Flat c R)) (u : G)
    (a : ∀ x ∈ P.verts, W x = R x - u) (e : P.toDirWalk.HasArc x y) :
    c x y + W x - W y = 0 := chain_iff.mp (change_values h u a) _ _ e

theorem subarc (a : Q.IsSubpath P) (e : Q.toDirWalk.HasArc x y) :
    P.toDirWalk.HasArc x y :=
  chain_iff.mp ((show P.verts.IsChain P.toDirWalk.HasArc from
    chain_iff.mpr (fun _ _ m ↦ m)).infix a) _ _ e


end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns

