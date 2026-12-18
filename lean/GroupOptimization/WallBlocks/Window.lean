module

public import GroupOptimization.WallVisits.Main
public import GroupOptimization.Digraph.ResidualOrdering

/-!
# The path in the setup of Claims C.C and C.D

The claims concern a path after connector interiors have been
absorbed into their preceding clusters. Each remaining vertex can
be reached from some input and reaches some output in its cluster.
No prescribed input-output pairing is required.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths Finset

variable {V : Type*} [DecidableEq V] {D H : Digraph V} {W p l w : ℕ}

structure Normal (P : Chain D W p) : Prop where
  direct : ∀ i h a, let Q := (P.link i h).paths a
    Q.verts = [Q.start,Q.finish]
  enters : ∀ i x, x ∈ (P.cluster i).nodes → ∃ u ∈ (P.cluster i).inputs,
    Relation.ReflTransGen (P.cluster i).graph.Adj u x
  exits : ∀ i x, x ∈ (P.cluster i).nodes → ∃ v ∈ (P.cluster i).outputs,
    Relation.ReflTransGen (P.cluster i).graph.Adj x v

theorem same (P : Chain D W p) {i j : Fin p} {x : V}
    (hi : x ∈ (P.cluster i).nodes) (hj : x ∈ (P.cluster j).nodes) : i = j :=
  Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (P.distinct ne) hi hj

theorem next {i : Fin p} (h : i.val+1 < p) : (after i).val = i.val+1 := Nat.mod_eq_of_lt h

theorem input {P : Chain D W p} (i : Fin p) (h) (a : Fin W) :
    ((P.link i h).paths a).finish ∈ (P.cluster (after i)).inputs :=
  (P.to_in i h) ▸ (show _ ∈ (P.link i h).ends from mem_image_of_mem _ (mem_univ a))

theorem output {P : Chain D W p} (i : Fin p) (h) (a : Fin W) :
    ((P.link i h).paths a).start ∈ (P.cluster i).outputs :=
  (P.from_out i h) ▸ (show _ ∈ (P.link i h).starts from mem_image_of_mem _ (mem_univ a))

variable {P : Chain D W p}

theorem Normal.edge (N : Normal P) {i h x y} (e : (P.link i h).arcGraph.Adj x y) :
    x ∈ (P.cluster i).outputs ∧ y ∈ (P.cluster (after i)).inputs := by
  obtain ⟨a,ha⟩ := e
  unfold DirWalk.HasArc at ha
  rw [N.direct i h a] at ha
  obtain ⟨rfl,rfl⟩ := (show x = _ ∧ y = _ by simpa using ha)
  exact ⟨output i h a,input i h a⟩

theorem Normal.cross (N : Normal P) (i : Fin p) (h) (a : Fin W) :
    P.graph.Adj ((P.link i h).paths a).start ((P.link i h).paths a).finish := by
  refine .inr ⟨i,h,a,?_⟩
  unfold DirWalk.HasArc
  rw [N.direct i h a]
  simp

/-- A nonempty interval of l consecutive clusters. -/
structure Window (p l : ℕ) where
  start : ℕ
  pos : 0 < l
  ok : start+l ≤ p

namespace Window

variable (J : Window p l)

def idx (i : Fin l) : Fin p := ⟨J.start+i.val,by have := J.ok; omega⟩
def first : Fin p := J.idx ⟨0,J.pos⟩
def last : Fin p := J.idx ⟨l-1,Nat.sub_lt J.pos (by decide)⟩
def Interior : Prop := 0 < J.start ∧ J.start+l < p

theorem first_val : J.first.val = J.start := rfl
theorem last_val : J.last.val = J.start+(l-1) := rfl

theorem succ (i : Fin l) (hi : i.val+1 < l) :
    (J.idx i).val+1 < p := by
  have := J.ok
  change J.start+i.val+1 < p
  omega

theorem advance (i : Fin l) (hi : i.val+1 < l) : after (J.idx i) = J.idx (after i) := by
  apply Fin.ext
  rw [next (J.succ i hi)]
  change J.start+i.val+1 = J.start+(after i).val
  rw [next hi,Nat.add_assoc]

theorem wrap (i : Fin l) (hi : ¬i.val+1 < l) :
    J.idx i = J.last ∧ J.idx (after i) = J.first := by
  have hg : i.val+1 = l := by omega
  constructor
  · exact congrArg J.idx (Fin.ext (show i.val = l-1 by omega))
  exact congrArg J.idx (Fin.ext (show (i.val+1)%l = 0 by rw [hg,Nat.mod_self]))

def area (P : Chain D W p) := {v | ∃ i, v ∈ (P.cluster (J.idx i)).nodes}

theorem mem {i : Fin p} {v : V} (hv : v ∈ (P.cluster i).nodes) :
    v ∈ J.area P ↔ J.start ≤ i.val ∧ i.val < J.start+l := by
  constructor
  · rintro ⟨j,hj⟩
    rw [same P hv hj]
    change J.start ≤ J.start+j.val ∧ J.start+j.val < J.start+l
    omega
  rintro ⟨h₁,h₂⟩
  let j : Fin l := ⟨i.val-J.start,by omega⟩
  exact ⟨j,show v ∈ (P.cluster (J.idx j)).nodes by
    rw [show J.idx j = i from Fin.ext (Nat.add_sub_of_le h₁)]
    exact hv⟩

/-- Only an arc leaving the last output may depart from the window.
Only an arc entering the first input may arrive at it. -/
def exterior (P : Chain D W p) (H : Digraph V) : Digraph V where
  Adj x y := H.Adj x y ∧
    (x ∈ J.area P → x ∈ (P.cluster J.last).outputs) ∧
    (y ∈ J.area P → y ∈ (P.cluster J.first).inputs)

theorem leaving (N : Normal P) {x y : V} (e : P.graph.Adj x y)
    (hx : x ∈ J.area P) (hy : y ∉ J.area P) : x ∈ (P.cluster J.last).outputs := by
  rcases e with ⟨i,h⟩|⟨i,h,e⟩
  · obtain ⟨ha,hb,_⟩ := (P.cluster i).sub h
    exact (hy ((J.mem hb).mpr ((J.mem ha).mp hx))).elim
  obtain ⟨ha,hb⟩ := N.edge e
  have h₁ := (J.mem ((P.cluster _).outgoing _ ha)).mp hx
  have h₂ := mt (J.mem ((P.cluster _).incoming _ hb)).mpr hy
  rw [next (h.resolve_left (by decide))] at h₂
  have he : J.last = i := Fin.ext (by rw [J.last_val]; omega)
  rwa [he]

end Window
end GroupOptimization.WallBridge.Blocks
