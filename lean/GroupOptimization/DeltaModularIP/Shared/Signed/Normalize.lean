import GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal
import GroupOptimization.DeltaModularIP.Shared.Grid.Thinning

/-! # Signed paths with their exact vertex sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

/-- Both bits between a pair are allowed. Loops are immaterial for simple paths. -/
structure Net (V : Type) where
  adj : V → V → ZMod 2 → Prop
  symm : ∀ ⦃x y b⦄, adj x y b → adj y x b
  ne : ∀ ⦃x y b⦄, adj x y b → x ≠ y

variable {V : Type}

abbrev Cost (V : Type) := V → V → ℕ

/-- The last argument records the cost with respect to an arbitrary
directed edge cost function. -/
inductive Trip (G : Net V) (w : Cost V) : V → V → ZMod 2 → Set V → ℕ → Prop
  | nil (x : V) : Trip G w x x 0 {x} 0
  | step {x y z b c S d} (adj : G.adj x y b) (away : x ∉ S)
      (tail : Trip G w y z c S d) : Trip G w x z (b+c) (insert x S) (w x y + d)

def Path (G : Net V) (x y : V) (b : ZMod 2) (S : Set V) := Trip G 0 x y b S 0

def Joined (G : Net V) (B : Set V) (x y : V) := ∃ b S, S ⊆ B ∧ Path G x y b S

def Connected (G : Net V) (B : Set V) := ∀ x ∈ B, ∀ y ∈ B, Joined G B x y

def Odd (G : Net V) (T S : Set V) := ∃ x ∈ T, ∃ y ∈ T, Path G x y 1 S

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Elementary operations on simple signed paths with costs -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed.Trip

variable {V : Type} {G : Net V} {w : Cost V} {x y z : V}
  {b c : ZMod 2} {S T : Set V} {d e : ℕ}

theorem left (h : Trip G w x y b S d) : x ∈ S := by
  cases h <;> simp

theorem right (h : Trip G w x y b S d) : y ∈ S := by
  induction h with
  | nil => simp
  | step _ _ _ ih => exact Set.mem_insert_of_mem _ ih

theorem same (h : Trip G w x y b S d) (eq : x = y) : b = 0 ∧ S = {x} ∧ d = 0 := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | step _ away tail => exact False.elim (away (eq.symm ▸ tail.right))

/-- Concatenation preserves simplicity when only the meeting vertex can be shared. -/
theorem merge (h : Trip G w x y b S d) (k : Trip G w y z c T e)
    (sub : S ∩ T ⊆ {y}) : Trip G w x z (b+c) (S ∪ T) (d+e) := by
  induction h with
  | nil =>
    rw [zero_add, zero_add, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr k.left)]
    exact k
  | @step x u y a b S d adj away tail ih =>
    have out : x ∉ T := by
      intro hx
      have eq : x = y := sub ⟨Set.mem_insert _ _, hx⟩
      exact away (eq.symm ▸ tail.right)
    rw [add_assoc, add_assoc, Set.insert_union]
    exact step adj (fun hx ↦ hx.elim away out)
      (ih k (fun _ hv ↦ sub ⟨Set.mem_insert_of_mem _ hv.1, hv.2⟩))

theorem edge (w : Cost V) (h : G.adj x y b) : Trip G w x y b {x,y} (w x y) := by
  simpa using step h (show x ∉ ({y} : Set V) from G.ne h) (nil (G := G) (w := w) y)

theorem reverse (h : Trip G w x y b S d) (sym : ∀ u v, w u v = w v u) :
    Trip G w y x b S d := by
  induction h with
  | nil => exact nil _
  | @step x u y a b S d adj away tail ih =>
    have m := ih.merge (edge w (G.symm adj)) (by
      intro v hv
      rcases hv.2 with h | h
      · exact h
      · have hx : v = x := h
        exact False.elim (away (hx ▸ hv.1)))
    have sets : S ∪ {u,x} = insert x S := by
      have := tail.left
      grind
    rw [sets, add_comm b a, sym u x, Nat.add_comm d] at m
    exact m

/-- Cutting at the first vertex contributes the trivial initial path. -/
private theorem splitFirst (h : Trip G w x y b S d) :
    ∃ a c L R l r, Trip G w x x a L l ∧ Trip G w x y c R r ∧
      L ∪ R = S ∧ L ∩ R = {x} ∧ a+c = b ∧ l+r = d := by
  have sub := Set.singleton_subset_iff.mpr h.left
  exact ⟨0, b, {x}, S, 0, d, nil _, h, Set.union_eq_self_of_subset_left sub,
    Set.inter_eq_self_of_subset_left sub, zero_add _, zero_add _⟩

theorem split (h : Trip G w x y b S d) (hz : z ∈ S) :
    ∃ a c L R l r, Trip G w x z a L l ∧ Trip G w z y c R r ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b ∧ l+r = d := by
  induction h with
  | nil x =>
    have eq : z = x := hz
    subst z
    exact splitFirst (nil _)
  | @step x u y a b S d adj away tail ih =>
    rcases hz with eq | hz
    · subst z
      exact splitFirst (step adj away tail)
    obtain ⟨p,q,L,R,l,r,hL,hR,union,meet,rfl,rfl⟩ := ih hz
    rw [← union] at away
    refine ⟨a+p,q,insert x L,R,w x u+l,r,step adj (fun hx ↦ away (.inl hx)) hL,
      hR, ?_, ?_, add_assoc _ _ _, add_assoc _ _ _⟩
    · rw [Set.insert_union, union]
    · rw [← meet]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      grind

theorem path (h : Trip G w x y b S d) : Path G x y b S := by
  induction h with
  | nil => exact nil _
  | step adj away _ ih => exact step adj away ih

theorem recost (h : Trip G w x y b S d) (v : Cost V) : ∃ e, Trip G v x y b S e := by
  induction h with
  | nil => exact ⟨_, nil _⟩
  | step adj away _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, step adj away tail⟩

end GroupOptimization.DeltaModularIP.Shared.Signed.Trip

/-! # Splitting and concatenating signed paths -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

namespace Path

variable {V : Type} {G : Net V} {x y z : V} {b c : ZMod 2} {S T : Set V}

theorem nil (x : V) : Path G x x 0 {x} := Trip.nil x

theorem step (adj : G.adj x y b) (away : x ∉ S) (tail : Path G y z c S) :
    Path G x z (b+c) (insert x S) := Trip.step adj away tail

theorem edge (h : G.adj x y b) : Path G x y b {x,y} := Trip.edge 0 h

theorem left (h : Path G x y b S) : x ∈ S := Trip.left h

theorem right (h : Path G x y b S) : y ∈ S := Trip.right h

theorem same (h : Path G x y b S) (eq : x = y) : b = 0 ∧ S = {x} := by
  obtain ⟨hb,hS,_⟩ := Trip.same h eq
  exact ⟨hb,hS⟩

theorem reverse (h : Path G x y b S) : Path G y x b S :=
  Trip.reverse h (fun _ _ ↦ rfl)

theorem merge (h : Path G x y b S) (k : Path G y z c T) (sub : S ∩ T ⊆ {y}) :
    Path G x z (b+c) (S ∪ T) := Trip.merge h k sub

theorem split (h : Path G x y b S) (hz : z ∈ S) :
    ∃ a c L R, Path G x z a L ∧ Path G z y c R ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b := by
  obtain ⟨a,c,L,R,l,r,hL,hR,union,meet,parity,_⟩ := Trip.split h hz
  exact ⟨a,c,L,R,hL.path,hR.path,union,meet,parity⟩

theorem cost (h : Path G x y b S) (w : Cost V) : ∃ d, Trip G w x y b S d :=
  Trip.recost h w

end Path

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Reachability and paths joining distinct old vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Net.clean (G : Net V) : Net V where
  adj u v b := G.adj u v b ∧ b = 0
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,h.2⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def Net.shift (G : Net V) (p : V → ZMod 2) : Net V where
  adj u v b := G.adj u v (p u + b + p v)
  symm := by
    intro x y b h
    rw [show p y + b + p x = p x + b + p y by ac_rfl]
    exact G.symm h
  ne := fun _ _ _ h ↦ G.ne h

def Net.Sub (G H : Net V) := ∀ ⦃x y b⦄, G.adj x y b → H.adj x y b

def Joins (G : Net V) (A B : Set V) (b : ZMod 2) :=
  ∃ x ∈ A, ∃ y ∈ B, G.adj x y b

def Reaches (G : Net V) (D : Set V) :=
  Relation.ReflTransGen (fun u v ↦ (∃ b, G.adj u v b) ∧ v ∈ D)

def Ear (G : Net V) (B : Set V) (x y : V) (b : ZMod 2) (S : Set V) :=
  Path G x y b S ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ S ∩ B ⊆ {x,y}

def Closed (G : Net V) (D B : Set V) :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ b S, Path G x y b S → S ⊆ D → S ⊆ B

def Anchored (G : Net V) (T B : Set V) :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ (u v : V) (a b : ZMod 2) (L R : Set V),
    u ∈ T ∧ v ∈ T ∧ Path G x u a L ∧ Path G y v b R ∧ L ⊆ B ∧ R ⊆ B ∧ Disjoint L R

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Reachability via simple signed paths -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G : Net V} {A B D S : Set V} {x y z : V}
    {w : Cost V} {d : ℕ} {b : ZMod 2}

theorem Trip.finite (h : Trip G w x y b S d) : S.Finite := by
  induction h with
  | nil => exact Set.finite_singleton _
  | step _ _ _ ih => exact ih.insert _

theorem Path.finite (h : Path G x y b S) : S.Finite := Trip.finite h

theorem Trip.reaches (h : Trip G w x y b S d) (sub : S ⊆ D) : Reaches G D x y := by
  induction h with
  | nil => exact .refl
  | step adj _ tail ih =>
    have rest := (Set.insert_subset_iff.mp sub).2
    exact Relation.ReflTransGen.head ⟨⟨_,adj⟩,rest tail.left⟩ (ih rest)

namespace Joined

theorem refl (hx : x ∈ D) : Joined G D x x :=
  ⟨_,_,Set.singleton_subset_iff.mpr hx,Path.nil x⟩

theorem single (edge : G.adj x y b) (hx : x ∈ D) (hy : y ∈ D) : Joined G D x y :=
  ⟨_,_,Set.insert_subset_iff.mpr ⟨hx,Set.singleton_subset_iff.mpr hy⟩,Path.edge edge⟩

theorem left (h : Joined G D x y) : x ∈ D := by
  obtain ⟨_,_,sub,p⟩ := h
  exact sub p.left

theorem right (h : Joined G D x y) : y ∈ D := by
  obtain ⟨_,_,sub,p⟩ := h
  exact sub p.right

theorem symm (h : Joined G D x y) : Joined G D y x := by
  obtain ⟨_,_,sub,p⟩ := h
  exact ⟨_,_,sub,p.reverse⟩

theorem mono (h : Joined G A x y) (sub : A ⊆ B) : Joined G B x y := by
  obtain ⟨_,_,small,p⟩ := h
  exact ⟨_,_,small.trans sub,p⟩

theorem reaches (h : Joined G D x y) : Reaches G D x y := by
  obtain ⟨_,_,sub,p⟩ := h
  exact Trip.reaches p sub

/-- A repeated endpoint only needs the initial part of the existing path. -/
theorem extend (h : Joined G D x y) (edge : G.adj y z b) (hz : z ∈ D) :
    Joined G D x z := by
  obtain ⟨_,S,sub,p⟩ := h
  by_cases mem : z ∈ S
  · obtain ⟨_,_,_,_,first,_,rfl,_,_⟩ := p.split mem
    exact ⟨_,_,Set.subset_union_left.trans sub,first⟩
  exact ⟨_,_,Set.insert_subset_iff.mpr ⟨hz,sub⟩,
    (Path.step (G.symm edge) mem p.reverse).reverse⟩

end Joined

theorem route :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} (G : Net V) (D : Set V) (x y : V), x ∈ D →
      (Reaches G D x y ↔ Joined G D x y) := by
  intro V G D x y hx
  refine ⟨fun h ↦ ?_,Joined.reaches⟩
  induction h with
  | refl => exact Joined.refl hx
  | tail _ edge ih =>
    obtain ⟨⟨_,adj⟩,mem⟩ := edge
    exact ih.extend adj mem

theorem Joined.trans (h : Joined G D x y) (k : Joined G D y z) : Joined G D x z :=
  (route G D x z h.left).mp (Relation.ReflTransGen.trans h.reaches k.reaches)

theorem Connected.union (ha : Connected G A) (hb : Connected G B) (meet : (A ∩ B).Nonempty) :
    Connected G (A ∪ B) := by
  obtain ⟨z,za,zb⟩ := meet
  have toZ (u) (hu : u ∈ A ∪ B) : Joined G (A ∪ B) u z := by
    rcases hu with left | right
    · exact (ha u left z za).mono Set.subset_union_left
    exact (hb u right z zb).mono Set.subset_union_right
  exact fun x hx y hy ↦ (toZ x hx).trans (toZ y hy).symm

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Testing path closure on ears -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G : Net V} {B D : Set V}

/-- Split at an internal vertex of the old set until only ears remain. -/
private theorem inside
    (test : ∀ u v a T, Ear G B u v a T → T ⊆ D → T ⊆ B)
    {x y : V} {b : ZMod 2} {S : Set V}
    (hx : x ∈ B) (hy : y ∈ B) (p : Path G x y b S) (sub : S ⊆ D) : S ⊆ B := by
  by_cases same : x = y
  · rw [(p.same same).2]
    exact Set.singleton_subset_iff.mpr hx
  by_cases ends : S ∩ B ⊆ {x,y}
  · exact test _ _ _ _ ⟨p,hx,hy,same,ends⟩ sub
  obtain ⟨z,⟨hz,hb⟩,other⟩ := Set.not_subset.mp ends
  obtain ⟨_,_,L,R,left,right,union,meet,_⟩ := p.split hz
  have smallL : L ⊂ S := by
    refine ⟨Set.subset_union_left.trans_eq union,fun h ↦ ?_⟩
    have eq : y = z := show y ∈ ({z} : Set V) from meet ▸
      (show y ∈ L ∩ R from ⟨h p.right,right.right⟩)
    exact other (.inr eq.symm)
  have smallR : R ⊂ S := by
    refine ⟨Set.subset_union_right.trans_eq union,fun h ↦ ?_⟩
    have eq : x = z := show x ∈ ({z} : Set V) from meet ▸
      (show x ∈ L ∩ R from ⟨left.left,h p.left⟩)
    exact other (.inl eq.symm)
  rw [← union]
  exact Set.union_subset (inside test hx hb left (smallL.1.trans sub))
    (inside test hb hy right (smallR.1.trans sub))
termination_by S.ncard
decreasing_by
  · exact Set.ncard_lt_ncard smallL p.finite
  · exact Set.ncard_lt_ncard smallR p.finite

theorem earCriterion :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} (G : Net V) (D B : Set V),
      Closed G D B ↔ ∀ x y b S, Ear G B x y b S → S ⊆ D → S ⊆ B := by
  intro V G D B
  constructor
  · rintro closed x y b S ⟨p,hx,hy,_,_⟩
    exact closed x hx y hy b S p
  exact fun test _ hx _ hy _ _ ↦ inside test hx hy

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Switching potentials on simple paths and extending over ears -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Net.fixed (G : Net V) (p : V → ZMod 2) : Net V where
  adj u v b := G.adj u v b ∧ b = p u + p v
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,h.2.trans (add_comm ..)⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def Balanced (G : Net V) (B : Set V) (p : V → ZMod 2) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ b, G.adj x y b → b = p x + p y

def Colored (G : Net V) (T B : Set V) (p : V → ZMod 2) :=
  T ⊆ B ∧ (∀ t ∈ T, p t = 0) ∧ Anchored (G.fixed p) T B

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Switching signed paths and coloring their internal vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G H : Net V} {x y : V} {b : ZMod 2} {S : Set V}
  {p : V → ZMod 2} {w : Cost V} {d : ℕ}

theorem Trip.transfer (h : Trip G w x y b S d)
    (edges : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.adj u v c → H.adj u v c) :
    Trip H w x y b S d := by
  induction h with
  | nil => exact .nil _
  | step adj away tail ih =>
    exact .step (edges _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ tail.left) _ adj)
      away (ih fun u hu v hv ↦ edges u (Set.mem_insert_of_mem _ hu) v (Set.mem_insert_of_mem _ hv))

theorem Path.transfer (h : Path G x y b S)
    (edges : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.adj u v c → H.adj u v c) :
    Path H x y b S := Trip.transfer h edges

theorem Path.sub (h : Path G x y b S) (sub : G.Sub H) : Path H x y b S :=
  h.transfer (fun _ _ _ _ _ e ↦ sub e)

theorem Trip.fixed (h : Trip (G.fixed p) w x y b S d) : b = p x + p y := by
  induction h with
  | nil => exact (CharTwo.add_self_eq_zero _).symm
  | step adj _ _ ih =>
    rw [adj.2,ih,add_assoc,← add_assoc (p _) (p _) (p _),CharTwo.add_self_eq_zero,zero_add]

theorem Path.fixed (h : Path (G.fixed p) x y b S) : b = p x + p y :=
  Trip.fixed h

theorem Trip.shift (h : Trip G w x y b S d) (p : V → ZMod 2) :
    Trip (G.shift p) w x y (p x + b + p y) S d := by
  induction h with
  | nil => rw [add_zero,CharTwo.add_self_eq_zero]; exact .nil _
  | @step x u y a b S d adj away _ ih =>
    have edge : (G.shift p).adj x u (p x + a + p u) := by
      change G.adj x u (p x + (p x + a + p u) + p u)
      rwa [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have sum : p x + a + p u + (p u + b + p y) = p x + (a + b) + p y := by
      rw [← add_assoc,← add_assoc,add_assoc (p x + a),CharTwo.add_self_eq_zero,
        add_zero,add_assoc (p x)]
    rw [← sum]
    exact .step edge away ih

theorem Path.shift (h : Path G x y b S) (p : V → ZMod 2) :
    Path (G.shift p) x y (p x + b + p y) S := Trip.shift h p

/-- Work back from the final vertex, assigning the new first vertex at each step.
Simplicity ensures that the assignment preserves every edge of the tail. -/
private theorem color_tail (h : Trip G w x y b S d) (p : V → ZMod 2) :
    ∃ q : V → ZMod 2, (∀ v ∉ S, q v = p v) ∧ q y = p y ∧ Path (G.fixed q) x y b S := by
  classical
  induction h with
  | nil => exact ⟨p,fun _ _ ↦ rfl,rfl,.nil _⟩
  | @step x u y a b S d adj away tail ih =>
    obtain ⟨q,out,last,path⟩ := ih
    let r := Function.update q x (a + q u)
    have same (v : V) (hv : v ∈ S) : r v = q v :=
      Function.update_of_ne (fun e : v = x ↦ away (e ▸ hv)) _ _
    refine ⟨r,?_,(same y tail.right).trans last,Path.step (y := u) (b := a) ?_ away ?_⟩
    · intro v hv
      exact (Function.update_of_ne (fun e : v = x ↦ hv (.inl e)) _ _).trans
        (out v (fun h ↦ hv (.inr h)))
    · refine ⟨adj,?_⟩
      rw [same u tail.left,show r x = a + q u from Function.update_self ..,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · apply path.transfer
      intro v hv z hz c edge
      exact ⟨edge.1,by rw [same v hv,same z hz,edge.2]⟩

theorem colorPath :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} (G : Net V) (p : V → ZMod 2) (B : Set V) (x y : V) b S,
      Path G x y b S → S ∩ B ⊆ {x,y} → b = p x + p y →
      ∃ q : V → ZMod 2, Set.EqOn q p B ∧ q x = p x ∧ q y = p y ∧ Path (G.fixed q) x y b S := by
  intro V G p B x y b S h meet label
  obtain ⟨q,out,last,path⟩ := color_tail h p
  have first : q x = p x := by
    have eq := path.fixed.symm.trans label
    rw [last] at eq
    exact add_right_cancel eq
  refine ⟨q,?_,first,last,path⟩
  intro v hv
  by_cases inside : v ∈ S
  · rcases meet ⟨inside,hv⟩ with e|e
    · exact e.symm ▸ first
    · exact (show v = y from e).symm ▸ last
  exact out v inside

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Zero clique models and unused branches of a packing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

structure Model (G : Net V) (B : I → Set V) : Prop where
  active : ∀ i, (B i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (B i) (B j))
  tree : ∀ i, Connected G.clean (B i)
  link : ∀ i j, i ≠ j → Joins G (B i) (B j) 0

/-- Every marked vertex has two disjoint ways out through its own
branch to any two other branches. -/
structure Rooted (G : Net V) (B : I → Set V) (r : I → V) : Prop extends Model G B where
  root : ∀ i, r i ∈ B i
  cross : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    ∃ x y S, Path G x y 0 S ∧ S ⊆ B i ∧ r i ∈ S ∧
      (∃ z ∈ B j, G.adj z x 0) ∧ (∃ z ∈ B l, G.adj y z 0)

def Extra (G : Net V) (k : ℕ) : Prop :=
  ∃ (p : V → ZMod 2) (B : Fin k × Bool → Set V), Model (G.shift p) B ∧
    ∀ i, Joins (G.shift p) (B (i,false)) (B (i,true)) 1

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Separating the two edges on each matched pair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V : Type} {n : ℕ}

structure SimpleExtra (G : Net V) (B : Fin n × Bool → Set V) : Prop extends Model G B where
  unique : ∀ ⦃x y a b⦄, G.adj x y a → G.adj x y b → a = b
  room : ∀ i, (B i).Nontrivial
  extra : ∀ i, Joins G (B (i,false)) (B (i,true)) 1

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Extending disjoint routes by paths into the old vertex set -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed.EarExtension

variable {V : Type} {G : Net V} {T B S L R : Set V} {x y u v : V} {a b c : ZMod 2}

/-- The conclusion of anchoring for one ordered pair. -/
def Paired (G : Net V) (T D : Set V) (x y : V) : Prop :=
  ∃ (u v : V) (a b : ZMod 2) (L R : Set V),
    u ∈ T ∧ v ∈ T ∧ Path G x u a L ∧ Path G y v b R ∧ L ⊆ D ∧ R ⊆ D ∧ Disjoint L R

theorem Paired.symm (h : Paired G T B x y) : Paired G T B y x := by
  obtain ⟨u,v,a,b,L,R,hu,hv,p,q,l,r,d⟩ := h
  exact ⟨v,u,b,a,R,L,hv,hu,q,p,r,l,d.symm⟩

/-- Each incoming path meets the old set only at its last vertex.
Disjoint paths there can therefore be used unchanged. -/
theorem via (anchor : Anchored G T B) (hu : u ∈ B) (hv : v ∈ B)
    (p : Path G x u a L) (q : Path G y v b R)
    (l : L ⊆ B ∪ S) (r : R ⊆ B ∪ S) (d : Disjoint L R)
    (left : L ∩ B ⊆ {u}) (right : R ∩ B ⊆ {v}) :
    Paired G T (B ∪ S) x y := by
  have ne : u ≠ v := fun eq ↦ Set.disjoint_left.mp d (eq ▸ p.right) q.right
  obtain ⟨s,t,i,j,A,C,hs,ht,f,g,aa,cc,ac⟩ := anchor u hu v hv ne
  have la : L ∩ A ⊆ {u} := fun _ h ↦ left ⟨h.1, aa h.2⟩
  have rc : R ∩ C ⊆ {v} := fun _ h ↦ right ⟨h.1, cc h.2⟩
  refine ⟨s,t,_,_,_,_,hs,ht,p.merge f la,q.merge g rc,Set.union_subset l
    (aa.trans Set.subset_union_left),Set.union_subset r (cc.trans Set.subset_union_left),?_⟩
  rw [Set.disjoint_left] at ac d ⊢
  rintro i (il | ia) (ir | ic)
  · exact d il ir
  · have eq : i = u := left ⟨il, cc ic⟩
    exact ac f.left (eq ▸ ic)
  · have eq : i = v := right ⟨ir, aa ia⟩
    exact ac (eq ▸ ia) g.left
  · exact ac ia ic

/-- Two disjoint subpaths of the ear ending at opposite old vertices. -/
theorem along (anchor : Anchored G T B) (ear : Ear G B u v c S)
    (p : Path G x u a L) (q : Path G y v b R)
    (l : L ⊆ S) (r : R ⊆ S) (d : Disjoint L R) : Paired G T (B ∪ S) x y := by
  obtain ⟨_,hu,hv,_,ends⟩ := ear
  apply via anchor hu hv p q (l.trans Set.subset_union_right)
    (r.trans Set.subset_union_right) d
  · intro i hi
    rcases ends ⟨l hi.1,hi.2⟩ with eq | eq
    · exact eq
    · have e : i = v := eq
      exact False.elim (Set.disjoint_left.mp d (e ▸ hi.1) q.right)
  · intro i hi
    rcases ends ⟨r hi.1,hi.2⟩ with eq | eq
    · exact False.elim (Set.disjoint_left.mp d p.right (eq ▸ hi.1))
    · exact eq

end GroupOptimization.DeltaModularIP.Shared.Signed.EarExtension

/-! # Anchoring is preserved by adjoining an ear -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

namespace EarExtension

variable {V : Type} {G : Net V} {T B S : Set V} {x y u v : V} {b : ZMod 2}

/-- Cutting first at one vertex locates the other on one of the two pieces.
Cut that piece again and discard the intervening segment. -/
theorem both (anchor : Anchored G T B) (ear : Ear G B u v b S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Paired G T (B ∪ S) x y := by
  obtain ⟨_,_,L,R,p,q,un,inter,_⟩ := ear.1.split hx
  rw [← un] at hy
  rcases hy with hy | hy
  · obtain ⟨_,_,A,C,f,g,ac,meet,_⟩ := p.split hy
    apply Paired.symm
    apply along anchor ear f.reverse q
    · rw [← un, ← ac]
      exact Set.subset_union_left.trans Set.subset_union_left
    · rw [← un]
      exact Set.subset_union_right
    rw [Set.disjoint_left]
    intro i ia ir
    have ix : i = x := inter.subset ⟨ac.subset (.inl ia),ir⟩
    exact ne (meet.subset ⟨ix ▸ ia,g.right⟩)
  · obtain ⟨_,_,A,C,f,g,ac,meet,_⟩ := q.split hy
    apply along anchor ear p.reverse g
    · rw [← un]
      exact Set.subset_union_left
    · rw [← un, ← ac]
      exact Set.subset_union_right.trans Set.subset_union_right
    rw [Set.disjoint_left]
    intro i il ic
    have ix : i = x := inter.subset ⟨il,ac.subset (.inr ic)⟩
    exact ne (meet.subset ⟨f.left,ix ▸ ic⟩)

/-- The new vertex can go to the first end, as the other vertex is off the ear. -/
theorem single (anchor : Anchored G T B) (ear : Ear G B u v b S)
    (hx : x ∈ S) (new : x ∉ B) (hy : y ∈ B) (off : y ∉ S) :
    Paired G T (B ∪ S) x y := by
  obtain ⟨p,hu,hv,_,ends⟩ := ear
  obtain ⟨_,_,L,R,f,g,un,inter,_⟩ := p.split hx
  have ls : L ⊆ S := Set.subset_union_left.trans un.subset
  apply via anchor hu hy f.reverse (Path.nil y) (ls.trans Set.subset_union_right)
    (Set.singleton_subset_iff.mpr (.inl hy))
  · exact Set.disjoint_singleton_right.mpr (fun h ↦ off (ls h))
  · intro i hi
    rcases ends ⟨ls hi.1,hi.2⟩ with eq | eq
    · exact eq
    · have iv : i = v := eq
      have vx : v = x := inter.subset ⟨iv ▸ hi.1,g.right⟩
      exact False.elim (new (vx ▸ hv))
  · exact Set.inter_subset_left

end EarExtension

open EarExtension in
theorem earExtension :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} (G : Net V) (T B : Set V), Anchored G T B →
      ∀ x y b S, Ear G B x y b S → Anchored G T (B ∪ S) := by
  intro V G T B anchor u v b S ear x hx y hy ne
  by_cases oldx : x ∈ B
  · by_cases oldy : y ∈ B
    · obtain ⟨s,t,i,j,A,C,hs,ht,f,g,l,r,d⟩ := anchor x oldx y oldy ne
      exact ⟨s,t,i,j,A,C,hs,ht,f,g,l.trans Set.subset_union_left,
        r.trans Set.subset_union_left,d⟩
    have ys := hy.resolve_left oldy
    by_cases xs : x ∈ S
    · exact both anchor ear xs ys ne
    · exact (single anchor ear ys oldy oldx xs).symm
  have xs := hx.resolve_left oldx
  by_cases ys : y ∈ S
  · exact both anchor ear xs ys ne
  · exact single anchor ear xs oldx (hy.resolve_right ys) ys

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Collapsing whole connected zero sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Net.image (G : Net V) (π : V → I) : Net I where
  adj i j b := i ≠ j ∧ ∃ x y, π x = i ∧ π y = j ∧ G.adj x y b
  ne := fun _ _ _ h ↦ h.1
  symm := by
    rintro i j b ⟨ne,x,y,h,g,k⟩
    exact ⟨ne.symm,y,x,g,h,G.symm k⟩

def Snap (B : I → Set V) (r : I → V) (F : Set I) (π : V → V) : Prop :=
  (∀ i ∈ F, ∀ x ∈ B i, π x = r i) ∧
  (∀ x, (∀ i ∈ F, x ∉ B i) → π x = x)

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Clique branches and the obstruction from an extra matching -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

/-- Two networks have the same set of unlabelled adjacencies. -/
def Parallel (G H : Net V) :=
  ∀ x y, (∃ b, G.adj x y b) ↔ ∃ b, H.adj x y b

def Full (G : Net V) (C : I → Set V) : Prop :=
  (∀ i, (C i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
  (∀ i, Connected G (C i)) ∧ ∀ i j, i ≠ j → ∃ b, Joins G (C i) (C j) b

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Every ear of a colored set has the prescribed gain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

theorem Net.fixed_le (G : Net V) (p : V → ZMod 2) : (G.fixed p).Sub G := fun _ _ _ h ↦ h.1

theorem earColor :
    ∀ {V : Type} (G : Net V) (D T B : Set V) (p : V → ZMod 2),
      (∀ S ⊆ D, ¬ Odd G T S) → B ⊆ D → Colored G T B p →
      ∀ x y b S, Ear G B x y b S → S ⊆ D → b = p x + p y := by
  intro V G D T B p quiet sub colored x y b S ear inside
  obtain ⟨_,zero,fan⟩ := colored
  obtain ⟨path,hx,hy,diff,outer⟩ := ear
  obtain ⟨u,v,a,c,L,R,hu,hv,left,right,lb,rb,dis⟩ := fan x hx y hy diff
  have first : L ∩ S ⊆ {x} := by
    rintro i ⟨h,s⟩
    rcases outer ⟨s,lb h⟩ with m|m
    · exact m
    exact False.elim (Set.disjoint_left.mp dis h
      ((show i = y from m).symm ▸ right.left))
  have last : (L ∪ S) ∩ R ⊆ {y} := by
    rintro i ⟨h|s,r⟩
    · exact False.elim (Set.disjoint_left.mp dis h r)
    rcases outer ⟨s,rb r⟩ with m|m
    · subst i
      exact False.elim (Set.disjoint_left.mp dis left.left r)
    exact m
  have all := (((left.sub (G.fixed_le p)).reverse.merge path first).merge
    (right.sub (G.fixed_le p)) last)
  have sum : a+b+c ≠ 1 := by
    intro h
    rw [h] at all
    exact quiet _ (Set.union_subset (Set.union_subset (lb.trans sub) inside) (rb.trans sub))
      ⟨u,hu,v,hv,all⟩
  rw [left.fixed,right.fixed,zero u hu,zero v hv,add_zero,add_zero] at sum
  exact (by decide : ∀ x y z : ZMod 2, x+y+z ≠ 1 → y = x+z) _ _ _ sum

theorem Anchored.congr {p q : V → ZMod 2} (h : Anchored (G.fixed p) T B)
    (same : Set.EqOn q p B) : Anchored (G.fixed q) T B := by
  intro x hx y hy ne
  obtain ⟨u,v,a,b,L,R,hu,hv,pl,pr,lb,rb,dis⟩ := h x hx y hy ne
  have incl (x) (hx : x ∈ B) (y) (hy : y ∈ B) (c) (edge : (G.fixed p).adj x y c) :
      (G.fixed q).adj x y c := ⟨edge.1,by rw [same hx,same hy,edge.2]⟩
  exact ⟨u,v,a,b,L,R,hu,hv,pl.transfer (fun i h j t ↦ incl i (lb h) j (lb t)),
    pr.transfer (fun i h j t ↦ incl i (rb h) j (rb t)),lb,rb,dis⟩

theorem colored_start (G : Net V) (T : Set V) : Colored G T T 0 := by
  refine ⟨Set.Subset.rfl,fun _ _ ↦ rfl,?_⟩
  intro x hx y hy ne
  exact ⟨x,y,0,0,{x},{y},hx,hy,Path.nil _,Path.nil _,Set.singleton_subset_iff.mpr hx,
    Set.singleton_subset_iff.mpr hy,Set.disjoint_singleton.mpr ne⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Closing a family of terminals under simple paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

theorem balancedPart :
    ∀ {V : Type} [Fintype V] (G : Net V) (D T : Set V), T ⊆ D →
      (∀ S ⊆ D, ¬ Odd G T S) →
        ∃ B ⊆ D, ∃ p, Colored G T B p ∧ Closed G D B ∧ Balanced G B p := by
  intro V _ G D T td quiet
  let good := {B : Set V | B ⊆ D ∧ ∃ p, Colored G T B p}
  have init : T ∈ good := ⟨td,0,colored_start G T⟩
  obtain ⟨B,⟨bd,p,col⟩,big⟩ := Set.exists_max_image good Set.ncard good.toFinite ⟨T,init⟩
  have read := earColor G D T B p quiet bd col
  refine ⟨B,bd,p,col,(earCriterion _ _ _).mpr ?_,?_⟩
  · intro x y b S h sd
    obtain ⟨q,agree,_,_,path⟩ := colorPath G p B x y b S h.1 h.2.2.2.2 (read x y b S h sd)
    have ext : B ∪ S ∈ good := by
      refine ⟨Set.union_subset bd sd,q,col.1.trans Set.subset_union_left,
        fun t ht ↦ (agree (col.1 ht)).trans (col.2.1 t ht),?_⟩
      exact earExtension _ _ _ (col.2.2.congr agree) x y b S ⟨path,h.2⟩
    exact Set.union_subset_iff.mp
      (Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ ext)).ge |>.2
  intro x hx y hy b edge
  exact read x y b {x,y} ⟨Path.edge edge,hx,hy,G.ne edge,Set.inter_subset_left⟩
    (Set.insert_subset (bd hx) (Set.singleton_subset_iff.mpr (bd hy)))

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Rooting a zero clique model by joining twin branches -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G : Net V} {x y : V} {b : ZMod 2} {A B S : Set V}
  {w : Cost V} {d : ℕ}

theorem Trip.clean_gain (h : Trip G.clean w x y b S d) : b = 0 := by
  induction h with
  | nil => rfl
  | step adj _ _ ih => rw [adj.2,ih,add_zero]

theorem Path.clean_gain (h : Path G.clean x y b S) : b = 0 := Trip.clean_gain h

theorem Connected.join (a : Connected G A) (b : Connected G B) {c : ZMod 2}
    (h : Joins G A B c) : Connected G (A ∪ B) := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  have step : Joined G (A ∪ B) u v := Joined.single edge (.inl hu) (.inr hv)
  have fromU (z) (hz : z ∈ A ∪ B) : Joined G (A ∪ B) u z := by
    rcases hz with left | right
    · exact (a u hu z left).mono Set.subset_union_left
    exact step.trans ((b v hv z right).mono Set.subset_union_right)
  exact fun x hx y hy ↦ (fromU x hx).symm.trans (fromU y hy)

/-- The two halves are disjoint, so paths in the halves concatenate
across the specified clean edge without repeating vertices. -/
private theorem across {u v : V} (dis : Disjoint A B)
    (left : Joined G.clean A x u) (right : Joined G.clean B v y) (edge : G.adj u v 0) :
    ∃ S, Path G x y 0 S ∧ S ⊆ A ∪ B ∧ u ∈ S := by
  obtain ⟨a,L,subL,p⟩ := left
  obtain ⟨b,R,subR,q⟩ := right
  have away : u ∉ R := fun h ↦ Set.disjoint_left.mp dis (subL p.right) (subR h)
  have tail := Path.step (show G.clean.adj u v 0 from ⟨edge,rfl⟩) away q
  have full := p.merge tail (by
    rintro z ⟨hz,hz'⟩
    rcases hz' with eq | mem
    · exact eq
    exact (Set.disjoint_left.mp dis (subL hz) (subR mem)).elim)
  rw [full.clean_gain] at full
  refine ⟨_,full.sub (fun _ _ _ e ↦ e.1),?_,.inl p.right⟩
  exact Set.union_subset (subL.trans Set.subset_union_left)
    (Set.insert_subset_iff.mpr ⟨.inl (subL p.right),subR.trans Set.subset_union_right⟩)

theorem twinBranches :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} (G : Net V) (B : I × Bool → Set V), Model G B →
      ∃ r, Rooted G (fun i ↦ B (i,false) ∪ B (i,true)) r := by
  intro V I G B h
  have twin (i : I) : Joins G (B (i,false)) (B (i,true)) 0 := h.link _ _ (by simp)
  unfold Joins at twin
  choose r hr s hs edge using twin
  refine ⟨r,⟨⟨fun i ↦ ⟨r i,.inl (hr i)⟩,?_,?_,?_⟩,fun i ↦ .inl (hr i),?_⟩⟩
  · intro i j ne
    have dis (a b : Bool) : Disjoint (B (i,a)) (B (j,b)) :=
      h.apart (fun eq ↦ ne (congrArg Prod.fst eq))
    exact Disjoint.sup_left (Disjoint.sup_right (dis _ _) (dis _ _))
      (Disjoint.sup_right (dis _ _) (dis _ _))
  · intro i
    exact (h.tree _).join (h.tree _) (c := 0) ⟨_,hr i,_,hs i,edge i,rfl⟩
  · intro i j ne
    obtain ⟨x,hx,y,hy,adj⟩ := h.link (i,false) (j,false) (by simp [ne])
    exact ⟨x,.inl hx,y,.inl hy,adj⟩
  · intro i j l ij _ _
    obtain ⟨z,hz,x,hx,first⟩ := h.link (j,false) (i,false) (by simp [Ne.symm ij])
    obtain ⟨y,hy,t,ht,last⟩ := h.link (i,true) (l,false) (by simp)
    obtain ⟨S,path,sub,root⟩ := across (h.apart (by simp))
      (h.tree _ _ hx _ (hr i)) (h.tree _ _ (hs i) _ hy) (edge i)
    exact ⟨x,y,S,path,sub,root,⟨z,.inl hz,first⟩,⟨t,.inl ht,last⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Odd signed paths as regular paths between opposite sheets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open GroupOptimization.DeltaModularIP.Shared.Flow Finset
open scoped Classical

namespace Lift

variable {V : Type} {G : Net V} {S T : Set V}

def bit (p : Bool) : ZMod 2 := if p then 1 else 0

def graph (G : Net V) : Digraph (State V) :=
  ⟨fun x y ↦ G.adj x.1 y.1 (bit x.2 - bit y.2)⟩

theorem display (G : Net V) : Displays (id : Dart V → Dart V) (graph G) := by
  constructor
  · intro x y h
    exact ⟨⟨x,y,G.ne h⟩,Or.inl ⟨rfl,rfl⟩⟩
  · intro x y h
    change G.adj y.1 x.1 (bit (!y.2) - bit (!x.2))
    have eq : ∀ p q, bit (!q) - bit (!p) = bit p - bit q := by decide
    rw [eq]
    exact G.symm h

def terminals [Fintype V] (T : Set V) : Finset (State V) :=
  univ.filter fun a ↦ a.1 ∈ T ∧ a.2 = false

theorem mem_terminals [Fintype V] {a : State V} :
    a ∈ terminals T ↔ a.1 ∈ T ∧ a.2 = false := by simp [terminals]

theorem sheet [Fintype V] (T : Set V) : Sheet (terminals T) := by
  intro a ha
  simp [mem_terminals,mate,(mem_terminals.mp ha).2]

theorem used_cons (a : State V) (L : List (State V)) :
    (used (a :: L) : Set V) = insert a.1 (used L : Set V) := by
  simp [used]

theorem read (a : State V) (L : List (State V))
    (chain : (a :: L).IsChain (graph G).Adj) (nd : ((a :: L).map Prod.fst).Nodup) :
    let z := (a :: L).getLast (by simp)
    Path G a.1 z.1 (bit a.2 - bit z.2) (used (a :: L)) := by
  induction L generalizing a with
  | nil =>
    simp [used]
    exact Trip.nil _
  | cons b L ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨away,rest⟩ := List.nodup_cons.mp nd
    have out : a.1 ∉ (used (b :: L) : Set V) :=
      fun h ↦ away (List.mem_toFinset.mp h)
    have path := Trip.step step out (ih b tail rest)
    rw [sub_add_sub_cancel] at path
    rw [used_cons]
    exact path

theorem project [Fintype V] {L : List (State V)}
    (reg : RegularPath (graph G) (terminals T) L) : Odd G T (used L) := by
  obtain ⟨chain,nd,ne,start,finish⟩ := reg
  cases L with
  | nil => exact (ne rfl).elim
  | cons a L =>
    obtain ⟨ha,fa⟩ := mem_terminals.mp start
    obtain ⟨hz,fz⟩ := mem_terminals.mp finish
    let z := (a :: L).getLast ne
    change a.2 = false at fa
    change (!z.2) = false at fz
    have last : z.2 = true := by simpa using fz
    have path : Path G a.1 z.1 (bit a.2 - bit z.2) (used (a :: L)) := read a L chain nd
    rw [fa,last,show bit false - bit true = 1 by decide] at path
    exact ⟨a.1,ha,z.1,hz,path⟩

/-- Starting on an arbitrary sheet, the trip determines the final sheet. -/
theorem build {w : Cost V} {x y : V} {b : ZMod 2} {d : ℕ}
    (trip : Trip G w x y b S d) (p : Bool) :
    ∃ L : List (State V), ((x,p) :: L).IsChain (graph G).Adj ∧
      (((x,p) :: L).map Prod.fst).Nodup ∧ (used ((x,p) :: L) : Set V) = S ∧
      let z := ((x,p) :: L).getLast (by simp)
      z.1 = y ∧ bit p - bit z.2 = b := by
  induction trip generalizing p with
  | nil x => exact ⟨[],by simp [used]⟩
  | @step x y z b c S d adj away _ ih =>
    have can : ∀ (r : ZMod 2) (s : Bool), ∃ t, bit s - bit t = r := by decide
    obtain ⟨q,hq⟩ := can b p
    obtain ⟨L,chain,nd,eq,last,label⟩ := ih q
    have step : (graph G).Adj (x,p) (y,q) := by
      change G.adj x y (bit p - bit q)
      rwa [hq]
    refine ⟨(y,q) :: L, List.isChain_cons_cons.mpr ⟨step,chain⟩,
      List.nodup_cons.mpr ⟨?_,nd⟩,?_,last,?_⟩
    · intro h
      apply away
      rw [← eq]
      exact List.mem_toFinset.mpr h
    · rw [used_cons,eq]
    · rw [← hq,← label,sub_add_sub_cancel]
      rfl

theorem realize [Fintype V] (odd : Odd G T S) :
    ∃ L, RegularPath (graph G) (terminals T) L ∧ (used L : Set V) = S := by
  obtain ⟨x,hx,y,hy,path⟩ := odd
  obtain ⟨L,chain,nd,eq,last,label⟩ := build path false
  refine ⟨(x,false) :: L,⟨chain,nd,by simp,mem_terminals.mpr ⟨hx,rfl⟩,
    mem_terminals.mpr ⟨?_,?_⟩⟩,eq⟩
  · exact last.symm ▸ hy
  · have end_bit : ∀ p, bit false - bit p = 1 → (!p) = false := by decide
    exact end_bit _ label

end Lift

theorem packing_of_ports (h : (
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open Function DirectedPaths in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)),
      Displays f D → ∀ (S : Finset (State V)) (k : ℕ), Sheet S →
      (∃ P : Fin k → List (State V), (∀ i, RegularPath D S (P i)) ∧
        Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))) ∨
      ∃ H : Finset V, H.card < 2*k ∧ ∀ L, RegularPath D S L → ¬ Disjoint (used L) H)) :
    open Function in
    ∀ {V : Type} [Fintype V] (G : Net V) (T : Set V) (k : ℕ),
      (∃ S : Fin k → Set V, (∀ i, Odd G T (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j))) ∨
      ∃ H : Set V, H.ncard < 2*k ∧ ∀ S, Odd G T S → ¬ Disjoint S H := by
  intro V _ G T k
  rcases h _ _ (Lift.display G) _ k (Lift.sheet T) with ⟨P,reg,apart⟩|⟨H,size,hit⟩
  · exact Or.inl ⟨fun i ↦ used (P i),fun i ↦ Lift.project (reg i),
      fun _ _ ne ↦ Finset.disjoint_coe.mpr (apart ne)⟩
  · refine Or.inr ⟨H,by rwa [Set.ncard_coe_finset],?_⟩
    intro S odd dis
    obtain ⟨L,reg,rfl⟩ := Lift.realize odd
    exact hit L reg (Finset.disjoint_coe.mp dis)

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Contract intact branches to their selected roots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

def beyond (C : I → Set V) (F : Set I) := {x | ∀ i ∈ F, x ∉ C i}

theorem Rooted.inj (h : Rooted G C r) : Injective r := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (h.apart ne) (h.root i) (eq.symm ▸ h.root j)

theorem Rooted.out (h : Rooted G C r) (off : i ∉ F) : C i ⊆ beyond C F :=
  fun _ m j f ↦ Set.disjoint_left.mp (h.apart (show i ≠ j from fun eq ↦ off (eq.symm ▸ f))) m

theorem Rooted.snap (h : Rooted G C r) (F : Set I) :
    ∃ π, Snap C r F π ∧ ∀ v, Connected G.clean (π ⁻¹' {v}) := by
  have one (x : V) : ∃ y, (∀ i ∈ F, x ∈ C i → y = r i) ∧ (x ∈ beyond C F → y = x) := by
    by_cases ex : ∃ i ∈ F, x ∈ C i
    · obtain ⟨i,f,m⟩ := ex
      refine ⟨r i,?_,fun out ↦ (out i f m).elim⟩
      intro j _ n
      by_cases eq : i = j
      · rw [eq]
      exact (Set.disjoint_left.mp (h.apart eq) m n).elim
    exact ⟨x,fun j f m ↦ (ex ⟨j,f,m⟩).elim,fun _ ↦ rfl⟩
  choose π pin stay using one
  refine ⟨π,⟨fun i f x m ↦ pin x i f m,stay⟩,?_⟩
  intro v
  by_cases ex : ∃ i ∈ F, r i = v
  · obtain ⟨i,f,rfl⟩ := ex
    have eq : π ⁻¹' {r i} = C i := by
      apply Set.Subset.antisymm _ (fun x m ↦ pin x i f m)
      intro x hx
      change π x = r i at hx
      by_contra out
      have off : x ∈ beyond C F := by
        intro j u m
        exact out ((h.inj ((pin x j u m).symm.trans hx)) ▸ m)
      rw [stay x off] at hx
      exact out (hx.symm ▸ h.root i)
    rw [eq]
    exact h.tree i
  have unique (x) (m : x ∈ π ⁻¹' {v}) : x = v := by
    have off : x ∈ beyond C F := fun j f t ↦ ex ⟨j,f,(pin x j f t).symm.trans m⟩
    exact (stay x off).symm.trans m
  intro x hx y hy
  rw [← (unique x hx).trans (unique y hy).symm]
  exact Joined.refl hx

theorem Snap.path (snap : Snap C r F π) (p : Path G x y b S) (off : S ⊆ beyond C F) :
    Path (G.image π) x y b S :=
  p.transfer fun _ h _ k _ edge ↦ ⟨G.ne edge,_,_,snap.2 _ (off h),snap.2 _ (off k),edge⟩

theorem Rooted.complete (h : Rooted G C r) (snap : Snap C r F π)
    (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) : (G.image π).adj (r i) (r j) 0 := by
  obtain ⟨x,hx,y,hy,e⟩ := h.link _ _ ne
  exact ⟨h.inj.ne ne,x,y,snap.1 i hi x hx,snap.1 j hj y hy,e⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # A surviving branch root is on a zero path between contracted terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem Rooted.through (h : Rooted G C r) (snap : Snap C r F π)
    (hi : i ∉ F) (hj : j ∈ F) (hl : l ∈ F) (ne : j ≠ l) :
    ∃ S ⊆ C i, r i ∈ S ∧ (∃ x ∈ S, (G.image π).adj (r j) x 0) ∧
      Path (G.image π) (r j) (r l) 0 (insert (r j) (insert (r l) S)) := by
  have ij : i ≠ j := fun eq ↦ hi (eq.symm ▸ hj)
  have il : i ≠ l := fun eq ↦ hi (eq.symm ▸ hl)
  obtain ⟨x,y,S,path,sub,hit,⟨a,ha,incoming⟩,b,hb,outgoing⟩ := h.cross i j l ij il ne
  have off := sub.trans (h.out hi)
  have out (t) (ht : t ∈ F) : r t ∉ S := fun m ↦ off m t ht (h.root t)
  have start : (G.image π).adj (r j) x 0 :=
    ⟨fun eq ↦ out j hj (eq.symm ▸ path.left),a,x,snap.1 _ hj _ ha,snap.2 x (off path.left),incoming⟩
  have endEdge : (G.image π).adj y (r l) 0 :=
    ⟨fun eq ↦ out l hl (eq ▸ path.right),y,b,snap.2 y (off path.right),snap.1 _ hl _ hb,outgoing⟩
  have middle := snap.path path off
  have last := (Path.step ((G.image π).symm endEdge) (out l hl) middle.reverse).reverse
  have dis : r j ∉ insert (r l) S := fun m ↦ m.elim (h.inj.ne ne) (out _ hj)
  exact ⟨S,sub,hit,⟨x,path.left,start⟩,by simpa using Path.step start dis last⟩

theorem Balanced.value {p : V → ZMod 2} (bal : Balanced G B p)
    (path : Path G x y b S) (sub : S ⊆ B) : b = p x + p y :=
  (show Path (G.fixed p) x y b S from path.transfer
    fun _ a _ c _ edge ↦ ⟨edge,bal _ (sub a) _ (sub c) _ edge⟩).fixed

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Where every surviving root must have value zero -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem Rooted.zero {H : Set V} {p : V → ZMod 2}
    (h : Rooted G C r) (snap : Snap C r F π)
    (clos : Closed (G.image π) Hᶜ B) (bal : Balanced (G.image π) B p)
    (hi : i ∉ F) (dis : Disjoint (C i) H) (hj : j ∈ F) (hl : l ∈ F)
    (ne : j ≠ l) (jb : r j ∈ B) (lb : r l ∈ B)
    (bd : B ⊆ Hᶜ) (nz : p (r j) = 0) : r i ∈ B ∧ p (r i) = 0 := by
  have sub : C i ⊆ Hᶜ := fun _ m ↦ Set.disjoint_left.mp dis m
  obtain ⟨S,sc,hit,⟨x,hx,start⟩,way⟩ := h.through snap hi hj hl ne
  have ss : S ⊆ B := (Set.subset_insert _ _).trans <| (Set.subset_insert _ _).trans <|
    clos _ jb _ lb _ _ way (Set.insert_subset (bd jb) (Set.insert_subset (bd lb) (sc.trans sub)))
  have ib := ss hit
  have xb := ss hx
  have px := bal _ jb _ xb _ start
  rw [nz,zero_add] at px
  obtain ⟨a,R,rc,path⟩ := h.tree i _ (sc hx) _ (h.root i)
  have moved := snap.path (path.sub (H := G) (fun _ _ _ edge ↦ edge.1)) (rc.trans (h.out hi))
  have value := bal.value moved (clos _ xb _ ib _ _ moved (rc.trans sub))
  rw [path.clean_gain,← px,zero_add] at value
  exact ⟨ib,value.symm⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # The cost of travelling between branches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed.ClearBranches

open scoped Classical

variable {V I : Type} {G : Net V} {B : I → Set V}
  {x y : V} {S T : Set V} {b : ZMod 2} {d : ℕ}

def toll (B : I → Set V) : Cost V :=
  fun x y ↦ if ∃ i, x ∈ B i ∧ y ∈ B i then 0 else 1

theorem symmetric (B : I → Set V) (x y : V) : toll B x y = toll B y x := by
  simp only [toll, and_comm]

/-- A trip of zero cost cannot leave the branch where it starts. -/
theorem stays (model : Model G B) {i : I} (p : Trip G (toll B) x y b S d)
    (zero : d = 0) (start : x ∈ B i) : y ∈ B i := by
  induction p with
  | nil => exact start
  | @step x u y a b S d _ _ _ ih =>
    obtain ⟨edge,rest⟩ := Nat.add_eq_zero_iff.mp zero
    have same : ∃ j, x ∈ B j ∧ u ∈ B j := by
      by_contra bad
      simp [toll, bad] at edge
    obtain ⟨j,hx,hu⟩ := same
    have eq : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (model.apart ne) hx start
    exact ih rest (eq ▸ hu)

theorem positive (model : Model G B) {i j : I} (ne : i ≠ j)
    (p : Trip G (toll B) x y b S d) (hx : x ∈ B i) (hy : y ∈ B j) : 0 < d :=
  Nat.pos_of_ne_zero fun h ↦ Set.disjoint_left.mp (model.apart ne) (stays model p h hx) hy

/-- Follow a clean path in a branch only until its first contact with the target. -/
theorem first {i : I} {w : Cost V} (p : Trip G.clean w x y b S d)
    (sub : S ⊆ B i) (hit : y ∈ T) :
    ∃ z ∈ T, ∃ A ⊆ S, Trip G (toll B) x z 0 A 0 ∧ A ∩ T ⊆ {z} := by
  induction p with
  | nil x => exact ⟨x,hit,{x},Set.Subset.rfl,.nil _,Set.inter_subset_left⟩
  | @step x u y a b S d adj away tail ih =>
    have hx : x ∈ B i := sub (Set.mem_insert _ _)
    by_cases h : x ∈ T
    · exact ⟨x,h,{x},Set.singleton_subset_iff.mpr (Set.mem_insert _ _),.nil _,Set.inter_subset_left⟩
    have sb : S ⊆ B i := Set.Subset.trans (Set.subset_insert _ _) sub
    have free : toll B x u = 0 := by
      simp [toll, show ∃ j, x ∈ B j ∧ u ∈ B j from ⟨i,hx,sb tail.left⟩]
    obtain ⟨z,hz,A,sa,path,meet⟩ := ih sb hit
    have ax : x ∉ A := fun h ↦ away (sa h)
    refine ⟨z,hz,insert x A,Set.insert_subset_insert sa,?_,?_⟩
    · simpa only [adj.2,free,zero_add] using Trip.step adj.1 ax path
    · rintro v ⟨eq | hv,ht⟩
      · exact False.elim (h (eq ▸ ht))
      · exact meet ⟨hv,ht⟩

end GroupOptimization.DeltaModularIP.Shared.Signed.ClearBranches

end

/-! # Shortening a member of an odd packing -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed.ClearBranches

variable {V I : Type}

/-- A member of a packing with endpoint indices and cost recorded. -/
structure Member (G : Net V) (B : I → Set V) (r : I → V) where
  a : I
  b : I
  vertices : Set V
  cost : ℕ
  path : Trip G (toll B) (r a) (r b) 1 vertices cost

variable {G : Net V} {B : I → Set V} {r : I → V} {k : ℕ}

def Separate (P : Fin k → Member G B r) :=
  Pairwise (fun i j ↦ Disjoint (P i).vertices (P j).vertices)

theorem Separate.update {P : Fin k → Member G B r} (h : Separate P)
    (i : Fin k) (m : Member G B r)
    (clear : ∀ j, i ≠ j → Disjoint m.vertices (P j).vertices) :
    Separate (Function.update P i m) := by
  intro u v ne
  by_cases ui : u = i
  · subst u
    rw [Function.update_self, Function.update_of_ne ne.symm]
    exact clear v ne
  by_cases vi : v = i
  · subst v
    rw [Function.update_self, Function.update_of_ne ui]
    exact (clear u (Ne.symm ui)).symm
  rw [Function.update_of_ne ui, Function.update_of_ne vi]
  exact h ne

/-- Both pieces of a trip meeting an unused branch cost at least one.
Joining the odd piece to a free path from that branch reduces the cost. -/
theorem shorten (model : Model G B) (root : ∀ j, r j ∈ B j)
    (m : Member G B r) {j : I} (na : m.a ≠ j) (nb : m.b ≠ j)
    {z : V} {A : Set V} (hit : z ∈ m.vertices) (hz : z ∈ B j)
    (path : Trip G (toll B) (r j) z 0 A 0) (meet : A ∩ m.vertices ⊆ {z}) :
    ∃ n : Member G B r, n.cost < m.cost ∧ n.vertices ⊆ A ∪ m.vertices := by
  obtain ⟨a,b,L,R,l,t,f,g,un,_,parity,total⟩ := m.path.split hit
  have posL := positive model na f (root _) hz
  have posR := positive model nb.symm g hz (root _)
  have ls : L ⊆ m.vertices := Set.subset_union_left.trans un.subset
  have rs : R ⊆ m.vertices := Set.subset_union_right.trans un.subset
  by_cases ha : a = 1
  · have p := path.merge (f.reverse (symmetric B)) (fun _ h ↦ meet ⟨h.1,ls h.2⟩)
    rw [zero_add,zero_add,ha] at p
    exact ⟨⟨j,m.a,_,_,p⟩,show l < m.cost by omega,Set.union_subset_union_right _ ls⟩
  · have hb : b = 1 := by
      have zero : a = 0 := (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) a ha
      simpa [zero] using parity
    have p := path.merge g (fun _ h ↦ meet ⟨h.1,rs h.2⟩)
    rw [zero_add,zero_add,hb] at p
    exact ⟨⟨j,m.b,_,_,p⟩,show t < m.cost by omega,Set.union_subset_union_right _ rs⟩

theorem improve (model : Model G B) (root : ∀ j, r j ∈ B j)
    {P : Fin k → Member G B r} (h : Separate P) {j : I}
    (na : ∀ i, (P i).a ≠ j) (nb : ∀ i, (P i).b ≠ j)
    {x : V} (hx : x ∈ B j) (used : x ∈ ⋃ i, (P i).vertices) :
    ∃ Q : Fin k → Member G B r, Separate Q ∧ (∑ i, (Q i).cost) < ∑ i, (P i).cost := by
  obtain ⟨_,_,sub,p⟩ := model.tree j _ (root _) _ hx
  obtain ⟨z,hz,A,sa,path,meet⟩ := first p sub used
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨n,cheap,inside⟩ := shorten model root (P i) (na i) (nb i) hi
    (sub (sa path.right)) path (fun _ h ↦ meet ⟨h.1,Set.mem_iUnion.mpr ⟨i,h.2⟩⟩)
  refine ⟨Function.update P i n, h.update i n ?_, ?_⟩
  · intro u ne
    have sep := Set.disjoint_left.mp (h ne)
    refine Set.disjoint_left.mpr ?_
    intro v hv hu
    rcases inside hv with mem | mem
    · have eq : v = z := meet ⟨mem,Set.mem_iUnion.mpr ⟨u,hu⟩⟩
      exact sep hi (eq ▸ hu)
    · exact sep mem hu
  · refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by simpa using cheap⟩
    intro u _
    by_cases eq : u = i
    · subst u
      simpa using cheap.le
    rw [Function.update_of_ne eq]

end GroupOptimization.DeltaModularIP.Shared.Signed.ClearBranches

/-! # An odd packing with few branches touched -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open ClearBranches

/-- Minimize the total cost of moves between branches. Any contact with an
unused branch would allow one member of the packing to be shortened. -/
theorem clearBranches :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (B : I → Set V) (r : I → V) (k : ℕ),
      Model G B → (∀ i, r i ∈ B i) →
      (∃ S : Fin k → Set V, (∀ i, Odd G (Set.range r) (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j))) →
      ∃ (S : Fin k → Set V) (F : Set I),
        (∀ i, Odd G (Set.range r) (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        Fintype.card I ≤ F.ncard + 2*k ∧ ∀ i, ∀ j ∈ F, Disjoint (S i) (B j) := by
  classical
  intro V I _ _ G B r k model root pack
  let feasible (n : ℕ) := ∃ P : Fin k → Member G B r, Separate P ∧ (∑ i, (P i).cost) = n
  have someCost : ∃ n, feasible n := by
    obtain ⟨S,odd,sep⟩ := pack
    have each (i : Fin k) : ∃ m : Member G B r, m.vertices = S i := by
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,p⟩ := odd i
      obtain ⟨_,q⟩ := p.cost (toll B)
      exact ⟨⟨a,b,_,_,q⟩,rfl⟩
    choose P eq using each
    refine ⟨_,P,?_,rfl⟩
    intro i j ne
    rw [eq i,eq j]
    exact sep ne
  obtain ⟨P,h,least⟩ := Nat.find_spec someCost
  let D := Set.range (fun i ↦ (P i).a) ∪ Set.range (fun i ↦ (P i).b)
  refine ⟨fun i ↦ (P i).vertices,Dᶜ,fun i ↦ ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,(P i).path.path⟩,h,?_,?_⟩
  · have small (f : Fin k → I) : (Set.range f).ncard ≤ k := by
      rw [← Set.image_univ]
      simpa using Set.ncard_image_le (s := Set.univ) (f := f)
    have le : D.ncard ≤ k + k := (Set.ncard_union_le _ _).trans (Nat.add_le_add (small _) (small _))
    have card := Set.ncard_add_ncard_compl D
    rw [Nat.card_eq_fintype_card] at card
    omega
  · intro i j free
    apply Set.disjoint_left.mpr
    intro x hx hj
    obtain ⟨Q,hq,lt⟩ := improve model root h
      (fun u eq ↦ free (.inl ⟨u,eq⟩)) (fun u eq ↦ free (.inr ⟨u,eq⟩))
      hj (Set.mem_iUnion.mpr ⟨i,hx⟩)
    rw [least] at lt
    exact Nat.find_min someCost lt ⟨Q,hq,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Splitting an odd path into two branches joined by an odd edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G : Net V} {x y : V} {S T : Set V} {b : ZMod 2}

theorem Path.connected (h : Path G x y b S) : Connected G S := by
  have fromX (v : V) (hv : v ∈ S) : Joined G S x v := by
    obtain ⟨_,_,_,_,p,_,rfl,_,_⟩ := h.split hv
    exact ⟨_,_,Set.subset_union_left,p⟩
  exact fun u hu v hv ↦ (fromX u hu).symm.trans (fromX v hv)

namespace Matching

theorem clean_shift (G : Net V) (p : V → ZMod 2) :
    ((G.fixed p).shift p).Sub (G.shift p).clean := by
  intro x y c h
  have eq : p x + c + p y = p x + p y := h.2
  exact ⟨h.1,add_left_cancel ((add_right_cancel eq).trans (add_zero _).symm)⟩

private theorem first_step {w : Cost V} {d : ℕ}
    (h : Trip G w x y b S d) (odd : b = 1) :
    ∃ u R a c, G.adj x u a ∧ x ∉ R ∧ Path G u y c R ∧ S = insert x R ∧ a+c = 1 := by
  cases h with
  | nil => exact (zero_ne_one odd).elim
  | step adj away tail => exact ⟨_,_,_,_,adj,away,tail.path,rfl,odd⟩

/-- Only the endpoints have to retain their original colors. Even if the
path contains other terminals, no other branch uses any of them. -/
theorem branches (odd : Odd G T S) :
    ∃ (p : V → ZMod 2) (B : Bool → Set V),
      (∀ i, B i ⊆ S) ∧ Disjoint (B false) (B true) ∧
      (∀ i, ∃ v ∈ B i, v ∈ T ∧ p v = 0) ∧
      ∀ q, Set.EqOn q p S → (∀ i, Connected (G.shift q).clean (B i)) ∧
        Joins (G.shift q) (B false) (B true) 1 := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := odd
  obtain ⟨u,R,a,c,edge,away,tail,rfl,sum⟩ := first_step h rfl
  let r (v : V) : ZMod 2 := if v = u then c else 0
  have rx : r x = 0 := ite_eq_right (G.ne edge)
  have ru : r u = c := ite_eq_left rfl
  have ry : r y = 0 := by
    by_cases eq : y = u
    · rw [eq,ru]
      exact (tail.same eq.symm).1
    exact ite_eq_right eq
  obtain ⟨p,keep,pu,py,path⟩ := colorPath G r {x} _ _ _ _ tail
    (by rintro v ⟨hv,rfl⟩; exact (away hv).elim) (by rw [ru,ry,add_zero])
  have px : p x = 0 := (keep (Set.mem_singleton x)).trans rx
  refine ⟨p,(fun i ↦ if i then R else {x}),?_,Set.disjoint_singleton_left.mpr away,?_,?_⟩
  · rintro (_|_)
    · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    exact Set.subset_insert _ _
  · rintro (_|_)
    · exact ⟨x,rfl,hx,px⟩
    exact ⟨y,tail.right,hy,py.trans ry⟩
  intro q eq
  have same : Set.EqOn q p R := fun _ hv ↦ eq (.inr hv)
  constructor
  · rintro (_|_)
    · exact (Path.nil x).connected
    have revised : Path (G.fixed q) u y c R :=
      path.transfer fun v hv z hz _ e ↦ ⟨e.1,by rw [same hv,same hz,e.2]⟩
    exact ((revised.shift q).sub (clean_shift G q)).connected
  · refine ⟨x,rfl,u,tail.left,?_⟩
    change G.adj x u (q x + 1 + q u)
    rw [eq (Set.mem_insert _ _),px,zero_add,same tail.left,pu,ru,← sum,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact edge

end Matching

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Switching a disjoint family of odd paths simultaneously -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

theorem matched :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} [Fintype V] (G : Net V) (T : Set V) (k : ℕ),
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.adj x y 0) →
      (∃ S : Fin k → Set V, (∀ i, Odd G T (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j))) → Extra G k := by
  classical
  intro V _ G T k clique pack
  obtain ⟨S,odd,apart⟩ := pack
  choose p B sub dis ends branch using fun i ↦ Matching.branches (odd i)
  let q (v : V) := ∑ i, if v ∈ S i then p i v else 0
  have same (i) : Set.EqOn q (p i) (S i) := by
    intro v hv
    unfold q
    rw [Finset.sum_eq_single i,ite_eq_left hv]
    · intro j _ diff
      exact ite_eq_right (Set.disjoint_right.mp (apart diff) hv)
    · simp
  let A : Fin k × Bool → Set V := fun j ↦ B j.1 j.2
  have sep : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne
    by_cases h : i = j
    · subst j
      cases a <;> cases b
      · exact (ne rfl).elim
      · exact dis i
      · exact (dis i).symm
      exact (ne rfl).elim
    exact (apart h).mono (sub i a) (sub j b)
  have terminal (i : Fin k × Bool) : ∃ x ∈ A i, x ∈ T ∧ q x = 0 := by
    obtain ⟨x,hx,ht,z⟩ := ends i.1 i.2
    exact ⟨x,hx,ht,(same i.1 (sub i.1 i.2 hx)).trans z⟩
  refine ⟨q,A,⟨?_,sep,fun i ↦ (branch i.1 q (same i.1)).1 i.2,?_⟩,
    fun i ↦ (branch i q (same i)).2⟩
  · intro i
    obtain ⟨x,hx,_⟩ := terminal i
    exact ⟨x,hx⟩
  · intro i j ne
    obtain ⟨x,hx,tx,zx⟩ := terminal i
    obtain ⟨y,hy,ty,zy⟩ := terminal j
    have diff : x ≠ y := fun e ↦ Set.disjoint_left.mp (sep ne) hx (e.symm ▸ hy)
    refine ⟨x,hx,y,hy,?_⟩
    change G.adj x y (q x + 0 + q y)
    rw [zx,zy,add_zero,add_zero]
    exact clique x tx y ty diff

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Common zero edges and monochromatic pairs of branch families -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Function
open scoped Classical

variable {V I R K : Type} {G J : Net V} {B : I → Set V} {r : I → V}

theorem Rooted.sub (h : Rooted G B r) (sub : G.Sub J) : Rooted J B r := by
  refine ⟨⟨h.active,h.apart,?_,?_⟩,h.root,?_⟩
  · intro i x hx y hy
    obtain ⟨_,_,inside,path⟩ := h.tree i x hx y hy
    exact ⟨_,_,inside,path.sub (fun _ _ _ edge ↦ ⟨sub edge.1,edge.2⟩)⟩
  · intro i j ne
    obtain ⟨x,hx,y,hy,edge⟩ := h.link i j ne
    exact ⟨x,hx,y,hy,sub edge⟩
  intro i j l ij il jl
  obtain ⟨x,y,S,path,inside,hit,⟨z,hz,first⟩,t,ht,last⟩ := h.cross i j l ij il jl
  exact ⟨x,y,S,path.sub sub,inside,hit,⟨z,hz,sub first⟩,t,ht,sub last⟩

namespace Normalizing

theorem select (W K : Type) [Fintype W] [Nonempty W] [Fintype K] :
    ∃ n : ℕ, ∀ color : Fin n → Fin n → W,
    ∃ (l r : K ↪ Fin n) (c : W), (∀ i j, l i ≠ r j) ∧ ∀ i j, color (l i) (r j) = c := by
  let k := Fintype.card K + 1
  obtain ⟨n,rect⟩ := Grid.rectangle (Fintype.card W) k k Fintype.card_pos
    (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨n,fun color ↦ ?_⟩
  let e := Fintype.equivFin W
  obtain ⟨A,_,B,_,dis,ha,hb,c,eq⟩ :=
    rect Set.univ (fun i j ↦ e (color i j)) (by simp)
  have emb (S : Set (Fin n)) (size : S.ncard = k) : Nonempty (K ↪ S) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    rw [size]
    exact Nat.le_succ _
  obtain ⟨l⟩ := emb A ha
  obtain ⟨r⟩ := emb B hb
  refine ⟨l.trans (Embedding.subtype _),r.trans (Embedding.subtype _),e.symm c,?_,?_⟩
  · exact fun i j ↦ dis.ne_of_mem (l i).property (r j).property
  · exact fun i j ↦ e.eq_symm_apply.mpr (eq _ (l i).property _ (r j).property)

/-- Use only edges simultaneously clean in all the shifted networks.
The explicit adjacency in G rules out loops even for an empty family. -/
def common (G : Net V) (H : R → Net V) (p : R → V → ZMod 2) : Net V where
  adj x y b := b = 0 ∧ (∃ a, G.adj x y a) ∧ ∀ β, ((H β).shift (p β)).adj x y b
  symm := by
    rintro _ _ _ ⟨zero,⟨a,edge⟩,all⟩
    exact ⟨zero,⟨a,G.symm edge⟩,fun β ↦ ((H β).shift (p β)).symm (all β)⟩
  ne := by
    rintro _ _ _ ⟨_,⟨_,edge⟩,_⟩
    exact G.ne edge

theorem paint (H : R → Net V) (p : R → V → ZMod 2)
    (parallel : ∀ β, Parallel G (H β)) (full : Full G B) :
    ∃ color : I → I → R → ZMod 2, ∀ i j, i ≠ j →
      ∃ x ∈ B i, ∃ y ∈ B j, (∃ b, G.adj x y b) ∧
        ∀ β, ((H β).shift (p β)).adj x y (color i j β) := by
  have one (i j : I) : ∃ c : R → ZMod 2, i ≠ j →
      ∃ x ∈ B i, ∃ y ∈ B j, (∃ b, G.adj x y b) ∧
        ∀ β, ((H β).shift (p β)).adj x y (c β) := by
    by_cases ne : i = j
    · exact ⟨0,fun h ↦ (h ne).elim⟩
    obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
    choose bit edge using fun β ↦ (parallel β x y).mp ⟨a,adj⟩
    refine ⟨fun β ↦ p β x + bit β + p β y,fun _ ↦ ⟨x,hx,y,hy,⟨a,adj⟩,?_⟩⟩
    intro β
    change (H β).adj x y (p β x + (p β x + bit β + p β y) + p β y)
    rw [(by decide : ∀ u v a : ZMod 2, u + (u + a + v) + v = a) (p β x) (p β y)]
    exact edge β
  choose color edges using one
  exact ⟨color,edges⟩

end Normalizing

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Switching on the left and combining pairs of branches -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed.Normalizing

open Function
open scoped Classical

variable {V I K R : Type} {G J : Net V} {B : I → Set V} {S : Set V}
    {H : R → Net V} {p : R → V → ZMod 2}

theorem connect (h : Connected J S)
    (edges : ∀ x ∈ S, ∀ y ∈ S, ∀ b, J.adj x y b → G.adj x y 0) :
    Connected G.clean S := by
  intro x hx y hy
  have reach := (h x hx y hy).reaches
  clear hy
  induction reach with
  | refl => exact Joined.refl hx
  | @tail u v _ step ih =>
    obtain ⟨⟨a,adj⟩,mem⟩ := step
    exact ih.extend (b := 0) ⟨edges u ih.right v mem a adj,rfl⟩ mem

/-- A constant change on a branch preserves its common zero connections. -/
theorem change (sub : J.Sub G) (conn : Connected J S)
    (line : ∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0)
    (q : R → V → ZMod 2) (c : R → ZMod 2)
    (constant : ∀ β, ∀ x ∈ S, q β x = p β x + c β) :
    Connected (common G H q).clean S := by
  apply connect conn
  intro x hx y hy b edge
  refine ⟨rfl,⟨b,sub edge⟩,fun β ↦ ?_⟩
  change (H β).adj x y (q β x + 0 + q β y)
  rw [constant β x hx,constant β y hy,
    (by decide : ∀ u v a : ZMod 2, u + a + 0 + (v + a) = u + 0 + v) (p β x) (p β y)]
  exact line x y b edge β

theorem branches (full : Full G B) (sub : J.Sub G) (conn : ∀ i, Connected J (B i))
    (line : ∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0)
    (l r : K ↪ I) (ne : ∀ i j, l i ≠ r j) (c : R → ZMod 2)
    (cross : ∀ i j, ∃ x ∈ B (l i), ∃ y ∈ B (r j), (∃ b, G.adj x y b) ∧
      ∀ β, ((H β).shift (p β)).adj x y (c β)) :
    ∃ q, Model (common G H q) (fun i ↦ B (l i) ∪ B (r i)) := by
  let L := ⋃ i, B (l i)
  let q := fun β x ↦ p β x + if x ∈ L then c β else 0
  have dis (i j) := full.2.1 (ne i j)
  have left (i : K) (β) (x) (hx : x ∈ B (l i)) : q β x = p β x + c β := by
    have mem : x ∈ L := Set.mem_iUnion.mpr ⟨i,hx⟩
    simp only [q,ite_eq_left mem]
  have right (i : K) (β) (y) (hy : y ∈ B (r i)) : q β y = p β y + 0 := by
    have out : y ∉ L := by
      intro mem
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
      exact Set.disjoint_left.mp (dis j i) hj hy
    simp only [q,ite_eq_right out]
  have join (i j : K) : Joins (common G H q) (B (l i)) (B (r j)) 0 := by
    obtain ⟨x,hx,y,hy,adj,bits⟩ := cross i j
    refine ⟨x,hx,y,hy,rfl,adj,fun β ↦ ?_⟩
    change (H β).adj x y (q β x + 0 + q β y)
    rw [left i β x hx,right j β y hy,add_zero,add_zero]
    exact bits β
  refine ⟨q,?_⟩
  constructor
  · intro i
    exact (full.1 _).mono Set.subset_union_left
  · intro i j different
    exact Disjoint.sup_left
      (Disjoint.sup_right (full.2.1 (l.injective.ne different)) (dis i j))
      (Disjoint.sup_right (dis j i).symm (full.2.1 (r.injective.ne different)))
  · intro i
    obtain ⟨x,hx,y,hy,edge⟩ := join i i
    exact (change sub (conn _) line q c (left i)).join
      (change sub (conn _) line q (fun _ ↦ 0) (right i)) (c := 0)
      ⟨x,hx,y,hy,edge,rfl⟩
  · intro i j _
    obtain ⟨x,hx,y,hy,edge⟩ := join i j
    exact ⟨x,.inl hx,y,.inr hy,edge⟩

end GroupOptimization.DeltaModularIP.Shared.Signed.Normalizing

end

/-! # Expanding a matching of odd and even edges through zero contractions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

namespace Expansion

variable {π : V → I} {p : I → ZMod 2} {i j : I}

theorem lift_edge (h : ((G.image π).shift p).adj i j b) :
    ∃ u v, π u = i ∧ π v = j ∧ (G.shift (p ∘ π)).adj u v b := by
  obtain ⟨_,u,v,hu,hv,adj⟩ := h
  refine ⟨u,v,hu,hv,?_⟩
  change G.adj u v (p (π u) + b + p (π v))
  rwa [hu,hv]

theorem branch (conn : ∀ i, Connected G.clean (π ⁻¹' {i})) (i : I) :
    Connected (G.shift (p ∘ π)).clean (π ⁻¹' {i}) := by
  intro u hu v hv
  obtain ⟨b,S,sub,w⟩ := conn i _ hu _ hv
  refine ⟨_,_,sub,w.transfer ?_⟩
  intro x hx y hy a edge
  refine ⟨?_,edge.2⟩
  change G.adj x y (p (π x) + a + p (π y))
  rw [show π x = i from sub hx,show π y = i from sub hy,
    (by decide : ∀ a b : ZMod 2, a+b+a = b) (p i) a]
  exact edge.1

end Expansion

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # Pulling clique branches back across connected fibers -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

namespace Expansion

variable {V I : Type} {G : Net V} {π : V → I} {p : I → ZMod 2}
    {A B : Set I} {b : ZMod 2} {x : V} {i : I}

theorem lift_join (h : Joins ((G.image π).shift p) A B b) :
    Joins (G.shift (p ∘ π)) (π ⁻¹' A) (π ⁻¹' B) b := by
  obtain ⟨i,hi,j,hj,adj⟩ := h
  obtain ⟨u,v,rfl,rfl,edge⟩ := lift_edge adj
  exact ⟨u,hi,v,hj,edge⟩

/-- At each step, lift the edge and then travel inside the fiber of
its destination to reach any specified representative. -/
theorem lift_route (conn : ∀ i, Connected G.clean (π ⁻¹' {i})) (hx : π x ∈ A)
    (reach : Reaches ((G.image π).shift p).clean A (π x) i) :
    ∀ y, π y = i → Joined (G.shift (p ∘ π)).clean (π ⁻¹' A) x y := by
  have fiber (j : I) (hj : j ∈ A) (u v : V) (hu : π u = j) (hv : π v = j) :
      Joined (G.shift (p ∘ π)).clean (π ⁻¹' A) u v :=
    (branch (p := p) conn j u hu v hv).mono
      (Set.preimage_mono (Set.singleton_subset_iff.mpr hj))
  induction reach with
  | refl => exact fun y hy ↦ fiber _ hx x y rfl hy
  | @tail i j _ step ih =>
    intro y hy
    obtain ⟨⟨b,edge,zero⟩,hj⟩ := step
    obtain ⟨u,v,hu,hv,adj⟩ := lift_edge edge
    have hop : (G.shift (p ∘ π)).clean.adj u v b := ⟨adj,zero⟩
    exact ((ih u hu).extend hop (show π v ∈ A from hv.symm ▸ hj)).trans
      (fiber _ hj v y hv hy)

theorem lift_connected (conn : ∀ i, Connected G.clean (π ⁻¹' {i}))
    (h : Connected ((G.image π).shift p).clean A) :
    Connected (G.shift (p ∘ π)).clean (π ⁻¹' A) :=
  fun x hx y hy ↦ lift_route conn hx (h (π x) hx (π y) hy).reaches y rfl

end Expansion

theorem liftExtra :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} (G : Net V) (π : V → I) (k : ℕ),
      (∀ i, Connected G.clean (π ⁻¹' {i})) → Extra (G.image π) k → Extra G k := by
  intro V I G π k conn extra
  obtain ⟨p,B,model,odd⟩ := extra
  refine ⟨p ∘ π,fun i ↦ π ⁻¹' B i,⟨?_,?_,?_,?_⟩,fun i ↦ Expansion.lift_join (odd i)⟩
  · rintro ⟨i,t⟩
    obtain ⟨x,hx,_⟩ := Expansion.lift_join (model.link (i,t) (i,!t) (by cases t <;> simp))
    exact ⟨x,hx⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (model.apart ne) hx hy
  · exact fun i ↦ Expansion.lift_connected conn (model.tree i)
  · exact fun i j ne ↦ Expansion.lift_join (model.link i j ne)

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Simultaneous switches along a connected set -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed.LineUp

variable {V R : Type} {G : Net V} {H : R → Net V} {D C : Set V} {x y : V}

/-- Keep exactly those edges on which every network offers the switched zero bit. -/
def common (G : Net V) (H : R → Net V) (p : R → V → ZMod 2) : Net V where
  adj x y b := G.adj x y b ∧ ∀ β, (H β).adj x y (p β x + p β y)
  ne := fun _ _ _ h ↦ G.ne h.1
  symm := by
    intro x y b h
    exact ⟨G.symm h.1,fun β ↦ by rw [add_comm]; exact (H β).symm (h.2 β)⟩

theorem transport {p q : R → V → ZMod 2} (h : Connected (common G H p) D)
    (agree : ∀ β, Set.EqOn (q β) (p β) D) : Connected (common G H q) D := by
  intro u hu v hv
  obtain ⟨b,S,sub,path⟩ := h u hu v hv
  refine ⟨b,S,sub,path.transfer ?_⟩
  intro x hx y hy a edge
  exact ⟨edge.1,fun β ↦ by rw [agree β (sub hx), agree β (sub hy)]; exact edge.2 β⟩

/-- At a new vertex, the switches can be prescribed independently for each network. -/
theorem extend (par : ∀ β, Parallel G (H β)) {p : R → V → ZMod 2}
    (conn : Connected (common G H p) D) (hx : x ∈ D) (hy : y ∉ D)
    {b : ZMod 2} (edge : G.adj x y b) :
    ∃ q, Connected (common G H q) (insert y D) := by
  classical
  choose a ha using fun β ↦ (par β x y).mp ⟨b,edge⟩
  let q (β : R) := Function.update (p β) y (p β x + a β)
  have agree (β : R) : Set.EqOn (q β) (p β) D :=
    fun {v} hv ↦ Function.update_of_ne (fun eq : v = y ↦ hy (eq ▸ hv)) _ _
  have adj : (common G H q).adj x y b := by
    refine ⟨edge,fun β ↦ ?_⟩
    rw [agree β hx, show q β y = p β x + a β from Function.update_self ..,
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact ha β
  have old := transport conn agree
  have toY (v : V) (hv : v ∈ insert y D) : Joined (common G H q) (insert y D) v y := by
    rcases hv with rfl | mem
    · exact Joined.refl (Set.mem_insert _ _)
    exact ((old v mem x hx).mono (Set.subset_insert _ _)).extend adj (Set.mem_insert _ _)
  exact ⟨q,fun u hu v hv ↦ (toY u hu).trans (toY v hv).symm⟩

theorem frontier (p : Joined G C x y) (hx : x ∈ D) (hy : y ∉ D) :
    ∃ u ∈ D, ∃ v ∈ C, v ∉ D ∧ ∃ b, G.adj u v b := by
  have reach := p.reaches
  clear p
  induction reach with
  | refl => exact False.elim (hy hx)
  | @tail u v _ edge ih =>
    by_cases hu : u ∈ D
    · exact ⟨u,hu,v,edge.2,hy,edge.1⟩
    exact ih hu

theorem branch [Fintype V] (par : ∀ β, Parallel G (H β))
    (active : C.Nonempty) (conn : Connected G C) :
    ∃ p, Connected (common G H p) C := by
  let family : Set (Set V) := {D | D ⊆ C ∧ D.Nonempty ∧ ∃ p, Connected (common G H p) D}
  have some : family.Nonempty := by
    obtain ⟨x,hx⟩ := active
    refine ⟨{x},Set.singleton_subset_iff.mpr hx,Set.singleton_nonempty x,0,?_⟩
    rintro u (rfl : u = x) v (rfl : v = u)
    exact Joined.refl (Set.mem_singleton _)
  obtain ⟨D,⟨sub,nonempty,p,h⟩,maximal⟩ :=
    Set.exists_max_image family Set.ncard family.toFinite some
  suffices C ⊆ D by rw [Set.Subset.antisymm this sub]; exact ⟨p,h⟩
  intro y hy
  by_contra out
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨u,hu,v,hv,new,_,edge⟩ := frontier (conn x (sub hx) y hy) hx out
  have grow := extend par h hu new edge
  have le := maximal (insert v D) ⟨Set.insert_subset hv sub,Set.insert_nonempty ..,grow⟩
  exact (Set.ncard_lt_ncard (Set.ssubset_insert new) (Set.toFinite _)).not_ge le

end GroupOptimization.DeltaModularIP.Shared.Signed.LineUp

/-! # Gluing the switches of disjoint branches -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open LineUp in
theorem lineUp :
    open Finset Function in
    open scoped Classical in
    ∀ {V I R : Type} [Fintype V] (G : Net V) (H : R → Net V) (C : I → Set V),
      (∀ β, Parallel G (H β)) → Full G C →
      ∃ (J : Net V) (p : R → V → ZMod 2), J.Sub G ∧
        (∀ i, Connected J (C i)) ∧
        (∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0) := by
  classical
  intro V I R _ G H C par full
  obtain ⟨active,apart,conn,_⟩ := full
  choose q h using fun i ↦ branch par (active i) (conn i)
  let p (β : R) (x : V) := if hx : ∃ i, x ∈ C i then q hx.choose β x else 0
  have agree (i : I) (β : R) : Set.EqOn (p β) (q i β) (C i) := by
    intro x hx
    have mem : ∃ j, x ∈ C j := ⟨i,hx⟩
    have eq : mem.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) mem.choose_spec hx
    simp only [p, dite_eq_left mem, eq]
  refine ⟨common G H p,p,fun _ _ _ e ↦ e.1,fun i ↦ transport (h i) (agree i),?_⟩
  intro x y b e β
  change (H β).adj x y (p β x + 0 + p β y)
  rw [add_zero]
  exact e.2 β

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Finding a path with both endpoint branches intact -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open scoped Classical

variable {I V : Type}

theorem touched [Fintype I] [Fintype V] (C : I → Set V)
    (apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (H : Set V) :
    {i | ¬ Disjoint (C i) H}.ncard ≤ H.ncard := by
  let T := {i | ¬ Disjoint (C i) H}
  have hit (i : T) : ∃ v : H, v.val ∈ C i.val := by
    obtain ⟨v,hv,mem⟩ := Set.not_disjoint_iff.mp i.property
    exact ⟨⟨v,mem⟩,hv⟩
  choose f inside using hit
  have inj : Function.Injective f := by
    intro i j same
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (inside i) (same.symm ▸ inside j)
  simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using
    Fintype.card_le_of_injective f inj

theorem Rooted.intact {C : I → Set V} {r : I → V} [Fintype V] {G : Net V} {k : ℕ}
    (h : Rooted G C r) (S : Fin (4*k) → Set V)
    (odd : ∀ i, Odd G (Set.range r) (S i))
    (apart : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (H : Set V) (few : H.ncard < 2*k) :
    ∃ i x y, Path G (r x) (r y) 1 (S i) ∧ Disjoint (S i) H ∧
      Disjoint (C x) H ∧ Disjoint (C y) H := by
  have ends (i) : ∃ x y, Path G (r x) (r y) 1 (S i) := by
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,p⟩ := odd i
    exact ⟨x,y,p⟩
  choose x y path using ends
  let B (i) := C (x i) ∪ C (y i)
  have separate : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    have dis (u v) (hu : r u ∈ S i) (hv : r v ∈ S j) : Disjoint (C u) (C v) :=
      h.apart fun eq ↦ Set.disjoint_left.mp (apart ne) hu (eq.symm ▸ hv)
    have left := dis _ _ (path i).left (path j).left
    have right := dis _ _ (path i).right (path j).right
    exact Disjoint.sup_left (Disjoint.sup_right left (dis _ _ (path i).left (path j).right))
      (Disjoint.sup_right (dis _ _ (path i).right (path j).left) right)
  have good : ∃ i, Disjoint (S i) H ∧ Disjoint (B i) H := by
    by_contra none
    have cover : (Set.univ : Set (Fin (4*k))) ⊆
        {i | ¬ Disjoint (S i) H} ∪ {i | ¬ Disjoint (B i) H} := by
      intro i _
      by_cases clean : Disjoint (S i) H
      · exact .inr fun clear ↦ none ⟨i,clean,clear⟩
      exact .inl clean
    have bound := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (touched S apart H) (touched B separate H)))
    rw [Set.ncard_univ,Nat.card_fin] at bound
    omega
  obtain ⟨i,clean,clear⟩ := good
  exact ⟨i,x i,y i,path i,clean,clear.mono_left Set.subset_union_left,
    clear.mono_left Set.subset_union_right⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Restriction of a clique model to a path-closed part -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G : Net V} {D B L R : Set V} {x y : V} {b : ZMod 2}

theorem Closed.connected_inter (closed : Closed G D B)
    (conn : Connected G L) (sub : L ⊆ D) : Connected G (L ∩ B) := by
  rintro u ⟨hu,ub⟩ v ⟨hv,vb⟩
  obtain ⟨a,S,inside,path⟩ := conn u hu v hv
  exact ⟨a,S,Set.subset_inter inside (closed u ub v vb a S path (inside.trans sub)),path⟩

/-- Join the two points of the closed part through the prescribed edge.
The branch paths are disjoint, so the concatenation is simple. -/
theorem Closed.link (closed : Closed G D B)
    (left : Connected G L) (right : Connected G R) (apart : Disjoint L R)
    (ld : L ⊆ D) (rd : R ⊆ D) (lb : (L ∩ B).Nonempty) (rb : (R ∩ B).Nonempty)
    (hx : x ∈ L) (hy : y ∈ R) (edge : G.adj x y b) : x ∈ B ∧ y ∈ B := by
  obtain ⟨u,hu,ub⟩ := lb
  obtain ⟨v,hv,vb⟩ := rb
  obtain ⟨a,S,sl,p⟩ := left u hu x hx
  obtain ⟨c,T,tr,q⟩ := right y hy v hv
  have away : x ∉ T := fun h ↦ Set.disjoint_left.mp apart hx (tr h)
  have meet : S ∩ insert x T ⊆ {x} := by
    rintro z ⟨hz,e|ht⟩
    · exact e
    exact (Set.disjoint_left.mp apart (sl hz) (tr ht)).elim
  have path := p.merge (Path.step edge away q) meet
  have sub := closed u ub v vb _ _ path (Set.union_subset (sl.trans ld)
    (Set.insert_subset_iff.mpr ⟨ld hx,tr.trans rd⟩))
  exact ⟨sub (.inl p.right),sub (.inr (.inr q.left))⟩

/-- A path with one prescribed crossing remains available when both
ends lie in a path-closed part and neither branch has been touched. -/
theorem closedModel :
    open Finset Function in
    open scoped Classical in
    ∀ {V I : Type} (G : Net V) (C : I → Set V) (D B : Set V),
      Full G C → Closed G D B → (∀ i, C i ⊆ D) → (∀ i, (C i ∩ B).Nonempty) →
        Full G (fun i ↦ C i ∩ B) := by
  intro V I G C D B full closed sub hit
  obtain ⟨_,apart,conn,links⟩ := full
  refine ⟨hit,fun _ _ ne ↦ (apart ne).mono Set.inter_subset_left Set.inter_subset_left,
    fun i ↦ closed.connected_inter (conn i) (sub i),?_⟩
  intro i j ne
  obtain ⟨b,x,hx,y,hy,edge⟩ := links i j ne
  obtain ⟨xb,yb⟩ := closed.link (conn i) (conn j) (apart ne) (sub i) (sub j)
    (hit i) (hit j) hx hy edge
  exact ⟨b,x,⟨hx,xb⟩,y,⟨hy,yb⟩,edge⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Reserving primary crossings for odd edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed.Thinning

open scoped Classical

variable {I V : Type} {G : Net V} {B : I × Bool → Set V}

def extend (B : I × Bool → Set V) (i : I) := B (i,false) ∪ B (i,true)

def primary (B : I × Bool → Set V) (x y : V) :=
  ∃ i j, i ≠ j ∧ x ∈ B (i,false) ∧ y ∈ B (j,false)

theorem primary.swap {x y : V} (h : primary B x y) : primary B y x := by
  obtain ⟨i,j,d,hx,hy⟩ := h
  exact ⟨j,i,d.symm,hy,hx⟩

def thin (G : Net V) (B : I × Bool → Set V) : Net V where
  adj x y b := G.adj x y b ∧ b = if primary B x y then 1 else 0
  ne := fun _ _ _ h ↦ G.ne h.1
  symm := by
    intro x y b h
    have eq : primary B y x ↔ primary B x y := ⟨primary.swap,primary.swap⟩
    exact ⟨G.symm h.1,by rw [eq,h.2]⟩

theorem apart (m : Model G B) : Pairwise (fun i j ↦ Disjoint (extend B i) (extend B j)) := by
  intro i j ne
  have dis (a b : Bool) : Disjoint (B (i,a)) (B (j,b)) :=
    m.apart (fun eq ↦ ne (congrArg Prod.fst eq))
  exact Disjoint.sup_left (Disjoint.sup_right (dis _ _) (dis _ _))
    (Disjoint.sup_right (dis _ _) (dis _ _))

theorem internal (m : Model G B) {i : I} {x y : V}
    (hx : x ∈ extend B i) (hy : y ∈ extend B i) : ¬ primary B x y := by
  rintro ⟨j,l,ne,hj,hl⟩
  have ji : j = i := by
    by_contra diff
    exact Set.disjoint_left.mp (apart m diff) (.inl hj) hx
  exact Set.disjoint_left.mp (apart m (show i ≠ l by rwa [← ji])) hy (.inl hl)

theorem model (m : Model G B) : Model (thin G B) (extend B) := by
  refine ⟨fun i ↦ (m.active (i,false)).mono Set.subset_union_left,apart m,?_,?_⟩
  · intro i
    obtain ⟨u,hu,v,hv,e⟩ := m.link (i,false) (i,true) (by simp)
    have conn : Connected G.clean (extend B i) :=
      (m.tree _).join (m.tree _) (c := 0) ⟨u,hu,v,hv,e,rfl⟩
    intro x hx y hy
    obtain ⟨b,S,sub,path⟩ := conn x hx y hy
    refine ⟨b,S,sub,path.transfer ?_⟩
    intro s hs t ht c edge
    exact ⟨⟨edge.1,edge.2.trans (ite_eq_right (internal m (sub hs) (sub ht))).symm⟩,edge.2⟩
  intro i j ne
  obtain ⟨x,hx,y,hy,e⟩ := m.link (i,true) (j,true) (by simp [ne])
  refine ⟨x,.inr hx,y,.inr hy,e,(ite_eq_right ?_).symm⟩
  rintro ⟨l,_,_,hl,_⟩
  exact Set.disjoint_left.mp (m.apart (show (i,true) ≠ (l,false) by simp)) hx hl

theorem room (m : Model G B) (i : I) : (extend B i).Nontrivial := by
  obtain ⟨x,hx,y,hy,e⟩ := m.link (i,false) (i,true) (by simp)
  exact ⟨x,.inl hx,y,.inr hy,G.ne e⟩

theorem odd {i j : I} (diff : i ≠ j) (h : Joins G (B (i,false)) (B (j,false)) 1) :
    Joins (thin G B) (extend B i) (extend B j) 1 := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,.inl hx,y,.inl hy,e,(ite_eq_left (show primary B x y from ⟨i,j,diff,hx,hy⟩)).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Signed.Thinning

end

/-! # Thinning a doubled signed clique to a simple model -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

namespace Thinning

def index {n : ℕ} (z : (Fin n × Bool) × Bool) : Fin (n+n) × Bool :=
  (finSumFinEquiv (if z.2 then Sum.inr z.1.1 else Sum.inl z.1.1),z.1.2)

theorem injective {n : ℕ} : Function.Injective (index (n := n)) := by
  rintro ⟨⟨i,a⟩,s⟩ ⟨⟨j,b⟩,t⟩ h
  obtain ⟨eq,rfl⟩ := Prod.mk.inj h
  have same := finSumFinEquiv.injective eq
  cases s <;> cases t <;> simp_all [index]

end Thinning

theorem thinExtra :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} (G : Net V) (n : ℕ), Extra G (n+n) →
      ∃ (p : V → ZMod 2) (H : Net V) (B : Fin n × Bool → Set V),
        H.Sub (G.shift p) ∧ SimpleExtra H B := by
  rintro V G n ⟨p,A,m,extra⟩
  let B := A ∘ Thinning.index
  have model : Model (G.shift p) B :=
    ⟨fun i ↦ m.active _,fun _ _ ne ↦ m.apart (Thinning.injective.ne ne),
      fun i ↦ m.tree _,fun i j ne ↦ m.link _ _ (Thinning.injective.ne ne)⟩
  refine ⟨p,Thinning.thin (G.shift p) B,Thinning.extend B,
    fun _ _ _ e ↦ e.1,Thinning.model model,?_,Thinning.room model,?_⟩
  · exact fun _ _ _ _ e f ↦ e.2.trans f.2.symm
  intro i
  exact Thinning.odd (by simp) (extra (finSumFinEquiv (Sum.inl i)))

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Preservation of path closure under relabeling and switching -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

variable {V : Type} {G H J : Net V} {S B : Set V} {x y : V} {b : ZMod 2}
  {w : Cost V} {d k : ℕ} {p q : V → ZMod 2}

theorem Parallel.symm (h : Parallel G H) : Parallel H G :=
  fun x y ↦ (h x y).symm

theorem Parallel.trans (h : Parallel G H) (g : Parallel H J) : Parallel G J :=
  fun x y ↦ (h x y).trans (g x y)

theorem Trip.relabel (h : Trip G w x y b S d) (par : Parallel G H) :
    ∃ c, Trip H w x y c S d := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | step edge away _ ih =>
    obtain ⟨_,adj⟩ := (par _ _).mp ⟨_,edge⟩
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.step adj away tail⟩

theorem Path.relabel (h : Path G x y b S) (par : Parallel G H) :
    ∃ c, Path H x y c S := Trip.relabel h par

theorem parallelClosure :
    open Finset Function in
    open scoped Classical in
    ∀ {V : Type} (G H : Net V), Parallel G H → ∀ D B, Closed G D B → Closed H D B := by
  intro V G H par D B closed x hx y hy b S path sub
  obtain ⟨c,original⟩ := path.relabel par.symm
  exact closed x hx y hy c S original sub

theorem Net.shift_adj (h : G.adj x y b) (p : V → ZMod 2) :
    (G.shift p).adj x y (p x + b + p y) := by
  change G.adj x y (p x + (p x + b + p y) + p y)
  rwa [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem Net.parallel_shift (G : Net V) (p : V → ZMod 2) : Parallel G (G.shift p) := by
  intro x y
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,Net.shift_adj h p⟩
  · rintro ⟨b,h⟩
    exact ⟨p x + b + p y,h⟩

theorem Net.shift_shift (G : Net V) (p q : V → ZMod 2) :
    (G.shift p).shift q = G.shift (p + q) := by
  unfold shift
  congr 1
  funext x y b
  simp only [Pi.add_apply]
  congr 1
  ac_rfl

theorem Extra.unshift (h : Extra (G.shift p) k) : Extra G k := by
  obtain ⟨q,A,model,extra⟩ := h
  rw [Net.shift_shift] at model extra
  exact ⟨p + q,A,model,extra⟩

theorem Balanced.unshift (h : Balanced (G.shift p) B q) : Balanced G B (p + q) := by
  intro x hx y hy b adj
  have label := h x hx y hy _ (Net.shift_adj adj p)
  simp only [Pi.add_apply]
  calc
    b = p x + (p x + b + p y) + p y := by
      rw [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    _ = p x + q x + (p y + q y) := by rw [label]; ac_rfl

end GroupOptimization.DeltaModularIP.Shared.Signed

/-! # Common roots for a family of parallel networks -/

namespace GroupOptimization.DeltaModularIP.Shared.Signed

theorem normalize_of_line (line : (
    open Finset Function in
    open scoped Classical in
    ∀ {V I R : Type} [Fintype V] (G : Net V) (H : R → Net V) (C : I → Set V),
      (∀ β, Parallel G (H β)) → Full G C →
      ∃ (J : Net V) (p : R → V → ZMod 2), J.Sub G ∧
        (∀ i, Connected J (C i)) ∧
        (∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0))) :
    open Finset Function in
    open scoped Classical in
    ∀ a m : ℕ, ∃ n : ℕ, ∀ {V : Type} [Fintype V] (G : Net V) (H : Fin a → Net V)
      (C : Fin n → Set V), (∀ β, Parallel G (H β)) → Full G C →
      ∃ (D : Fin m → Set V) (r : Fin m → V) (p : Fin a → V → ZMod 2),
        (∀ β, Rooted ((H β).shift (p β)) D r) ∧
        ∀ j, ∃ i, r j ∈ C i ∧ C i ⊆ D j := by
  intro a m
  obtain ⟨n,select⟩ := Normalizing.select (Fin a → ZMod 2) (Fin m × Bool)
  refine ⟨n,?_⟩
  intro V _ G H C parallel full
  obtain ⟨J,p,sub,conn,zero⟩ := line G H C parallel full
  obtain ⟨color,edges⟩ := Normalizing.paint H p parallel full
  obtain ⟨l,r,c,ne,same⟩ := select color
  obtain ⟨q,model⟩ := Normalizing.branches full sub conn zero l r ne c (by
    intro i j
    rw [← same i j]
    exact edges _ _ (ne i j))
  obtain ⟨root,rooted⟩ := twinBranches _ _ model
  refine ⟨_,root,q,fun β ↦ rooted.sub (fun _ _ _ edge ↦ edge.2.2 β),?_⟩
  intro j
  rcases rooted.root j with (hx|hx)|(hx|hx)
  · exact ⟨l (j,false),hx,fun _ h ↦ .inl (.inl h)⟩
  · exact ⟨r (j,false),hx,fun _ h ↦ .inl (.inr h)⟩
  · exact ⟨l (j,true),hx,fun _ h ↦ .inr (.inl h)⟩
  · exact ⟨r (j,true),hx,fun _ h ↦ .inr (.inr h)⟩

theorem normalize :
    open Finset Function in
    open scoped Classical in
    ∀ a m : ℕ, ∃ n : ℕ, ∀ {V : Type} [Fintype V] (G : Net V) (H : Fin a → Net V)
      (C : Fin n → Set V), (∀ β, Parallel G (H β)) → Full G C →
      ∃ (D : Fin m → Set V) (r : Fin m → V) (p : Fin a → V → ZMod 2),
        (∀ β, Rooted ((H β).shift (p β)) D r) ∧
        ∀ j, ∃ i, r j ∈ C i ∧ C i ⊆ D j := normalize_of_line lineUp

end GroupOptimization.DeltaModularIP.Shared.Signed
