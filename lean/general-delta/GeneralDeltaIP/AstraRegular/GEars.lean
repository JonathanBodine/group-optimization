import GeneralDeltaIP.AstraRegular.GPaths

/-! Group-labelled version of the signed path construction. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

namespace Path

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {x y z : V} {b c : Γ} {S T : Set V}

theorem nil (x : V) : Path G x x 0 {x} := Trip.nil x

theorem step (adj : G.adj x y b) (away : x ∉ S) (tail : Path G y z c S) :
    Path G x z (b+c) (insert x S) := Trip.step adj away tail

theorem edge (h : G.adj x y b) : Path G x y b {x,y} := Trip.edge 0 h

theorem left (h : Path G x y b S) : x ∈ S := Trip.left h

theorem right (h : Path G x y b S) : y ∈ S := Trip.right h

theorem same (h : Path G x y b S) (eq : x = y) : b = 0 ∧ S = {x} := by
  obtain ⟨hb,hS,_⟩ := Trip.same h eq
  exact ⟨hb,hS⟩

theorem reverse (h : Path G x y b S) : Path G y x (-b) S :=
  Trip.reverse h (fun _ _ _ ↦ rfl)

theorem merge (h : Path G x y b S) (k : Path G y z c T) (sub : S ∩ T ⊆ {y}) :
    Path G x z (b+c) (S ∪ T) := Trip.merge h k sub

theorem split (h : Path G x y b S) (hz : z ∈ S) :
    ∃ a c L R, Path G x z a L ∧ Path G z y c R ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b := by
  obtain ⟨a,c,L,R,l,r,hL,hR,union,meet,parity,_⟩ := Trip.split h hz
  exact ⟨a,c,L,R,hL.path,hR.path,union,meet,parity⟩

theorem cost (h : Path G x y b S) (w : Cost Γ V) : ∃ d, Trip G w x y b S d :=
  Trip.recost h w

end Path

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

def Net.clean (G : Net Γ V) : Net Γ V where
  adj u v b := G.adj u v b ∧ b = 0
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,by rw [h.2,neg_zero]⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def Net.shift (G : Net Γ V) (p : V → Γ) : Net Γ V where
  adj u v b := G.adj u v (b - p u + p v)
  symm := by
    intro x y b h
    rw [show -b - p y + p x = -(b - p x + p y) by abel]
    exact G.symm h
  ne := fun _ _ _ h ↦ G.ne h

def Net.Sub (G H : Net Γ V) := ∀ ⦃x y b⦄, G.adj x y b → H.adj x y b

def Joins (G : Net Γ V) (A B : Set V) (b : Γ) :=
  ∃ x ∈ A, ∃ y ∈ B, G.adj x y b

def Reaches (G : Net Γ V) (D : Set V) :=
  Relation.ReflTransGen (fun u v ↦ (∃ b, G.adj u v b) ∧ v ∈ D)

def Route : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] (G : Net Γ V) (D : Set V) (x y : V), x ∈ D →
    (Reaches G D x y ↔ Joined G D x y)

def Ear (G : Net Γ V) (B : Set V) (x y : V) (b : Γ) (S : Set V) :=
  Path G x y b S ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ S ∩ B ⊆ {x,y}

def Closed (G : Net Γ V) (D B : Set V) :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ b S, Path G x y b S → S ⊆ D → S ⊆ B

def EarCriterion : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] (G : Net Γ V) (D B : Set V),
    Closed G D B ↔ ∀ x y b S, Ear G B x y b S → S ⊆ D → S ⊆ B

def Anchored (G : Net Γ V) (T B : Set V) :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ (u v : V) (a b : Γ) (L R : Set V),
    u ∈ T ∧ v ∈ T ∧ Path G x u a L ∧ Path G y v b R ∧ L ⊆ B ∧ R ⊆ B ∧ Disjoint L R

def EarExtension : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] (G : Net Γ V) (T B : Set V), Anchored G T B →
    ∀ x y b S, Ear G B x y b S → Anchored G T (B ∪ S)

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {A B D S : Set V} {x y z : V}
    {w : Cost Γ V} {d : ℕ} {b : Γ}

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

theorem route : Route := by
  intro Γ V _ G D x y hx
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

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {B D : Set V}

/-- Split at an internal vertex of the old set until only ears remain. -/
private theorem inside
    (test : ∀ u v a T, Ear G B u v a T → T ⊆ D → T ⊆ B)
    {x y : V} {b : Γ} {S : Set V}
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

theorem earCriterion : EarCriterion := by
  intro Γ V _ G D B
  constructor
  · rintro closed x y b S ⟨p,hx,hy,_,_⟩
    exact closed x hx y hy b S p
  exact fun test _ hx _ hy _ _ ↦ inside test hx hy

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
