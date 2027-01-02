import GroupOptimization.DeltaModularIP.Shared.Carve.Rim
import GroupOptimization.DeltaModularIP.Shared.Rings.Strip

/-! # Heights for a nested family of separators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

structure Chain (P : Set V) (R A : ℕ → Set V) (l : ℕ) : Prop where
  apart : ∀ i, 0 < i → i ≤ l → Disjoint (R i) (A i)
  start : ∀ i, 0 < i → i ≤ l → Disjoint P (R i ∪ A i)
  before : ∀ i j, 0 < i → i < j → j ≤ l → R j ∪ A j ⊆ A i

structure Height (P : Set V) (R A : ℕ → Set V) (l : ℕ) (f : V → ℕ) : Prop where
  start : ∀ v ∈ P, f v = 0
  bound : ∀ v, f v ≤ 2*l+1
  equal : ∀ i, 0 < i → i ≤ l → Rings.ring f i = R i
  after : ∀ i, 0 < i → i ≤ l → ∀ v, 2*i < f v ↔ v ∈ A i

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

/-! # Inner and outer edge classes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

def inside (c d : E → F) (H : Set E) (t : Bits F) (e : Fin (n+1) → E) :=
  side c d H t 1 ∪ Set.range e

def split (a b : E → V) (H S : Set E) (A R : Set V) :=
  S ⊆ H ∧ fringe a b H A ⊆ S ∧ S ⊆ complete a b H (A ∪ R)

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

/-! # The two edge sets of a page form a scene division -/

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Carve

theorem divide :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Scenery in
    ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V},
      Page a b H p c d q y e t A →
      let S := inside c d H t e
      split a b H S A (Set.range y) ∧ H \ S = side c d H t 0 := by
  intro E V F m n a b H p c d q y e t A page S
  obtain ⟨touch,ends,_⟩ := attach page.row page.col page.reg
  refine ⟨⟨Set.union_subset (fun _ h ↦ h.1) page.row.sub,
    touch.trans Set.subset_union_left,Set.union_subset ends ?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨page.row.sub (Set.mem_range_self i),?_⟩
    rcases page.row.join i with ⟨l,r⟩ | ⟨l,r⟩ <;>
      rw [l,r] <;> exact ⟨Or.inr (Set.mem_range_self _),Or.inr (Set.mem_range_self _)⟩
  ext i
  constructor
  · rintro ⟨hi,out⟩
    have eq : t (c i) = t (d i) := by
      by_contra ne
      exact out (Or.inr ((page.col.cross i hi).mp ne))
    have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bit (t (c i)) with zero | one
    · exact ⟨hi,zero,eq.symm.trans zero⟩
    exact (out (Or.inl ⟨hi,one,eq.symm.trans one⟩)).elim
  rintro ⟨hi,l,r⟩
  refine ⟨hi,?_⟩
  rintro (one|hit)
  · exact zero_ne_one (l.symm.trans one.2.1)
  exact (page.col.cross i hi).mpr hit (l.trans r.symm)

theorem border :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Scenery in
    ∀ {E V F : Type} {m n : ℕ} {G : Scene E V}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V},
      Page G.a G.b G.graph p c d q y e t A → G.rim ⊆ Set.range p →
      Scenery.Divide G (inside c d G.graph t e) y (closed y A)ᶜ := by
  intro E V F m n G p c d q y e t A page rim
  obtain ⟨sub,touch,ends⟩ := (divide page).1
  refine ⟨sub,page.row.points,fun i h ↦ h (Or.inr (Set.mem_range_self i)),?_,?_,?_⟩
  · intro v hv
    exact Or.inl (fun h ↦ h.elim (Set.disjoint_left.mp page.base (rim hv))
      (Set.disjoint_left.mp page.sep (rim hv)))
  · intro i hi
    exact ⟨fun h ↦ h (ends hi).2.1,fun h ↦ h (ends hi).2.2⟩
  rintro i ⟨hi,out⟩
  have off (v : V) (avoid : v ∉ A) : v ∈ (closed y A)ᶜ ∪ Set.range y := by
    by_cases hv : v ∈ Set.range y
    · exact Or.inr hv
    exact Or.inl (fun h ↦ h.elim avoid hv)
  exact ⟨off _ (fun h ↦ out (touch ⟨hi,Or.inl h⟩)),off _ (fun h ↦ out (touch ⟨hi,Or.inr h⟩))⟩

end GroupOptimization.DeltaModularIP.Shared.Tiers

/-! # Reading the intermediate annuli at the chosen heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

structure Stack (a b : E → V) (H : Set E) (p : Fin (m+1) → V) (c d : E → F)
    (q : Fin (m+1) → F) (R A : ℕ → Set V) (l : ℕ) : Prop where
  chain : Chain (Set.range p) R A (l+1)
  pages : ∀ i, 0 < i → i ≤ l+1 → ∃ (k : ℕ) (v : Fin (k+1) → V) (g : Fin (k+1) → E)
    (s : Bits F), Set.range v = R i ∧ Page a b H p c d q v g s (A i)
  conn : ∀ i, 0 < i → i ≤ l+1 → Tied a b H (A i ∪ R i)

def RingData (a b : E → V) (H L : Set E) (R : ℕ → Set V) (l : ℕ) (f : V → ℕ) :=
  ∀ i, 0 < i → i ≤ l →
    (Rings.ring f i).Nonempty ∧ Tied a b L (Rings.ring f i) ∧
      ∀ j, i < j → j ≤ l → complete a b H (R i) ⊆ Rings.outerEdges a b L f j

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

/-! # Retaining specified separating sets in a smaller annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

theorem band :
    ∀ {E V F : Type} [Fintype E] [Fintype F] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
      {e : Fin (n+1) → E} {t : Bits F} {A : Set V},
      Witness a b H p c d q → Page a b H p c d q y e t A →
      ∀ {L : Set E} {C : Set (Set E)}, L ⊆ side c d H t 0 →
      (∀ B ∈ C, Surface.Seam c d (side c d H t 0) q (lip c d t e 0) B ∧ B ⊆ L) →
      Surface.Band a b L p y C := by
  intro E V F _ _ m n a b H p c d q y e t A wit pg L C sub cert
  have outer := (cut wit pg.row pg.col pg.sep).2.2
  obtain ⟨g,hg⟩ := Surface.representatives c d (side c d H t 0 \ L)
  refine ⟨F,inferInstance,_,_,_,_,Surface.delete outer sub hg,?_⟩
  intro B hb
  obtain ⟨seam,inL⟩ := cert B hb
  exact Surface.seamDelete sub hg seam (Set.inter_subset_left.trans inL)

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

/-! # Annular caps from the earlier pages of a stack -/

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Carve Rings

theorem caps_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Scenery in
    ∀ {E V : Type} {l : ℕ} {a b : E → V} {H L : Set E}
      {P : Set V} {R A : ℕ → Set V} {f : V → ℕ}, Height P R A (l+1) f →
      L ⊆ H → ∀ i, 0 < i → i ≤ l →
      Rings.outerEdges a b L f i ⊆ H \ complete a b H (A i ∪ R i)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Scenery in
    ∀ {E V F : Type} {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ} {S : Set E},
      Stack a b H p c d q R A l → Height (Set.range p) R A (l+1) f →
      split a b H S (A (l+1)) (R (l+1)) → RingData a b H (H \ S) R l f) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Scenery in
    ∀ {E V F : Type} [Fintype E] [Fintype F] {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ} {S : Set E},
      Witness a b H p c d q → Stack a b H p c d q R A l →
      Height (Set.range p) R A (l+1) f → split a b H S (A (l+1)) (R (l+1)) →
      ∀ n j, 0 < n → n ≤ j → j ≤ l →
      ∃ (k : ℕ) (y : Fin (k+1) → V), Set.range y = Rings.ring f j ∧
        Surface.Band a b (Rings.outerEdges a b (H \ S) f j) p y
          (Rings.seams a b (H \ S) f n j)) := by
  intro before intermediate E V F _ _ m l a b H p c d q R A f S wit stack height cut n j hn nj jl
  have hj := hn.trans_le nj
  have bound : j ≤ l+1 := by omega
  obtain ⟨k,y,e,t,ry,page⟩ := stack.pages j hj bound
  refine ⟨k,y,ry.trans (height.equal j hj bound).symm,band wit page ?_ ?_⟩
  · obtain ⟨division,eq⟩ := divide page
    rw [← eq]
    have inc := division.2.2
    rw [ry] at inc
    intro x hx
    obtain ⟨mem,off⟩ := before height Set.sdiff_subset j hj jl hx
    exact ⟨mem,fun h ↦ off (inc h)⟩
  rintro _ ⟨i,ni,ij,rfl⟩
  have hi := hn.trans_le ni
  have il : i ≤ l := by omega
  have ib : i ≤ l+1 := by omega
  have prior := (intermediate stack height cut i hi il).2.2 j ij jl
  have same : belt a b (H \ S) f i = complete a b H (R i) := by
    unfold belt
    rw [height.equal i hi ib]
    exact Set.Subset.antisymm (fun _ h ↦ ⟨h.1.1,h.2⟩) (fun _ h ↦ ⟨(prior h).1,h.2⟩)
  rw [same]
  refine ⟨?_,prior⟩
  obtain ⟨r,v,g,s,rv,old⟩ := stack.pages i hi ib
  have sub := stack.chain.before i j hi ij bound
  have tied := stack.conn j hj bound
  rw [← ry] at sub tied
  have off : Disjoint (Set.range v) (A j) := by
    rw [rv]
    exact (stack.chain.apart i hi ib).mono_right (Set.subset_union_right.trans sub)
  obtain ⟨u,left,right,flat⟩ :=
    (nested old page tied (Set.subset_union_left.trans sub) off).2
  refine ⟨u,left,right,fun x hx miss ↦ flat x hx ?_⟩
  rintro ⟨z,rfl⟩
  apply miss
  rw [← rv]
  refine ⟨old.row.sub (Set.mem_range_self z),?_⟩
  rcases old.row.join z with ⟨lft,rgt⟩|⟨lft,rgt⟩ <;>
    rw [lft,rgt] <;> exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩

end GroupOptimization.DeltaModularIP.Shared.Tiers

/-! # Edges cannot jump over a page boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

private theorem high {V : Type} {l i : ℕ} {P : Set V} {R A : ℕ → Set V} {f : V → ℕ}
    (height : Height P R A l f) (pos : 0 < i) (hi : i ≤ l)
    {v : V} (mem : v ∈ A i ∪ R i) : 2*i ≤ f v := by
  rw [← height.equal i pos hi] at mem
  rcases mem with inside | rim
  · exact ((height.after i pos hi v).mpr inside).le
  exact le_of_eq (Eq.symm rim)

theorem grade :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Carve Scenery in
    ∀ {E V F : Type} {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ},
      Stack a b H p c d q R A l → Height (Set.range p) R A (l+1) f → Rings.Graded a b H f := by
  intro E V F m l a b H p c d q R A f stack height e he i
  by_cases pos : 0 < i
  · by_cases hi : i ≤ l+1
    · obtain ⟨k,y,g,s,eq,page⟩ := stack.pages i pos hi
      obtain ⟨_,fringe,ends⟩ := (divide page).1
      rw [eq] at ends
      constructor
      · intro lt
        by_contra! gt
        have h := ends (fringe ⟨he,Or.inr ((height.after i pos hi _).mp gt)⟩)
        exact lt.not_ge (high height pos hi h.2.1)
      intro lt
      by_contra! gt
      have h := ends (fringe ⟨he,Or.inl ((height.after i pos hi _).mp gt)⟩)
      exact lt.not_ge (high height pos hi h.2.2)
    have := height.bound (a e)
    have := height.bound (b e)
    omega
  omega

theorem before :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Carve Scenery in
    ∀ {E V : Type} {l : ℕ} {a b : E → V} {H L : Set E}
      {P : Set V} {R A : ℕ → Set V} {f : V → ℕ}, Height P R A (l+1) f →
      L ⊆ H → ∀ i, 0 < i → i ≤ l →
      Rings.outerEdges a b L f i ⊆ H \ complete a b H (A i ∪ R i) := by
  rintro E V l a b H L P R A f height sub i pos hi e ⟨he,low⟩
  have lower {v : V} (hv : v ∈ A i ∪ R i) :=
    high height pos (hi.trans (Nat.le_succ l)) hv
  refine ⟨sub he,fun h ↦ ?_⟩
  exact low.elim (fun lt ↦ lt.not_ge (lower h.2.1)) (fun lt ↦ lt.not_ge (lower h.2.2))

end GroupOptimization.DeltaModularIP.Shared.Tiers

/-! # The intermediate rings survive the final separation -/

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Carve WallGraph

theorem intermediate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular PairRepair Faces Scenery in
    ∀ {E V F : Type} {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ} {S : Set E},
      Stack a b H p c d q R A l → Height (Set.range p) R A (l+1) f →
      split a b H S (A (l+1)) (R (l+1)) → RingData a b H (H \ S) R l f := by
  intro E V F m l a b H p c d q R A f S stack height split i pos le
  have lt : i < l + 1 := Nat.lt_succ_of_le le
  have ring := height.equal i pos lt.le
  obtain ⟨k,v,g,s,eq,page⟩ := stack.pages i pos lt.le
  have tied : Tied a b H (R i) := by
    rw [← eq]
    exact (attach page.row page.col page.reg).2.2.2
  have keep (e) (he : e ∈ H) (ha : a e ∈ R i) : e ∈ H \ S := by
    refine ⟨he,fun hs ↦ Set.disjoint_left.mp (stack.chain.apart i pos lt.le) ha ?_⟩
    exact stack.chain.before i (l+1) pos lt le_rfl (Or.symm (split.2.2 hs).2.1)
  rw [ring]
  refine ⟨⟨v 0,eq ▸ Set.mem_range_self 0⟩,?_,?_⟩
  · intro x flat
    apply tied x
    rintro u hu w hw ⟨e,he,join⟩
    refine flat u hu w hw ⟨e,keep e he ?_,join⟩
    rcases join with ⟨h,_⟩ | ⟨h,_⟩
    · exact h.symm ▸ hu
    exact h.symm ▸ hw
  intro j ij _ e he
  have val : f (a e) = 2 * i := (show a e ∈ Rings.ring f i by rw [ring]; exact he.2.1)
  exact ⟨keep e he.1 he.2.1,Or.inl (by omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Tiers

/-! # Assigning heights by the deepest separator containing each vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

theorem assign :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular PairRepair Faces Carve Scenery in
    ∀ {V : Type} {P : Set V} {R A : ℕ → Set V} {l : ℕ}, Chain P R A l →
      ∃ f, Height P R A l f := by
  classical
  intro V P R A l chain
  let contains (v : V) (i : ℕ) := i = 0 ∨ v ∈ R i ∪ A i
  let d (v : V) := Nat.findGreatest (contains v) l
  have bound (v) : d v ≤ l := Nat.findGreatest_le _
  have mem (v) (pos : 0 < d v) : v ∈ R (d v) ∪ A (d v) := by
    have h : contains v (d v) :=
      Nat.findGreatest_spec (Nat.zero_le l) (show contains v 0 from Or.inl rfl)
    exact h.resolve_left pos.ne'
  have lower (v i) (le : i ≤ l) (h : v ∈ R i ∪ A i) : i ≤ d v :=
    Nat.le_findGreatest le (show contains v i from Or.inr h)
  let f (v : V) := 2 * d v + if d v = 0 ∨ v ∈ R (d v) then 0 else 1
  have bounds (v) : 2 * d v ≤ f v ∧ f v ≤ 2 * d v + 1 := by
    unfold f
    split <;> omega
  refine ⟨f,?_,?_,?_,?_⟩
  · intro v hv
    have zero : d v = 0 := by
      by_contra ne
      have pos := Nat.pos_of_ne_zero ne
      exact Set.disjoint_left.mp (chain.start _ pos (bound v)) hv (mem v pos)
    simp [f,zero]
  · intro v
    have := bound v
    have := bounds v
    omega
  · intro i pos le
    ext v
    change f v = 2 * i ↔ v ∈ R i
    constructor
    · intro eq
      have h := bounds v
      have same : d v = i := by omega
      by_contra out
      simp [f,same,pos.ne',out] at eq
    intro hv
    have ge := lower v i le (Or.inl hv)
    have same : d v = i := by
      by_contra ne
      have gt : i < d v := by omega
      exact Set.disjoint_left.mp (chain.apart i pos le) hv
        (chain.before i _ pos gt (bound v) (mem v (pos.trans gt)))
    simp [f,same,hv]
  intro i pos le v
  have h := bounds v
  constructor
  · intro gt
    by_cases same : d v = i
    · have inside := mem v (by omega)
      rw [same] at inside
      exact inside.resolve_left fun hv ↦ by simp [f,same,hv] at gt
    have lt : i < d v := by omega
    exact chain.before i _ pos lt (bound v) (mem v (pos.trans lt))
  intro hv
  have ge := lower v i le (Or.inr hv)
  by_cases same : d v = i
  · have out := Set.disjoint_right.mp (chain.apart i pos le) hv
    simp [f,same,pos.ne',out]
  omega

end GroupOptimization.DeltaModularIP.Shared.Tiers
