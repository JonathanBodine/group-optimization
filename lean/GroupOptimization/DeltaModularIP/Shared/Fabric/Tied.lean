import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.Grid.Dual
import GroupOptimization.DeltaModularIP.Shared.Shore.Dual

/-! # Binary words on all local columns of a signed tree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

abbrev Site (S : SignedTree n b k) := Σ u, Fin (S.cols u)
abbrev Words (S : SignedTree n b k) := Site S → Bin
abbrev Local (S : SignedTree n b k) (u : Fin b) := Fin (S.cols u) → Bin

def location (h : S.Placement) (a : Fin n) : Site S :=
  ⟨(h.owns a).choose, (S.pos _ a).get (h.owns a).choose_spec.1⟩

def atNode (S : SignedTree n b k) (u : Fin b) := Replication.read Bin (fun i : Fin (S.cols u) ↦ (⟨u,i⟩ : Site S))

def raw {e : ℕ} (s : Slot e) : (Fin e → Bin) →ₗ[Bin] Triple where
  toFun w := marker w s
  map_add' x y := by cases s <;> funext i <;> fin_cases i <;> simp [marker]
  map_smul' c x := by cases s <;> funext i <;> fin_cases i <;> simp [marker]

def endWord (S : SignedTree n b k) (u : Fin b) (j : Fin k) :=
  (raw (S.slot u j)).comp (atNode S u)

def tied (S : SignedTree n b k) (J : Finset (Fin k)) :=
  ⨅ j ∈ J, LinearMap.ker (endWord S (S.tree.parent j) j - endWord S (S.tree.child j) j)

def cycles {e : ℕ} (D : Display e) : Space e :=
  match D with
  | .graphic _ G => dual (Binary.rowSpace G.incidence)
  | .matrix _ A => dual (Binary.rowSpace A)
  | .cographic _ G => Subdivision.tension Bin G.tail G.head

/-- False means row words and true means kernel words. -/
def bag (S : SignedTree n b k) (p : Bool) (u : Fin b) :=
  if p then cycles (S.display u) else dual (cycles (S.display u))

def allBags (S : SignedTree n b k) (p : Bool) :=
  ⨅ u, (bag S p u).comap (atNode S u)

def lanes (S : SignedTree n b k) (p : Bool) (J : Finset (Fin k)) := allBags S p ⊓ tied S J

def joined (S : SignedTree n b k) (p : Bool) := lanes S p univ

def shows (S : SignedTree n b k) (p : Bool) (W : Space n) :=
  ∀ h : S.Placement, copies (joined S p) (location h) = W

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Locations, local words and marker agreement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}
variable {x : Words S} {p : Bool} {J : Finset (Fin k)}

theorem mem_tied : x ∈ tied S J ↔ ∀ j ∈ J,
    endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j x := by
  simp only [tied,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

theorem mem_bags : x ∈ allBags S p ↔ ∀ u, atNode S u x ∈ bag S p u := by
  simp only [allBags,Submodule.mem_iInf,Submodule.mem_comap]

theorem mem_lanes : x ∈ lanes S p J ↔ (∀ u, atNode S u x ∈ bag S p u) ∧
    ∀ j ∈ J, endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j x :=
  and_congr mem_bags mem_tied

theorem mem_joined : x ∈ joined S p ↔ (∀ u, atNode S u x ∈ bag S p u) ∧
    ∀ j, endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j x := by
  simp [joined,mem_lanes]

theorem location_eq (h : S.Placement) {a : Fin n} {i : Fin (S.cols u)}
    (eq : S.pos u a = some i) : location h a = ⟨u,i⟩ := by
  have same := (h.owns a).unique (show (S.pos u a).isSome by simp [eq])
    (h.owns a).choose_spec.1
  subst u
  have e : (S.pos _ a).get (h.owns a).choose_spec.1 = i :=
    Option.some.inj ((Option.some_get _).trans eq)
  exact congrArg (fun j ↦ (⟨(h.owns a).choose,j⟩ : Site S)) e

theorem name_location (h : S.Placement) (a : Fin n) :
    S.name (location h a).1 (location h a).2 = some a :=
  (h.inverse ..).mpr (Option.some_get _).symm

theorem location_injective (h : S.Placement) : Injective (location h) := by
  intro a b eq
  have val := name_location h a
  rw [eq,name_location] at val
  exact (Option.some.inj val).symm

theorem home_location (h : S.Placement) (own : Owns S home) (a : Fin n) :
    home a = (location h a).1 := (own a _).mp (h.owns a).choose_spec.1

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k}
    {u v : Fin b} {j l : Fin k} {r s : Fin 3} {x y z : Site S}

private def coord (a : Slot e) (r : Fin 3) : Option (Fin e) :=
  match a with
  | .empty => none
  | .single i => if r = 0 then some i else none
  | .triple f => some (f r)

private theorem valid_coord (a : Slot e) (r : Fin 3) :
    (∃ i, coord a r = some i) ↔ r.val < Signed.arity a := by
  cases a <;> fin_cases r <;> simp [coord,Signed.arity]

private theorem used_coord (a : Slot e) (i : Fin e) :
    i ∈ a.uses ↔ ∃ r, coord a r = some i := by
  cases a with
  | empty => simp [Slot.uses,coord]
  | single j =>
    constructor
    · rintro (rfl : i = j)
      exact ⟨0,rfl⟩
    rintro ⟨r,h⟩
    fin_cases r <;> simp [coord] at h
    exact h.symm
  | triple f => simp [Slot.uses,coord,Set.mem_range]

private theorem coord_inj {a : Slot e} {i : Fin e} (dist : a.distinct)
    (h : coord a r = some i) (g : coord a s = some i) : r = s := by
  cases a with
  | empty => contradiction
  | single j =>
    have hr := (valid_coord _ _).mp ⟨_,h⟩
    have hs := (valid_coord _ _).mp ⟨_,g⟩
    simp only [Signed.arity] at hr hs
    omega
  | triple f => exact dist (Option.some.inj (h.trans g.symm))

private def point (S : SignedTree n b k) (u : Fin b) (j : Fin k) (r : Fin 3) :
    Option (Site S) := (coord (S.slot u j) r).map (Sigma.mk u)

private theorem point_some (S : SignedTree n b k) (u : Fin b) (j : Fin k) (r : Fin 3) :
    (∃ x, point S u j r = some x) ↔ r.val < Signed.arity (S.slot u j) := by
  rw [← valid_coord]
  cases h : coord (S.slot u j) r <;> simp [point,h]

private theorem point_unique (h : S.Placement) (a : point S u j r = some x)
    (b : point S v l s = some x) : u = v ∧ j = l ∧ r = s := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨m,hm,eq⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨rfl,he⟩ := Sigma.mk.inj eq
  obtain rfl := eq_of_heq he
  have jl : j = l := by
    by_contra ne
    exact h.apart _ j l ne _ ((used_coord ..).mpr ⟨_,hi⟩) ((used_coord ..).mpr ⟨_,hm⟩)
  subst l
  exact ⟨rfl,rfl,coord_inj (h.distinct _ _) hi hm⟩

private theorem read_point (S : SignedTree n b k) (u : Fin b) (j : Fin k) (r : Fin 3)
    (w : Words S) : endWord S u j w r = ((point S u j r).map w).getD 0 := by
  change marker (atNode S u w) (S.slot u j) r = _
  unfold point
  cases S.slot u j <;> fin_cases r <;> rfl

private def pairAt (S : SignedTree n b k) (x y : Site S) :=
  ∃ j r, point S (S.tree.parent j) j r = some x ∧ point S (S.tree.child j) j r = some y

private def mates (S : SignedTree n b k) (x y : Site S) := pairAt S x y ∨ pairAt S y x

private theorem mates.symm (a : mates S x y) : mates S y x := Or.symm a

private theorem mates.ne (a : mates S x y) : x ≠ y := by
  rintro rfl
  obtain ⟨j,r,a,b⟩ := a.elim id id
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨m,_,eq⟩ := Option.map_eq_some_iff.mp b
  exact S.tree.distinct j (Sigma.mk.inj eq).1

private theorem mates.unique (h : S.Placement) (a : mates S x y) (b : mates S x z) : y = z := by
  rcases a with ⟨j,r,ax,ay⟩|⟨j,r,ay,ax⟩ <;>
    rcases b with ⟨l,s,bx,bz⟩|⟨l,s,bz,bx⟩ <;>
    obtain ⟨eq,rfl,rfl⟩ := point_unique h ax bx
  · exact Option.some.inj (ay.symm.trans bz)
  · exact (S.tree.distinct _ eq.symm).elim
  · exact (S.tree.distinct _ eq).elim
  exact Option.some.inj (ay.symm.trans bz)

private theorem tied_iff (h : S.Placement) (w : Words S) :
    w ∈ tied S univ ↔ ∀ x y, mates S x y → w x = w y := by
  rw [mem_tied]
  constructor
  · intro tie
    have same (x y) (p : pairAt S x y) : w x = w y := by
      obtain ⟨j,r,a,b⟩ := p
      simpa only [read_point,a,b,Option.map_some,Option.getD_some] using
        congrFun (tie j (mem_univ j)) r
    exact fun x y p ↦ p.elim (same x y) fun t ↦ (same y x t).symm
  intro ok j _
  funext r
  rw [read_point,read_point]
  by_cases hr : r.val < Signed.arity (S.slot (S.tree.parent j) j)
  · obtain ⟨x,a⟩ := (point_some ..).mpr hr
    rw [h.paired j] at hr
    obtain ⟨y,b⟩ := (point_some ..).mpr hr
    rw [a,b]
    exact ok x y (.inl ⟨j,r,a,b⟩)
  have l := mt (point_some ..).mp hr
  rw [h.paired j] at hr
  have r' := mt (point_some ..).mp hr
  cases a : point S (S.tree.parent j) j r with
  | some x => exact (l ⟨x,a⟩).elim
  | none =>
    cases b : point S (S.tree.child j) j r with
    | some y => exact (r' ⟨y,b⟩).elim
    | none => rfl

private theorem unnamed (h : S.Placement) (p : mates S x y) (a : Fin n) :
    x ≠ location h a := by
  have off {u j r} (eq : point S u j r = some x) : x ≠ location h a := by
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp eq
    intro e
    have named := name_location h a
    rw [← e] at named
    exact (h.partition u i).mp (by simp [show S.name u i = some a from named]) j
      ((used_coord ..).mpr ⟨_,hi⟩)
  rcases p with ⟨_,_,p,_⟩|⟨_,_,_,p⟩ <;> exact off p

private theorem cover (h : S.Placement) (x : Site S) :
    ∃ y, mates S x y ∨ (x = y ∧ ∃ a, x = location h a) := by
  obtain ⟨u,i⟩ := x
  cases e : S.name u i with
  | some a =>
    exact ⟨_,.inr ⟨rfl,a,(location_eq h ((h.inverse u i a).mp e)).symm⟩⟩
  | none =>
    have used : ¬ ∀ j, i ∉ (S.slot u j).uses := by
      rw [← h.partition,e]
      simp
    push Not at used
    obtain ⟨j,hj⟩ := used
    obtain ⟨r,hr⟩ := (used_coord _ _).mp hj
    have ptr : point S u j r = some ⟨u,i⟩ := by simp [point,hr]
    have inc : S.incident u j := by
      by_contra off
      rw [h.off u j off] at hj
      exact hj
    have ok := (valid_coord ..).mp ⟨i,hr⟩
    rcases inc with rfl|rfl
    · rw [h.paired j] at ok
      obtain ⟨y,t⟩ := (point_some ..).mpr ok
      exact ⟨y,.inl (.inl ⟨j,r,ptr,t⟩)⟩
    rw [← h.paired j] at ok
    obtain ⟨y,t⟩ := (point_some ..).mpr ok
    exact ⟨y,.inl (.inr ⟨j,r,t,ptr⟩)⟩

private theorem test_pair (h : S.Placement) (p : mates S x y) :
    Pi.single x 1 + Pi.single y 1 ∈ tied S univ := by
  apply (tied_iff h _).mpr
  intro a b ab
  by_cases ax : a = x
  · subst a
    rw [mates.unique h ab p]
    simp [p.ne,p.ne.symm]
  by_cases ay : a = y
  · subst a
    rw [mates.unique h ab p.symm]
    simp [p.ne,p.ne.symm]
  have bx : b ≠ x := fun e ↦ ay (mates.unique h ab.symm (e.symm ▸ p))
  have by' : b ≠ y := fun e ↦ ax (mates.unique h ab.symm (e.symm ▸ p.symm))
  simp [ax,ay,bx,by']

theorem tiedDual :
    open Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement),
      dual (tied S univ) = tied S univ ⊓ LinearMap.ker (Replication.read Bin (location h)) := by
  intro n b k S h
  ext w
  constructor
  · intro hw
    constructor
    · apply (tied_iff h _).mpr
      intro x y p
      have t := mem_dual.mp hw _ (test_pair h p)
      rw [add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul] at t
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ t
    change read Bin (location h) w = 0
    funext a
    have unit : Pi.single (location h a) 1 ∈ tied S univ := by
      apply (tied_iff h _).mpr
      intro x y p
      simp [unnamed h p a,unnamed h p.symm a]
    have t := mem_dual.mp hw _ unit
    rw [single_dotProduct,one_mul] at t
    exact t
  rintro ⟨tw,zero⟩
  change read Bin (location h) w = 0 at zero
  apply mem_dual.mpr
  intro v tv
  choose f hf using cover h
  have inv (x) : f (f x) = x := by
    rcases hf x with p|⟨e,_⟩
    · rcases hf (f x) with q|⟨_,a,eq⟩
      · exact mates.unique h q p.symm
      exact (unnamed h p.symm a eq).elim
    rw [← e,← e]
  have agree (t : Words S) (ht : t ∈ tied S univ) (x) : t x = t (f x) := by
    rcases hf x with p|⟨e,_⟩
    · exact (tied_iff h _).mp ht _ _ p
    exact congrArg t e
  refine Finset.sum_involution (fun x _ ↦ f x) ?_ ?_ (fun _ _ ↦ mem_univ _) (fun x _ ↦ inv x)
  · intro x _
    rw [agree v tv x,agree w tw x]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  intro x _ nz
  rcases hf x with p|⟨_,a,eq⟩
  · exact p.ne.symm
  have val : w (location h a) = 0 := congrFun zero a
  exact (nz (by rw [eq,val,mul_zero])).elim

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Regular local kernel and row spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

open Polyhedra

theorem cycles_spec :
    ∀ {e : ℕ} (D : Display e) (x : Fin e → Bin), x ∈ cycles D ↔ Kernel D x := by
  intro e D x
  cases D with
  | graphic _ G | matrix _ G => exact Triangular.cycle_iff
  | cographic _ G =>
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,fun i ↦ rfl⟩
    rintro ⟨y,h⟩
    exact ⟨y,(funext h).symm⟩

private theorem regular_cycles {e k : ℕ} (D : Display e) {slots : Fin k → Slot e}
    (shape : Signed.StrictShape slots D) : Regular (cycles D) := by
  cases D with
  | graphic _ G => exact Regular.dual ⟨_,_,incidence_tu G,rfl⟩
  | cographic _ G => exact ⟨_,_,incidence_tu G,PathTest.incidence_tension G⟩
  | matrix _ A => exact Regular.dual ⟨_,_,shape.1,rfl⟩

theorem localRegular :
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ p u, Regular (bag S p u) := by
  intro n b k S valid p u
  have reg := regular_cycles _ (valid.shape u)
  cases p
  · exact reg.dual
  · exact reg

theorem triangle :
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid →
      ∀ (u : Fin b) (j : Fin k) (f : Fin 3 → Fin (S.cols u)),
        S.slot u j = .triple f → ∀ w ∈ bag S false u, PortChart.even (w ∘ f) := by
  intro n b k S valid u j f slot w hw
  have inj := valid.distinct u j
  rw [slot] at inj
  change Injective f at inj
  have line := tripleKernel valid u j (by simp [slot,Slot.short]) 1
  rw [slot] at line
  have inK := (cycles_spec _ _).mpr line
  have h := mem_dual.mp (show w ∈ dual (cycles (S.display u)) from hw) _ inK
  have sum : ∑ i, w (f i) = 0 := by
    rw [← h]
    refine Fintype.sum_of_injective f inj _ _ ?_ ?_
    · intro a ha
      simp [Slot.uses,Set.indicator_of_notMem ha]
    intro i
    simp [Slot.uses]
  rw [Fin.sum_univ_three] at sum
  exact (by decide : ∀ a b c : Bin, a + b + c = 0 → c = a + b)
    (w (f 0)) (w (f 1)) (w (f 2)) sum

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Function
open Binary Replication
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin)

private theorem scatter_dot {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (x : I → Bin) (y : J → Bin) :
    y ⬝ᵥ Grid.Faces.scatter f x = read Bin f y ⬝ᵥ x := by
  rw [Grid.Faces.dot, dotProduct_comm (read Bin f y)]
  rfl

private theorem dual_read {I J : Type} [Fintype I] [Fintype J] (f : I → J) (inj : Injective f)
    (U T : Submodule Bin (J → Bin)) (td : dual T = T ⊓ LinearMap.ker (read Bin f)) :
    dual (copies (U ⊓ T) f) = copies (dual U ⊓ T) f := by
  classical
  have lift (x : I → Bin) : Grid.Faces.scatter f x ∈ T := by
    rw [← dual_dual T]
    refine mem_dual.mpr fun y hy ↦ ?_
    rw [td] at hy
    rw [scatter_dot, LinearMap.mem_ker.mp hy.2, zero_dotProduct]
  have retr (x : I → Bin) : read Bin f (Grid.Faces.scatter f x) = x :=
    funext fun i ↦ Grid.Faces.at_image inj x i
  apply le_antisymm
  · intro x hx
    have mem : Grid.Faces.scatter f x ∈ dual (U ⊓ T) := mem_dual.mpr fun y hy ↦ by
      rw [scatter_dot]
      exact mem_dual.mp hx _ ⟨y,hy,rfl⟩
    rw [dual_inf] at mem
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp mem
    rw [td] at hb
    have he : a = Grid.Faces.scatter f x - b := eq_sub_iff_add_eq.mpr eq
    refine ⟨a,⟨ha,?_⟩,?_⟩
    · rw [he]
      exact T.sub_mem (lift _) hb.1
    rw [he,map_sub,retr,LinearMap.mem_ker.mp hb.2,sub_zero]
  rintro _ ⟨y,⟨hy,ht⟩,rfl⟩
  have mem : Grid.Faces.scatter f (read Bin f y) - y ∈ dual T := by
    rw [td]
    exact ⟨T.sub_mem (lift _) ht,LinearMap.mem_ker.mpr (by rw [map_sub,retr,sub_self])⟩
  apply mem_dual.mpr
  rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩
  have h := mem_dual.mp mem w hw'
  rw [dotProduct_sub,scatter_dot,mem_dual.mp hy _ hw,sub_zero] at h
  exact h

theorem dual_bags {n b k : ℕ} (S : SignedTree n b k) (p : Bool) :
    dual (allBags S p) = allBags S (!p) := by
  classical
  have d (u) : bag S (!p) u = dual (bag S p u) := by cases p <;> simp [bag]
  ext x
  rw [mem_bags]
  constructor
  · intro h u
    rw [d]
    refine mem_dual.mpr fun z hz ↦ ?_
    let f := fun i : Fin (S.cols u) ↦ (⟨u,i⟩ : Site S)
    have inj : Injective f := by intro i j e; simpa [f] using e
    have lifted : Grid.Faces.scatter f z ∈ allBags S p := by
      rw [mem_bags]
      intro v
      by_cases e : u = v
      · subst v
        have eq : atNode S u (Grid.Faces.scatter f z) = z :=
          funext fun i ↦ Grid.Faces.at_image inj z i
        rw [eq]
        exact hz
      have zero : atNode S v (Grid.Faces.scatter f z) = 0 := by
        funext i
        exact Grid.Faces.off_image (f := f) (j := (⟨v,i⟩ : Site S))
          (fun j h ↦ e (congrArg Sigma.fst h)) z
      rw [zero]
      exact Submodule.zero_mem _
    have eq := mem_dual.mp h _ lifted
    rw [dotProduct_comm,scatter_dot,dotProduct_comm] at eq
    exact eq
  intro h
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [dotProduct,Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hx := h u
  rw [d] at hx
  exact mem_dual.mp hx _ ((mem_bags.mp hy) u)

theorem projectDualOf (td : (
    open Module in
    open DisplayTree in
    open PortChart (Bin Triple) in
    open scoped Classical in
    ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement),
      dual (tied S univ) = tied S univ ⊓ LinearMap.ker (Replication.read Bin (location h)))) :
    open Module in
    open DisplayTree in
    open PortChart (Bin Triple) in
    open scoped Classical in
    ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement) (p : Bool),
      dual (copies (joined S p) (location h)) = copies (joined S (!p)) (location h) := by
  intro n b k S h p
  unfold joined lanes
  rw [dual_read (location h) (location_injective h) _ _ (td h),dual_bags]

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {J : Finset (Fin k)}

private theorem pairedCopies (tri : (
    open Matrix Module Function in
    open PortChart (Bin Triple) in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid →
      ∀ (u : Fin b) (j : Fin k) (f : Fin 3 → Fin (S.cols u)),
        S.slot u j = .triple f → ∀ w ∈ bag S false u, PortChart.even (w ∘ f))) (v : S.Valid) (j : Fin k)
    (reg : Regular (lanes S false J)) :
    ∃ W : Submodule Bin (Site S ⊕ Site S → Bin), Regular W ∧
      ∀ x, x ∈ W ↔ x ∈ directSum (lanes S false J) (lanes S false J) ∧
        endWord S (S.tree.parent j) j (x ∘ Sum.inl) =
          endWord S (S.tree.child j) j (x ∘ Sum.inr) := by
  have ev (u : Fin b) (f : Fin 3 → Fin (S.cols u)) (e : S.slot u j = .triple f)
      (x : Words S) (hx : x ∈ lanes S false J) :
      PortChart.even (x ∘ (fun i ↦ (⟨u,f i⟩ : Site S))) :=
    tri v u j f e _ ((mem_lanes.mp hx).1 u)
  have ar := v.paired j
  cases hp : S.slot (S.tree.parent j) j <;>
    cases hc : S.slot (S.tree.child j) j <;>
    simp [hp,hc,Signed.arity] at ar
  · refine ⟨_,reg.directSum reg,fun x ↦ ?_⟩
    simp only [endWord,LinearMap.comp_apply,hp,hc]
    exact (and_iff_left rfl).symm
  · rename_i i l
    refine ⟨_,reg.matching_edge reg ⟨S.tree.parent j,i⟩ ⟨S.tree.child j,l⟩,fun x ↦ ?_⟩
    rw [mem_matching]
    simp only [endWord,LinearMap.comp_apply,hp,hc]
    refine and_congr_right fun _ ↦ ⟨fun he ↦ ?_,fun he _ ↦ congrFun he 0⟩
    funext r
    fin_cases r
    · exact he ()
    · rfl
    · rfl
  rename_i f g
  refine ⟨_,PortChart.join _ _ _ _ reg reg (ev _ f hp) (ev _ g hc),fun x ↦ ?_⟩
  rw [mem_matching]
  simp only [endWord,LinearMap.comp_apply,hp,hc]
  exact and_congr_right fun _ ↦ funext_iff.symm

theorem extendOf (tri : (
    open Matrix Module Function in
    open PortChart (Bin Triple) in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid →
      ∀ (u : Fin b) (j : Fin k) (f : Fin 3 → Fin (S.cols u)),
        S.slot u j = .triple f → ∀ w ∈ bag S false u, PortChart.even (w ∘ f))) :
    open Matrix Module Function in
    open PortChart (Bin Triple) in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {J : Finset (Fin k)} (j : Fin k),
      S.Valid → j ∉ J → Regular (lanes S false J) → Regular (lanes S false (insert j J)) := by
  intro n b k S J j valid fresh reg
  obtain ⟨W,regW,spec⟩ := pairedCopies tri valid j reg
  let f (s : Site S) : Site S ⊕ Site S :=
    if s.1 ∈ S.tree.branch j then .inr s else .inl s
  have node (x : Site S ⊕ Site S → Bin) (u : Fin b) :
      atNode S u (read Bin f x) =
        atNode S u (if u ∈ S.tree.branch j then x ∘ Sum.inr else x ∘ Sum.inl) := by
    funext i
    by_cases e : u ∈ S.tree.branch j <;> simp [atNode,f,e]
  have eq : copies W f = lanes S false (insert j J) := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨pair,edge⟩ := (spec x).mp hx
      obtain ⟨left,right⟩ := mem_directSum.mp pair
      rw [mem_lanes] at left right ⊢
      constructor
      · intro u
        rw [node]
        split
        · exact right.1 u
        exact left.1 u
      intro l hl
      simp only [endWord,LinearMap.comp_apply,node]
      rcases mem_insert.mp hl with rfl|hl
      · rw [ite_eq_right (S.tree.outside _),ite_eq_left (S.tree.inside _)]
        exact edge
      have ne : j ≠ l := fun e ↦ fresh (e.symm ▸ hl)
      simp only [S.tree.cut j l ne]
      split
      · exact right.2 l hl
      exact left.2 l hl
    intro y hy
    obtain ⟨bags,ties⟩ := mem_lanes.mp hy
    have old : y ∈ lanes S false J :=
      mem_lanes.mpr ⟨bags,fun l hl ↦ ties l (mem_insert_of_mem hl)⟩
    refine ⟨Sum.elim y y,(spec _).mpr ⟨mem_directSum.mpr ⟨old,old⟩,
      ties j (mem_insert_self _ _)⟩,?_⟩
    funext s
    rw [read_apply]
    unfold f
    split <;> rfl
  exact eq ▸ Replication.regular f regW

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Linear functionals and quotients of a binary triangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

def select (a : Fin 3 → Option (Fin 3)) (t : Triple) : Triple :=
  fun i ↦ ((a i).map t).getD 0

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Binary PortChart
open scoped Classical

private theorem bit_cases (x : Bin) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private theorem test (y : Triple) :
    (∀ v, even v → y ⬝ᵥ v = 0) ∨ ∃ i, ∀ v, even v → y ⬝ᵥ v = v i := by
  have form (v : Triple) (hv : even v) :
      y ⬝ᵥ v = (y 0 + y 2) * v 0 + (y 1 + y 2) * v 1 := by
    simp [dotProduct,Fin.sum_univ_succ,show v 2 = v 0 + v 1 from hv]
    ring
  rcases bit_cases (y 0 + y 2) with a|a <;> rcases bit_cases (y 1 + y 2) with b|b
  · exact .inl fun v hv ↦ by simp [form v hv,a,b]
  · exact .inr ⟨1,fun v hv ↦ by simp [form v hv,a,b]⟩
  · exact .inr ⟨0,fun v hv ↦ by simp [form v hv,a,b]⟩
  exact .inr ⟨2,fun v hv ↦ by simpa [form v hv,a,b] using
    (show v 2 = v 0 + v 1 from hv).symm⟩

theorem pin :
    open Finset Matrix Module Function in
    open Replication DisplayTree in
    open GroupConstrainedIP Assembly StarRefinement Packing in
    open PortChart (Bin Triple) in
    ∀ (U : Submodule Bin Triple), (∀ v ∈ U, PortChart.even v) →
      ∀ t, PortChart.even t → (∀ i, (∀ v ∈ U, v i = 0) → t i = 0) → t ∈ U := by
  intro U evenU t ht support
  rw [← dual_dual U]
  apply mem_dual.mpr
  intro y hy
  rcases test y with zero|⟨i,h⟩
  · exact zero t ht
  rw [h t ht]
  apply support i
  intro v hv
  rw [← h v (evenU v hv),dotProduct_comm]
  exact mem_dual.mp hy _ hv

private theorem two_zero {v : Triple} (hv : even v) {i j : Fin 3}
    (hi : v i = 0) (hj : v j = 0) (ne : i ≠ j) : v = 0 := by
  change v 2 = v 0 + v 1 at hv
  have both : v 0 = 0 ∧ v 1 = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all
  funext k
  fin_cases k <;> simp [hv,both]

theorem shrink :
    open Finset Matrix Module Function in
    open Replication DisplayTree in
    open GroupConstrainedIP Assembly StarRefinement Packing in
    open PortChart (Bin Triple) in
    ∀ (U : Submodule Bin Triple), (∀ v ∈ U, PortChart.even v) →
      ∃ a : Fin 3 → Option (Fin 3), ∀ t, PortChart.even t →
        PortChart.even (select a t) ∧ (select a t = 0 ↔ t ∈ U) := by
  intro U evenU
  by_cases zero : ∀ v ∈ U, v = 0
  · refine ⟨some,fun t ht ↦ ⟨ht,?_⟩⟩
    exact ⟨fun h ↦ (show t = 0 from h).symm ▸ U.zero_mem,zero t⟩
  push Not at zero
  obtain ⟨v,hv,nz⟩ := zero
  by_cases dead : ∃ i, ∀ w ∈ U, w i = 0
  · obtain ⟨i,hi⟩ := dead
    refine ⟨![some i,none,some i],fun t ht ↦ ⟨?_,?_⟩⟩
    · simp [PortChart.even,select]
    have iff' : t ∈ U ↔ t i = 0 := by
      refine ⟨hi t,fun z ↦ pin U evenU t ht ?_⟩
      intro j hj
      by_cases e : i = j
      · exact e ▸ z
      exact (nz (two_zero (evenU _ hv) (hi _ hv) (hj _ hv) e)).elim
    rw [iff']
    constructor
    · exact fun h ↦ congrFun h 0
    intro z
    funext j
    fin_cases j <;> simp [select,z]
  refine ⟨fun _ ↦ none,fun t ht ↦ ⟨?_,?_⟩⟩
  · simp [PortChart.even,select]
  refine ⟨fun _ ↦ pin U evenU t ht fun i h ↦ (dead ⟨i,h⟩).elim,?_⟩
  exact fun _ ↦ rfl

theorem reading :
    open Finset Matrix Module Function in
    open Replication DisplayTree in
    open GroupConstrainedIP Assembly StarRefinement Packing in
    open PortChart (Bin Triple) in
    ∀ {E : Type} [AddCommGroup E] [Module Bin E] (g : E →ₗ[Bin] Triple)
      (f : E →ₗ[Bin] Bin), (∀ x, PortChart.even (g x)) →
      (∀ x, g x = 0 → f x = 0) →
      (∀ x, f x = 0) ∨ ∃ i, ∀ x, f x = g x i := by
  intro E _ _ g f evenG vanish
  by_cases zero : ∀ x, f x = 0
  · exact .inl zero
  push Not at zero
  obtain ⟨x,nz⟩ := zero
  let U := (LinearMap.ker f).map g
  have off : g x ∉ U := by
    rintro ⟨y,hy,h⟩
    have eq := vanish (x-y) (by rw [map_sub,h,sub_self])
    rw [map_sub,LinearMap.mem_ker.mp hy,sub_zero] at eq
    exact nz eq
  have evenU : ∀ v ∈ U, even v := by
    rintro _ ⟨y,_,rfl⟩
    exact evenG y
  have hit := mt (pin U evenU _ (evenG x)) off
  push Not at hit
  obtain ⟨i,ker,active⟩ := hit
  have kill (y) (hy : f y = 0) : g y i = 0 :=
    ker _ ⟨y,LinearMap.mem_ker.mpr hy,rfl⟩
  refine .inr ⟨i,fun y ↦ ?_⟩
  rcases bit_cases (f y) with hy|hy
  · exact hy.trans (kill y hy).symm
  have hx := (bit_cases _).resolve_left nz
  have eq := kill (y-x) (by rw [map_sub,hx,hy,sub_self])
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at eq
  rw [eq,hy,(bit_cases _).resolve_left active]

end GroupOptimization.DeltaModularIP.Shared.Fabric

/-! # Independent regular bags

Allow nodes one at a time. At each step the new node reads its own
summand and all other nodes keep reading the old one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Binary Replication GroupConstrainedIP Assembly Packing
open PortChart (Bin)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {p : Bool}

private noncomputable def activeBags (S : SignedTree n b k) (p : Bool) (A : Finset (Fin b)) :=
  ⨅ v, (if v ∈ A then bag S p v else ⊥).comap (atNode S v)

private theorem mem_active {A : Finset (Fin b)} {x : Words S} :
    x ∈ activeBags S p A ↔ ∀ v, atNode S v x ∈ (if v ∈ A then bag S p v else ⊥) := by
  simp only [activeBags, Submodule.mem_iInf, Submodule.mem_comap]

private theorem addNode (A : Finset (Fin b)) (u : Fin b)
    (old : Regular (activeBags S p A)) (node : Regular (bag S p u)) :
    Regular (activeBags S p (insert u A)) := by
  let pick : Site S → Site S ⊕ Fin (S.cols u) :=
    fun s ↦ if h : s.1 = u then .inr (h ▸ s.2) else .inl s
  have here (w : Site S ⊕ Fin (S.cols u) → Bin) :
      atNode S u (Replication.read Bin pick w) = w ∘ Sum.inr := by
    funext i
    simp [atNode,pick]
  have away (w : Site S ⊕ Fin (S.cols u) → Bin) (v : Fin b) (ne : v ≠ u) :
      atNode S v (Replication.read Bin pick w) = atNode S v (w ∘ Sum.inl) := by
    funext i
    simp [atNode,pick,ne]
  suffices activeBags S p (insert u A) =
      copies (directSum (activeBags S p A) (bag S p u)) pick by
    rw [this]
    exact Replication.regular pick (old.directSum node)
  ext x
  rw [mem_active, mem_copies]
  constructor
  · intro hx
    let y : Words S := fun s ↦ if s.1 = u then 0 else x s
    have hy : y ∈ activeBags S p A := by
      apply mem_active.mpr
      intro v
      by_cases ne : v = u
      · have zero : atNode S v y = 0 := by funext i; simp [atNode,y,ne]
        rw [zero]
        exact Submodule.zero_mem _
      have same : atNode S v y = atNode S v x := by funext i; simp [atNode,y,ne]
      rw [same]
      simpa [ne] using hx v
    have hu : atNode S u x ∈ bag S p u := by simpa using hx u
    let w := Sum.elim y (atNode S u x)
    refine ⟨w, mem_directSum.mpr ⟨hy,hu⟩, ?_⟩
    funext ⟨v,i⟩
    by_cases ne : v = u
    · subst v
      exact congrFun (here w) i
    exact (congrFun (away w v ne) i).trans (by simp [atNode,w,y,ne])
  rintro ⟨w,hw,rfl⟩ v
  obtain ⟨left,right⟩ := mem_directSum.mp hw
  by_cases ne : v = u
  · subst v
    simpa only [here, mem_insert_self, ↓reduceIte] using right
  rw [away w v ne]
  simpa [ne] using mem_active.mp left v

theorem independent :
    open Matrix Module Function in
    open DisplayTree in
    open StarRefinement in
    open PortChart (Bin Triple) in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {p : Bool},
      (∀ u, Regular (bag S p u)) → Regular (allBags S p) := by
  intro n b k S p reg
  have step (A : Finset (Fin b)) : Regular (activeBags S p A) := by
    induction A using Finset.induction_on with
    | empty =>
      have zero : activeBags S p ∅ = ⊥ := by
        apply le_bot_iff.mp
        intro x hx
        rw [Submodule.mem_bot]
        funext ⟨v,i⟩
        have hv : atNode S v x = 0 := by simpa using mem_active.mp hx v
        exact congrFun hv i
      rw [zero]
      exact regular_bot
    | @insert u A _ ih => exact addNode A u ih (reg u)
  have full : activeBags S p univ = allBags S p := by
    ext x
    simp [mem_active,mem_bags]
  exact full ▸ step univ

end GroupOptimization.DeltaModularIP.Shared.Fabric

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Binary Replication
open PortChart (Bin Triple)

variable {E : Type}

private def shorten (a : Fin 3 → Option (Fin 3)) :
    (E ⊕ Fin 3 → Bin) →ₗ[Bin] (E ⊕ Fin 3 → Bin) where
  toFun x := Sum.elim (x ∘ Sum.inl) (select a (x ∘ Sum.inr))
  map_add' x y := by
    funext i
    cases i with
    | inl => rfl
    | inr j => cases h : a j <;> simp [select,h]
  map_smul' c x := by
    funext i
    cases i with
    | inl => rfl
    | inr j => cases h : a j <;> simp [select,h]

private theorem shorten_regular [Fintype E] {W : PortChart.Space (E ⊕ Fin 3)}
    (h : Regular W) (a : Fin 3 → Option (Fin 3)) : Regular (W.map (shorten a)) := by
  apply Device.copyBits _ _ h
  rintro (i|j)
  · exact .inr ⟨.inl i,fun _ _ ↦ rfl⟩
  cases e : a j with
  | none => exact .inl (fun _ _ ↦ by simp [shorten,select,e])
  | some l => exact .inr ⟨.inr l,fun _ _ ↦ by simp [shorten,select,e]⟩

theorem punctureOf (small : (
    open Finset Matrix Module Function in
    open DisplayTree in
    open GroupConstrainedIP Assembly StarRefinement Packing in
    open scoped Classical in
    ∀ (U : Submodule Bin Triple), (∀ v ∈ U, PortChart.even v) →
      ∃ a : Fin 3 → Option (Fin 3), ∀ t, PortChart.even t →
        PortChart.even (select a t) ∧ (select a t = 0 ↔ t ∈ U))) :
    open Finset Matrix Module Function in
    open DisplayTree in
    open GroupConstrainedIP Assembly StarRefinement Packing in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U V : PortChart.Space E) (W : PortChart.Space (E ⊕ Fin 3)),
      U ≤ V → Regular W → (∀ w ∈ W, PortChart.even (w ∘ Sum.inr)) →
      (∀ z, z ∈ V ↔ ∃ t : Triple, Sum.elim z t ∈ W) →
      (∀ z, Sum.elim z (0 : Triple) ∈ W → z ∈ U) →
        PortChart.tagged U V := by
  intro E _ U V W sub reg even proj fiber
  let T := (W ⊓ U.comap (read Bin Sum.inl)).map (read Bin Sum.inr)
  have ev : ∀ t ∈ T, PortChart.even t := by
    rintro _ ⟨w,⟨hw,_⟩,rfl⟩
    exact even w hw
  obtain ⟨a,ha⟩ := small T ev
  refine ⟨W.map (shorten a),shorten_regular reg a,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (ha _ (even _ hw)).1
  · intro z
    rw [proj]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨select a t,Sum.elim z t,ht,rfl⟩
    rintro ⟨t,w,hw,eq⟩
    refine ⟨w ∘ Sum.inr,?_⟩
    have same : Sum.elim z (w ∘ Sum.inr) = w := by
      funext i
      cases i with
      | inl j => exact (congrFun eq (.inl j)).symm
      | inr => rfl
    rwa [same]
  intro z
  constructor
  · intro hz
    obtain ⟨t,ht⟩ := (proj z).mp (sub hz)
    have ht' : t ∈ T := ⟨Sum.elim z t,⟨ht,hz⟩,rfl⟩
    refine ⟨Sum.elim z t,ht,?_⟩
    change Sum.elim z (select a t) = _
    rw [((ha _ (ev _ ht')).2).mpr ht']
  rintro ⟨w,hw,eq⟩
  have zero : select a (w ∘ Sum.inr) = 0 := funext fun i ↦ congrFun eq (.inr i)
  obtain ⟨y,⟨hy,hyU⟩,same⟩ := (ha _ (even _ hw)).2.mp zero
  have diff : Sum.elim (z - y ∘ Sum.inl) (0 : Triple) = w - y := by
    funext i
    cases i with
    | inl j => exact congrArg (fun v ↦ v - y (.inl j)) (congrFun eq (.inl j)).symm
    | inr j => exact (sub_eq_zero.mpr (congrFun same j).symm).symm
  have hz := fiber _ (diff.symm ▸ W.sub_mem hw hy)
  exact (sub_add_cancel z (y ∘ Sum.inl)) ▸ U.add_mem hz hyU

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Matching the two orientations to the original matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

theorem kernel_projection (S : SignedTree n b k) (h : S.Placement) (x : Fin n → Bin) :
    x ∈ copies (joined S true) (location h) ↔ BinaryProjection S x := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨node,eq⟩ := mem_joined.mp hw
    refine ⟨fun j ↦ endWord S (S.tree.parent j) j w,fun u ↦
      ⟨atNode S u w,(cycles_spec ..).mp (node u),?_,?_⟩⟩
    · intro a i ha
      exact congrArg w (location_eq h ha).symm
    intro j inc
    rcases inc with rfl|rfl
    · rfl
    exact (eq j).symm
  rintro ⟨t,ok⟩
  choose y mem pos trace using ok
  refine ⟨fun i ↦ y i.1 i.2,mem_joined.mpr ⟨fun u ↦ (cycles_spec ..).mpr (mem u),?_⟩,?_⟩
  · exact fun j ↦ (trace _ j (.inl rfl)).trans (trace _ j (.inr rfl)).symm
  exact funext fun a ↦ pos _ a _ ((h.inverse ..).mp (name_location h a))

theorem modelWordsOf (proj : (
    ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement) (p : Bool),
      dual (copies (joined S p) (location h)) = copies (joined S (!p)) (location h))) :
    ∀ {n b k r : ℕ} {S : SignedTree n b k} {A : Matrix (Fin r) (Fin n) ℤ}, Model A S →
      shows S true (dual (Binary.rowSpace A)) ∧ shows S false (Binary.rowSpace A) := by
  intro n b k r S A model
  have rep : shows S true (dual (Binary.rowSpace A)) := by
    intro h
    ext x
    rw [kernel_projection,model.2.2,Triangular.cycle_iff]
  refine ⟨rep,fun h ↦ ?_⟩
  exact (proj h true).symm.trans ((congrArg dual (rep h)).trans (dual_dual _))

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Retaining every virtual column while joining the tree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

theorem projectDual :
    ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement) (p : Bool),
      dual (copies (joined S p) (location h)) = copies (joined S (!p)) (location h) := projectDualOf tiedDual

theorem modelWords :
    ∀ {n b k r : ℕ} {S : SignedTree n b k} {A : Matrix (Fin r) (Fin n) ℤ}, Model A S →
      shows S true (dual (Binary.rowSpace A)) ∧ shows S false (Binary.rowSpace A) := modelWordsOf projectDual

theorem extend :
    ∀ {n b k : ℕ} {S : SignedTree n b k} {J : Finset (Fin k)} (j : Fin k),
      S.Valid → j ∉ J → Regular (lanes S false J) → Regular (lanes S false (insert j J)) := extendOf triangle

theorem forest :
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid →
      ∀ J : Finset (Fin k), Regular (lanes S false J) := by
  intro n b k S valid J
  induction J using Finset.induction_on with
  | empty =>
    have eq : lanes S false ∅ = allBags S false := by
      ext w
      simp [mem_lanes,mem_bags]
    rw [eq]
    exact independent (localRegular valid false)
  | @insert j J fresh ih => exact extend j valid fresh ih

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Reading each three-position marker in either orientation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

/-- The row side reads an even triple directly. On the kernel side the
three pairwise sums are insensitive to a simultaneous toggle. -/
def sensor {e : ℕ} (s : Slot e) (p : Bool) : (Fin e → Bin) →ₗ[Bin] Triple :=
  match s with
  | .empty => 0
  | .single i => LinearMap.pi fun j ↦ if j = 2 then 0 else LinearMap.proj i
  | .triple f => if p then Mark.differences.comp (raw (.triple f)) else raw (.triple f)

def port (S : SignedTree n b k) (p : Bool) (u : Fin b) (j : Fin k) :=
  (sensor (S.slot u j) p).comp (atNode S u)

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Restrictions imposed on the central bag by the other nodes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def dead (S : SignedTree n b k) (p : Bool) (u : Fin b) (j : Fin k) (i : Fin 3) :=
  ∀ x ∈ joined S p, port S p u j x i = 0

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # Graph readings at the central node -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def edge {V : Type} (f : (V → Bin) → Bin) : Prop :=
  ∃ a z, ∀ x, f x = x z - x a

structure Network (S : SignedTree n b k) (p : Bool) (u : Fin b)
    (V : Type) [Fintype V] [Nonempty V] (g : (V → Bin) → Local S u) : Prop where
  covers : ∀ y, y ∈ bag S p u ↔ ∃ x, g x = y
  entry : ∀ a, edge fun x ↦ g x a
  port : ∀ j i, edge fun x ↦ sensor (S.slot u j) p (g x) i

def network (S : SignedTree n b k) (p : Bool) (u : Fin b) :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (g : (V → Bin) → Local S u), Network S p u V g

def low (S : SignedTree n b k) (u : Fin b) := finrank Bin (bag S false u) ≤ 5

def visible (S : SignedTree n b k) (p : Bool) (u : Fin b) :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (g : (V → Bin) → Local S u),
    (∀ y, (∃ w ∈ joined S p, atNode S u w = y) ↔ ∃ x, g x = y) ∧
    (∀ a, edge fun x ↦ g x a) ∧
    ∀ j i, edge fun x ↦ sensor (S.slot u j) p (g x) i

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {u : Fin b} {j : Fin k} {x : Words S}

private theorem flat_sensor (s : Slot e) (p : Bool) (y : Fin e → Bin)
    (hz : sensor s p y = 0) :
    (∀ i, marker y s i = marker y s 2) ∧ (p = false → marker y s = 0) := by
  cases s with
  | empty => exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  | single i =>
    have zero : y i = 0 := congrFun hz 0
    have z : marker y (.single i) = 0 := by
      funext l
      fin_cases l <;> simp [marker,zero]
    rw [z]
    exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  | triple f =>
    cases p with
    | false =>
      have z : marker y (.triple f) = 0 := hz
      rw [z]
      exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
    | true =>
      refine ⟨?_,by simp⟩
      have a : y (f 0) + y (f 2) = 0 := congrFun hz 1
      have b : y (f 1) + y (f 2) = 0 := congrFun hz 2
      have same : ∀ a b : Bin, a + b = 0 → a = b := by decide
      intro i
      fin_cases i
      · exact same _ _ a
      · exact same _ _ b
      rfl

private theorem row_restrict (v : S.Valid) (own : Owns S home)
    (hx : x ∈ joined S false) (hz : endWord S (S.tree.parent j) j x = 0) :
    (↑(branch S home j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∈
      copies (joined S false) (location v.toPlacement) := by
  obtain ⟨bags,matchAll⟩ := mem_joined.mp hx
  let y : Words S := fun a ↦ if a.1 ∈ S.tree.branch j then x a else 0
  have node (w : Fin b) : atNode S w y =
      if w ∈ S.tree.branch j then atNode S w x else 0 := by
    split
    · next h => exact funext fun _ ↦ ite_eq_left h
    · next h => exact funext fun _ ↦ ite_eq_right h
  refine ⟨y,mem_joined.mpr ⟨?_,?_⟩,?_⟩
  · intro w
    rw [node]
    split
    · exact bags w
    exact (bag S false w).zero_mem
  · intro l
    have endval (w : Fin b) : endWord S w l y =
        if w ∈ S.tree.branch j then endWord S w l x else 0 := by
      simp only [endWord,LinearMap.comp_apply,node]
      split <;> simp
    rw [endval,endval,← matchAll l]
    by_cases eq : j = l
    · subst l
      simp [hz]
    simp only [S.tree.cut j l eq]
  funext a
  simp [read_apply,y,Set.indicator,branch,home_location v.toPlacement own]

theorem separate :
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}
      {p : Bool} {W : Space n} (v : S.Valid), Owns S home → S.incident u j → shows S p W →
      ∀ x ∈ joined S p, port S p u j x = 0 →
        (↑(shore S home u j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∈ W := by
  intro n b k S home u j p W v own inc shown x hx hz
  have z : sensor (S.slot u j) p (atNode S u x) = 0 := hz
  have fact := flat_sensor _ _ _ z
  have agree : endWord S (S.tree.parent j) j x = marker (atNode S u x) (S.slot u j) := by
    rcases inc with rfl|rfl
    · rfl
    exact (mem_joined.mp hx).2 j
  let w := x ∘ location v.toPlacement
  have kept : (↑(branch S home j) : Set (Fin n)).indicator w ∈ W := by
    rw [← shown v.toPlacement]
    cases p with
    | false => exact row_restrict v own hx (agree.trans (fact.2 rfl))
    | true =>
      rw [kernel_projection]
      have words := mem_joined.mp hx
      have tr : Traces S w (fun l ↦ endWord S (S.tree.parent l) l x) := by
        intro a
        refine ⟨atNode S a x,(cycles_spec ..).mp (words.1 a),?_,?_⟩
        · intro m i hi
          exact congrArg x (location_eq v.toPlacement hi).symm
        intro l hl
        rcases hl with rfl|rfl
        · rfl
        exact (words.2 l).symm
      exact tr.restrict v own j (fun i ↦ by rw [agree]; exact fact.1 i)
  rcases inc with rfl|rfl
  · rwa [shore_parent]
  rw [shore_child,coe_compl]
  have all : w ∈ W := by
    rw [← shown v.toPlacement]
    exact ⟨x,hx,rfl⟩
  let X : Set (Fin n) := ↑(branch S home j)
  have eq : Xᶜ.indicator w = w - X.indicator w := by
    funext a
    by_cases h : a ∈ X <;> simp [h]
  exact eq.symm ▸ W.sub_mem all kept

end GroupOptimization.DeltaModularIP.Shared.Fabric

/-! # Extending one kernel word across the tree -/

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Function
open GroupConstrainedIP Assembly
open PortChart (Bin)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k}

private theorem transfer {e d : ℕ} (s : Slot e) (t : Slot d)
    (size : Signed.arity s = Signed.arity t) (dist : t.distinct) (y : Fin e → Bin) :
    ∃ z : Fin d → Bin, marker z t = marker y s := by
  cases s <;> cases t <;> simp [Signed.arity] at size
  · exact ⟨0,rfl⟩
  · rename_i i _
    exact ⟨fun _ ↦ y i,rfl⟩
  rename_i f g
  change Injective g at dist
  exact ⟨Function.extend g (y ∘ f) 0,funext (dist.extend_apply (y ∘ f) 0)⟩

private theorem splice {J : Finset (Fin k)} {j : Fin k} (fresh : j ∉ J)
    {x y : Words S} (hx : x ∈ lanes S true J) (hy : y ∈ lanes S true J)
    (eq : endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j y) :
    ∃ z ∈ lanes S true (insert j J), ∀ v,
      atNode S v z = atNode S v (if v ∈ S.tree.branch j then y else x) := by
  let z : Words S := fun s ↦ if s.1 ∈ S.tree.branch j then y s else x s
  have node (v : Fin b) :
      atNode S v z = atNode S v (if v ∈ S.tree.branch j then y else x) := by
    funext i
    by_cases h : v ∈ S.tree.branch j <;> simp [atNode,z,h]
  rw [mem_lanes] at hx hy
  refine ⟨z,mem_lanes.mpr ⟨?_,?_⟩,node⟩
  · intro v
    rw [node]
    split
    · exact hy.1 v
    exact hx.1 v
  intro l hl
  simp only [endWord,LinearMap.comp_apply,node]
  rcases mem_insert.mp hl with rfl|hl
  · rw [ite_eq_right (S.tree.outside _),ite_eq_left (S.tree.inside _)]
    exact eq
  have ne : j ≠ l := fun e ↦ fresh (e.symm ▸ hl)
  simp only [S.tree.cut j l ne]
  split
  · exact hy.2 l hl
  exact hx.2 l hl

private theorem partialLift (tree : GroupConstrainedIP.BinaryTree S) (J : Finset (Fin k)) :
    ∀ u, ∀ y ∈ bag S true u, ∃ x ∈ lanes S true J, atNode S u x = y := by
  induction J using Finset.induction_on with
  | empty =>
    intro u y hy
    let x : Words S := fun s ↦ if h : s.1 = u then y (h ▸ s.2) else 0
    have here : atNode S u x = y := by funext i; simp [atNode,x]
    refine ⟨x,mem_lanes.mpr ⟨?_,by simp⟩,here⟩
    intro v
    by_cases e : v = u
    · subst v
      rwa [here]
    have zero : atNode S v x = 0 := by funext i; simp [atNode,x,e]
    rw [zero]
    exact Submodule.zero_mem _
  | @insert j J fresh ih =>
    intro u y hy
    obtain ⟨x,hx,here⟩ := ih u y hy
    -- Extend a second word anchored at the opposite endpoint of the new edge.
    have matchAt (v w : Fin b) (size : Signed.arity (S.slot v j) = Signed.arity (S.slot w j)) :
        ∃ z ∈ lanes S true J, endWord S w j z = endWord S v j x := by
      obtain ⟨a,ha⟩ := transfer _ _ size (tree.distinct w j) (atNode S v x)
      obtain ⟨c,hc,eq⟩ := tree.surjective w j a
      obtain ⟨z,hz,atw⟩ := ih w c ((cycles_spec _ _).mpr hc)
      refine ⟨z,hz,?_⟩
      rw [endWord,LinearMap.comp_apply,atw]
      exact eq.trans ha
    by_cases side : u ∈ S.tree.branch j
    · obtain ⟨z,hz,eq⟩ := matchAt _ _ (tree.paired j).symm
      obtain ⟨w,hw,nodes⟩ := splice fresh hz hx eq
      exact ⟨w,hw,by rw [nodes,ite_eq_left side,here]⟩
    obtain ⟨z,hz,eq⟩ := matchAt _ _ (tree.paired j)
    obtain ⟨w,hw,nodes⟩ := splice fresh hx hz eq.symm
    exact ⟨w,hw,by rw [nodes,ite_eq_right side,here]⟩

theorem liftCycle :
    open Matrix Module in
    open Binary Replication DisplayTree in
    open StarRefinement Packing in
    open PortChart (Bin Triple) in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, BinaryTree S → ∀ u,
      ∀ y ∈ bag S true u, ∃ x ∈ joined S true, atNode S u x = y := by
  intro n b k S tree
  exact partialLift tree univ

end GroupOptimization.DeltaModularIP.Shared.Fabric

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k v : ℕ} {S : SignedTree n b k} {u : Fin b} {p : Bool}

private theorem from_graph (G : StarRefinement.Graph v (S.cols u))
    (span : bag S p u = Subdivision.tension Bin G.tail G.head)
    (inward : p = true → ∀ j f, S.slot u j = .triple f → Signed.Inward G (Set.range f)) :
    network S p u := by
  let V := Option (Fin v)
  let g : (V → Bin) → Local S u :=
    fun x ↦ Subdivision.diff Bin G.tail G.head (x ∘ some)
  have basic (a) : edge fun x ↦ g x a :=
    ⟨some (G.tail a),some (G.head a),fun _ ↦ rfl⟩
  have loop : edge fun _ : V → Bin ↦ 0 := ⟨none,none,fun x ↦ (sub_self _).symm⟩
  refine ⟨V,inferInstance,inferInstance,g,?_,basic,?_⟩
  · intro y
    rw [span]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fun i ↦ i.elim 0 x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨x ∘ some,rfl⟩
  intro j i
  cases eq : S.slot u j with
  | empty => exact loop
  | single a =>
    fin_cases i
    · exact basic a
    · exact basic a
    exact loop
  | triple f =>
    cases p with
    | false => exact basic (f i)
    | true =>
      obtain ⟨_,c,_,toCenter,_⟩ := inward rfl j f eq
      have pair (a b : Fin 3) : edge fun x ↦ g x (f a) + g x (f b) := by
        refine ⟨some (G.tail (f a)),some (G.tail (f b)),fun x ↦ ?_⟩
        change x (some (G.head (f a))) - x (some (G.tail (f a))) +
          (x (some (G.head (f b))) - x (some (G.tail (f b)))) = _
        rw [(toCenter _ ⟨a,rfl⟩).1,(toCenter _ ⟨b,rfl⟩).1]
        exact (by decide : ∀ x y z : Bin, x - y + (x - z) = z - y) _ _ _
      fin_cases i
      · exact pair 0 1
      · exact pair 0 2
      exact pair 1 2

theorem casesOfNode :
    open Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ u,
      network S false u ∨ network S true u ∨ low S u := by
  intro n b k S valid u
  have shape := valid.shape u
  cases d : S.display u with
  | graphic v G =>
    left
    refine from_graph G ?_ (by simp)
    simp [bag,d,cycles,PathTest.incidence_tension]
  | cographic v G =>
    rw [d] at shape
    right
    left
    refine from_graph G ?_ (fun _ ↦ shape.2.2)
    simp [bag,d,cycles]
  | matrix r A =>
    rw [d] at shape
    right
    right
    have space : bag S false u = Binary.rowSpace A := by simp [bag,d,cycles]
    rw [low,space,← (tu_lift shape.1).2,Saturation.finrank_modTwo]
    exact (rank_eq_finrank_span_row (overQ A)).symm.le.trans shape.2.1

end GroupOptimization.DeltaModularIP.Shared.Fabric

/-! # The local functionals read by a central graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def observed (S : SignedTree n b k) (p : Bool) (u : Fin b)
    (f : Words S → Bin) : Prop :=
  (∀ x ∈ joined S p, f x = 0) ∨
  (∃ a, ∀ x ∈ joined S p, f x = atNode S u x a) ∨
  ∃ j i, ∀ x ∈ joined S p, f x = port S p u j x i

def captures (L : Rational n) (S : SignedTree n b k) (p : Bool)
    (u : Fin b) (h : S.Placement) (P : Shore.Family n) :=
  ∀ i (f : (Shore.Domain P i → Bin) →ₗ[Bin] Bin),
    (∀ z ∈ Saturation.modTwo (segment L (P i) true), f z = 0) →
    observed S p u (fun x ↦ f (x ∘ location h ∘ Shore.label P i))

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Binary Replication DisplayTree
open GroupConstrainedIP Assembly
open PortChart (Bin)

private theorem graphicOf {n b k : ℕ} {S : SignedTree n b k} {u : Fin b}
    {L : Rational n} {p : Bool} {P : Shore.Family n} {h : S.Placement}
    (cap : captures L S p u h P) {U : Submodule Bin (Words S)} (sub : U ≤ joined S p)
    {V : Type} [Fintype V] [Nonempty V] (g : (V → Bin) → Local S u)
    (covers : ∀ y, (∃ w ∈ U, atNode S u w = y) ↔ ∃ x, g x = y)
    (entry : ∀ a, edge fun x ↦ g x a)
    (ports : ∀ j i, edge fun x ↦ sensor (S.slot u j) p (g x) i) :
    Shore.graphic L (copies U (location h)) P := by
  let R (w : Fin n → Bin) (x : V → Bin) :=
    ∃ y ∈ U, y ∘ location h = w ∧ g x = atNode S u y
  refine ⟨V,inferInstance,R,⟨?_,?_,?_⟩⟩
  · intro w
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,eq⟩ := (covers _).mp ⟨y,hy,rfl⟩
      exact ⟨x,y,hy,rfl,eq⟩
    rintro ⟨x,y,hy,eq,_⟩
    exact ⟨y,hy,eq⟩
  · intro x
    obtain ⟨y,hy,eq⟩ := (covers _).mpr ⟨x,rfl⟩
    exact ⟨_,y,hy,rfl,eq.symm⟩
  intro i f zero
  rcases cap i f zero with kill | ⟨a,point⟩ | ⟨j,l,link⟩
  · obtain ⟨a⟩ := ‹Nonempty V›
    refine ⟨a,a,?_⟩
    rintro _ x ⟨y,hy,rfl,_⟩
    rw [sub_self]
    exact kill y (sub hy)
  · obtain ⟨v,z,diff⟩ := entry a
    refine ⟨v,z,?_⟩
    rintro _ x ⟨y,hy,rfl,eq⟩
    exact (point y (sub hy)).trans ((congrFun eq a).symm.trans (diff x))
  obtain ⟨a,z,diff⟩ := ports j l
  refine ⟨a,z,?_⟩
  rintro _ x ⟨y,hy,rfl,eq⟩
  exact (link y (sub hy)).trans ((congrFun (congrArg (sensor _ p) eq) l).symm.trans (diff x))

theorem graphic :
    open Finset Matrix Module Function in
    open StarRefinement Packing in
    open PortChart (Bin Triple) in
    open scoped Classical in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {u : Fin b} {L : Rational n}
      {p : Bool} {W : Space n} {P : Shore.Family n} {h : S.Placement},
      shows S p W → captures L S p u h P → visible S p u → Shore.graphic L W P := by
  rintro n b k S u L p W P h showW cap ⟨V,_,_,g,covers,entry,ports⟩
  rw [← showW h]
  exact graphicOf cap le_rfl g covers entry ports

theorem lowCost :
    open Finset Matrix Module Function in
    open StarRefinement Packing in
    open PortChart (Bin Triple) in
    open scoped Classical in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {u : Fin b} {L : Rational n}
      {W : Space n} {P : Shore.Family n} {h : S.Placement},
      shows S false W → captures L S false u h P → low S u →
        ∃ R, distance W R ≤ 5 ∧ Shore.graphic L R P := by
  intro n b k S u L W P h showW cap small
  let U := joined S false ⊓ LinearMap.ker (atNode S u)
  refine ⟨copies U (location h),?_,?_⟩
  · rw [← showW h, distance_comm]
    apply (distance_map_le U (joined S false) (read Bin (location h))).trans
    rw [distance_of_le (show U ≤ joined S false from inf_le_left)]
    have sub : (joined S false).map (atNode S u) ≤ bag S false u := by
      rintro _ ⟨y,hy,rfl⟩
      exact (mem_joined.mp hy).1 u
    have bound := (Submodule.finrank_mono sub).trans small
    have eq := finrank_map_add_finrank_inf_ker (joined S false) (atNode S u)
    unfold U
    omega
  refine graphicOf cap (show U ≤ joined S false from inf_le_left)
    (fun _ : Unit → Bin ↦ 0) ?_ ?_ ?_
  · intro y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨0,(LinearMap.mem_ker.mp hw.2).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨0,U.zero_mem,map_zero _⟩
  · exact fun a ↦ ⟨(),(),fun x ↦ (sub_self _).symm⟩
  exact fun j i ↦ ⟨(),(),fun x ↦ by simp⟩

end GroupOptimization.DeltaModularIP.Shared.Fabric

end
