import GeneralDeltaChallenges.Fabric
import GeneralDeltaIP.FabricBasic.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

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

theorem tiedDual : TiedDual := by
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

end GroupOptimization.GeneralDeltaIP.Fabric
