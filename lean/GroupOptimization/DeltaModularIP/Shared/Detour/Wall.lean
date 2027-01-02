import GroupOptimization.DeltaModularIP.Shared.RationalWall.Signs

/-! # Deleting the direct link after exchanging a path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

abbrev Others (e : E) := {i : E // i ≠ e}

def rest (e : E) (a : E → V) := a ∘ (Subtype.val : Others e → E)

def Bypass (a z : E → V) (e : E) := Tied (rest e a) (rest e z) Set.univ

open Tracks Wall

variable {r : ℕ} {D : Link r → ℕ} {l : Link r} {P Q : Site r}

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # Bypassing a single missing wall link -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Wall Tracks Relations

variable {r : ℕ} {l : Link r} {w : Bits (Site r)}

/-- Parity ensures that neither omitted corner lies on a vertical link. -/
private theorem verticalAt {x y : ℕ} (left : 1 ≤ x) (right : x ≤ 2*r)
    (low : 1 ≤ y) (high : y < r) (odd : (x+y)%2 = 1) :
    ∃ e : Link r, col (lo r e) = x ∧ col (hi r e) = x ∧
      row (lo r e) = y ∧ row (hi r e) = y+1 := by
  have a : Point r x y := by unfold Point; omega
  have b : Point r x (y+1) := by
    unfold Point
    split_ifs <;> omega
  obtain ⟨P,px,py⟩ := (wallPoints r).2.1 _ _ a
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ b
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r P Q).mpr (.inr ⟨px.trans qx.symm,by omega,by omega⟩)
  exact ⟨e,px,qx,py,qy⟩

/-- A horizontal segment works if the missing link does not lie on it. -/
private theorem segment (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (P Q : Site r) (level : row P = row Q)
    (avoid : row (lo r l) ≠ row P ∨ row (hi r l) ≠ row P ∨
      col (lo r l) < min (col P) (col Q) ∨ max (col P) (col Q) < col (hi r l)) :
    w P = w Q := by
  let S := {T : Site r | row T = row P ∧ min (col P) (col Q) ≤ col T ∧
    col T ≤ max (col P) (col Q)}
  refine wallLine r P Q S w level (fun _ h a b ↦ ⟨h,a,b⟩) ?_
  intro e he he'
  apply flat
  rintro rfl
  simp only [S,Set.mem_ofPred_eq] at he he'
  omega

private theorem bypassVertical (size : 10 ≤ r)
    (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (level : row (lo r l)+1 = row (hi r l)) : w (lo r l) = w (hi r l) := by
  have low := ((wallPoints r).1 (lo r l)).2.2.1
  have high := ((wallPoints r).1 (hi r l)).2.2.2.1
  obtain ⟨x,hx,ux,odd,ne⟩ : ∃ x, 1 ≤ x ∧ x ≤ 2*r ∧ (x+row (lo r l))%2 = 1 ∧
      x ≠ col (lo r l) := by
    by_cases h : row (lo r l)%2 = 0
    · by_cases c : col (lo r l) = 1
      · exact ⟨3,by omega,by omega,by omega,by omega⟩
      exact ⟨1,by omega,by omega,by omega,by omega⟩
    by_cases c : col (lo r l) = 2
    · exact ⟨4,by omega,by omega,by omega,by omega⟩
    exact ⟨2,by omega,by omega,by omega,by omega⟩
  obtain ⟨e,ex,_,ey,ey'⟩ := verticalAt (r := r) hx ux low (by omega) odd
  have other : e ≠ l := by rintro rfl; omega
  exact (segment flat _ _ ey.symm (by omega)).trans
    ((flat e other).trans (segment flat _ _ (ey'.trans level) (by omega)))

/-- The extreme vertical links between consecutive rows cover all columns
except the first or the last. At a boundary row this is the omitted corner. -/
private theorem chooseRows {x y : ℕ} (size : 10 ≤ r) (p : Point r x y)
    (q : Point r (x+1) y) :
    ∃ t, 1 ≤ t ∧ t < r ∧ (y = t ∨ y = t+1) ∧
      1+t%2 ≤ x ∧ x+1 ≤ 2*r-1+t%2 := by
  unfold Point at p q
  by_cases up : y < r ∧ 1+y%2 ≤ x ∧ x+1 ≤ 2*r-1+y%2
  · exact ⟨y,p.2.2.1,up.1,.inl rfl,up.2⟩
  refine ⟨y-1,?_⟩
  split_ifs at p q <;> omega

private theorem bypassHorizontal (size : 10 ≤ r)
    (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (next : col (lo r l)+1 = col (hi r l)) (level : row (lo r l) = row (hi r l)) :
    w (lo r l) = w (hi r l) := by
  have right := (wallPoints r).1 (hi r l)
  rw [← next,← level] at right
  obtain ⟨t,ht,ut,rows,leftCol,rightCol⟩ :=
    chooseRows size ((wallPoints r).1 (lo r l)) right
  obtain ⟨a,ax,ax',ay,ay'⟩ := verticalAt (r := r) (x := 1+t%2) (by omega) (by omega)
    ht ut (by omega)
  obtain ⟨b,bx,bx',by₁,by₂⟩ := verticalAt (r := r) (x := 2*r-1+t%2) (by omega) (by omega)
    ht ut (by omega)
  have edgeA := flat a (by rintro rfl; omega)
  have edgeB := flat b (by rintro rfl; omega)
  rcases rows with up | down
  · calc
      w (lo r l) = w (lo r a) := segment flat _ _ (by omega) (by omega)
      _ = w (hi r a) := edgeA
      _ = w (hi r b) := segment flat _ _ (by omega) (by omega)
      _ = w (lo r b) := edgeB.symm
      _ = w (hi r l) := segment flat _ _ (by omega) (by omega)
  calc
    w (lo r l) = w (hi r a) := segment flat _ _ (by omega) (by omega)
    _ = w (lo r a) := edgeA.symm
    _ = w (lo r b) := segment flat _ _ (by omega) (by omega)
    _ = w (hi r b) := edgeB
    _ = w (hi r l) := segment flat _ _ (by omega) (by omega)

theorem wallBypass :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication Subdivision BoxGrid Switch in
    ∀ (r : ℕ) (l : Link r), 10 ≤ r → Bypass (lo r) (hi r) l := by
  intro r l size w step P _ Q _
  have flat (e : Link r) (ne : e ≠ l) : w (lo r e) = w (hi r e) :=
    step ⟨e,ne⟩ (Set.mem_univ _) (Set.mem_univ _)
  have all (e : Link r) : w (lo r e) = w (hi r e) := by
    by_cases eq : e = l
    · subst e
      rcases (wallSteps r (lo r l) (hi r l)).mp ⟨l,rfl,rfl⟩ with ⟨x,y⟩ | ⟨_,y,_⟩
      · exact bypassHorizontal size flat x y
      exact bypassVertical size flat y
    exact flat e eq
  obtain ⟨a,b,c,d,_⟩ := (wallPoints r).1 P
  obtain ⟨a',b',c',d',_⟩ := (wallPoints r).1 Q
  exact Perimeter.rectTied r 1 (2*r) 1 r le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl
    w (fun e _ _ ↦ all e) P ⟨a,b,c,d⟩ Q ⟨a',b',c',d'⟩

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # A finite set of values for an observation in a two-dimensional section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def small (t : ℚ) := t = 0 ∨ t = 1 ∨ t = -1

def pinned (L : Submodule ℚ (E → ℚ)) (S : Set E) :=
  L ⊓ LinearMap.ker (restrictCoords ℚ S)

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # Rational readings with one missing edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

variable [Fintype V]

def obs (a z : E → V) (e : E) (C : I → V → ℚ) :
    (V → ℚ) →ₗ[ℚ] (Others e ⊕ I → ℚ) where
  toFun u := Sum.elim (diff ℚ (rest e a) (rest e z) u) (fun i ↦ C i ⬝ᵥ u)
  map_add' u v := by ext (i|i) <;> simp [dotProduct_add]
  map_smul' c u := by ext (i|i) <;> simp [dotProduct_smul]

def model (a z : E → V) (e : E) (C : I → V → ℚ) := LinearMap.range (obs a z e C)

def Neutral (C : I → V → ℚ) := ∀ i, ∑ v, C i v = 0

def pins (a z : E → V) (e : E) (I : Type) (t : V → Option Unit) : Set (Others e ⊕ I) :=
  Sum.inl '' {j : Others e | t (a j.val) = t (z j.val)}

def signal (t : V → Option Unit) : V → ℚ := fun v ↦ if t v = none then 0 else 1

def Thin {K : Type} [Zero K] (B : I → V → K) (S : Set V) (n : ℕ) :=
  ∀ i, {v ∈ S | B i v ≠ 0}.ncard ≤ n

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # Transferring a clique through a deletion and through rational minors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def keep (e : E) (I : Type) : Others e ⊕ I → E ⊕ I := Sum.map Subtype.val id

def moved (d p : ℕ) := 3 * ((2*Nat.log 2 d+1) * p)

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # Odd integral tests of the columns of rational readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def column {K : Type} (B : I → V → K) (v : V) : I → K := fun i ↦ B i v

def point (a z : E → V) (v : V) :=
  diff (ZMod 2) a z (Pi.single v 1)

variable [Fintype I]

def detected (C : I → V → ℚ) (v : V) :=
  ∃ (b : I → ℤ) (k : ℤ), (k : ZMod 2) ≠ 0 ∧ (∑ i, (b i : ℚ) * C i v) = k

def candidates (C : I → V → ℚ) (v : V) (y : Bits I) :=
  y ≠ 0 ∧ (∀ i, C i v = 0 → y i = 0) ∧ ((∑ i, C i v) = 0 → (∑ i, y i) = 0)

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # An odd test guarantees a nonzero reading after reduction -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Saturation Subdivision Relations
open scoped Classical

variable {I V : Type} [Fintype I] {C : I → V → ℚ} {v : V}

/-- Reduce the line through the augmented column. The first coordinate
records the integer multiplier of an integral representative. -/
private theorem multiple (test : detected C v) :
    ∃ (l : ℤ) (w : I → ℤ), (∀ i, (l : ℚ) * C i v = w i) ∧
      (fun i ↦ (w i : ZMod 2)) ≠ 0 := by
  let p : Unit ⊕ I → ℚ := Sum.elim (fun _ ↦ 1) (column C v)
  have nz : p ≠ 0 := fun h ↦ one_ne_zero (congrFun h (.inl ()))
  let L := Submodule.span ℚ {p}
  have nonzero : modTwo L ≠ ⊥ := by
    intro h
    have dim : finrank (ZMod 2) (modTwo L) = 1 := by
      rw [finrank_modTwo]
      exact finrank_span_singleton nz
    rw [h,finrank_bot] at dim
    contradiction
  obtain ⟨x,hx,live⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  obtain ⟨r,hr,rfl⟩ := mem_modTwo.mp hx
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hr
  let l := r (.inl ())
  let w := fun i ↦ r (.inr i)
  have scale : a = (l : ℚ) := (mul_one a).symm.trans (congrFun ha (.inl ()))
  have eq (i) : (l : ℚ) * C i v = (w i : ℚ) := by rw [← scale]; exact congrFun ha (.inr i)
  refine ⟨l,w,eq,?_⟩
  intro van
  obtain ⟨b,k,odd,dot⟩ := test
  have integral : l*k = ∑ i, b i * w i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,← dot,mul_sum,Int.cast_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Int.cast_mul,← eq,mul_left_comm]
  have even : (l : ZMod 2) = 0 := by
    apply (mul_eq_zero.mp (show (l : ZMod 2) * k = 0 from ?_)).resolve_right odd
    rw [← Int.cast_mul,integral,Int.cast_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [Int.cast_mul,show (w i : ZMod 2) = 0 from congrFun van i,mul_zero]
  apply live
  funext i
  rcases i with ⟨⟩|i
  · exact even
  exact congrFun van i

theorem reducePoint :
    open Binary Function Cap in
    open Replication BoxGrid Switch in
    ∀ {E V I : Type} [Fintype V] [Fintype I] (a z : E → V) (e : E) (C : I → V → ℚ)
      (v : V), detected C v →
        ∃ (c : ZMod 2) (y : Bits I), candidates C v y ∧
          Sum.elim (c • point (rest e a) (rest e z) v) y ∈ modTwo (model a z e C) := by
  intro E V I _ _ a z e C v test
  obtain ⟨l,w,eq,nz⟩ := multiple test
  refine ⟨l,fun i ↦ (w i : ZMod 2),⟨nz,?_,?_⟩,?_⟩
  · intro i zero
    have wi : w i = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [← eq,zero,mul_zero,Int.cast_zero]
    simp [wi]
  · intro zero
    have sum : ∑ i, w i = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_sum,Int.cast_zero]
      simp_rw [← eq]
      rw [← mul_sum,zero,mul_zero]
    rw [← Int.cast_sum,sum,Int.cast_zero]
  let u : V → ℤ := Pi.single v l
  let d : Others e → ℤ := fun i ↦ u (z i.val) - u (a i.val)
  refine mem_modTwo.mpr ⟨Sum.elim d w,⟨Pi.single v (l : ℚ),?_⟩,?_⟩
  · funext j
    cases j with
    | inl i =>
      change (Pi.single v (l : ℚ) : V → ℚ) (z i.val) -
        (Pi.single v (l : ℚ) : V → ℚ) (a i.val) = (d i : ℚ)
      simp [d,u,Pi.single_apply]
    | inr i =>
      change C i ⬝ᵥ Pi.single v (l : ℚ) = (w i : ℚ)
      rw [dotProduct_single,mul_comm,eq]
  funext j
  cases j with
  | inr i => rfl
  | inl i =>
    change (d i : ZMod 2) = (l : ZMod 2) *
      ((Pi.single v 1 : Bits V) (z i.val) - (Pi.single v 1 : Bits V) (a i.val))
    simp [d,u,Pi.single_apply,mul_sub]

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Extending some readings to an even binary system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

variable {U : Relations.Rel E I}

def Compatible (a z : E → V) (U : Relations.Rel E I) (S : Set V) (y : V → Bits I) :=
  ∀ v ∈ S, Sum.elim (point a z v) (y v) ∈ U

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # Extending prescribed readings and grounding at an unused vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Matrix Finset Relations Subdivision Switch
open scoped Classical

variable {E V I : Type}

private theorem section_exists (U : Relations.Rel E I) :
    ∃ L : Bits E →ₗ[ZMod 2] Bits I, ∀ x ∈ U.map (phys E I), Sum.elim x (L x) ∈ U := by
  let r := (phys E I).comp U.subtype
  obtain ⟨s,right⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,extend⟩ := s.exists_extend
  refine ⟨(marks E I).comp (U.subtype.comp q),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  let v : U := ⟨y,hy⟩
  have eq : q (r v) = s (r.rangeRestrict v) := DFunLike.congr_fun extend (r.rangeRestrict v)
  have same : r (q (r v)) = r v := by
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun right (r.rangeRestrict v))
  convert (q (r v)).property using 1
  funext j
  cases j with
  | inl e => exact congrFun same.symm e
  | inr i => rfl

variable [Fintype V]

/-- The discrepancy of the desired readings from a linear section
is a sum of vectors in the relation with zero physical part. -/
private theorem correct (a z : E → V) (U : Relations.Rel E I)
    (S : Set V) (y : V → Bits I) (ok : Compatible a z U S y) :
    ∃ B : I → Bits V, (∀ v ∈ S, column B v = y v) ∧
      ∀ w : Bits V, diff (ZMod 2) a z w ∈ U.map (phys E I) →
        Sum.elim (diff (ZMod 2) a z w) (applyRows B w) ∈ U := by
  obtain ⟨L,lift⟩ := section_exists U
  let B (i : I) (v : V) := if v ∈ S then y v i else L (point a z v) i
  have agree (v : V) (hv : v ∈ S) : column B v = y v := by
    funext i
    simp [column,B,hv]
  let delta (v : V) : Bits (E ⊕ I) := Sum.elim 0 (column B v - L (point a z v))
  have kernel (v : V) : delta v ∈ U := by
    by_cases hv : v ∈ S
    · have mem := ok v hv
      have physMem : point a z v ∈ U.map (phys E I) := ⟨_,mem,rfl⟩
      have eq : delta v = Sum.elim (point a z v) (y v) -
          Sum.elim (point a z v) (L (point a z v)) := by
        unfold delta
        rw [agree v hv]
        funext j
        cases j <;> simp
      rw [eq]
      exact U.sub_mem mem (lift _ physMem)
    have zero : delta v = 0 := by
      funext j
      cases j <;> simp [delta,column,B,hv]
    rw [zero]
    exact U.zero_mem
  refine ⟨B,agree,?_⟩
  intro w hw
  have expand : (∑ v, w v • (Pi.single v 1 : Bits V)) = w := by
    funext v
    simp [Finset.sum_apply,Pi.single_apply]
  have total : L (diff (ZMod 2) a z w) = ∑ v, w v • L (point a z v) := by
    conv => lhs; rw [← expand]
    simp only [map_sum,map_smul,point]
  have eq : Sum.elim (diff (ZMod 2) a z w) (applyRows B w) =
      Sum.elim (diff (ZMod 2) a z w) (L (diff (ZMod 2) a z w)) + ∑ v, w v • delta v := by
    funext j
    cases j with
    | inl e => simp [Finset.sum_apply,delta]
    | inr i =>
      rw [total]
      simp only [Pi.add_apply,Sum.elim_inr,Finset.sum_apply,Pi.smul_apply,delta,
        Pi.sub_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,add_sub_cancel]
      exact dotProduct_comm (B i) w
  rw [eq]
  exact U.add_mem (lift _ hw) (U.sum_mem fun v _ ↦ U.smul_mem _ (kernel v))

theorem weave :
    open Module Binary Function Cap Saturation in
    open Replication BoxGrid in
    ∀ {E V I : Type} [Fintype V] (a z : E → V) (U : Relations.Rel E I) (S : Set V)
      (y : V → Bits I) (o : V), o ∉ S → Compatible a z U S y →
        ∃ A : I → Bits V, Switch.Even A ∧ (∀ v ∈ S, column A v = y v) ∧
          ∀ w : Bits V, diff (ZMod 2) a z w ∈ U.map (phys E I) →
            Sum.elim (diff (ZMod 2) a z w) (applyRows A w) ∈ U := by
  intro E V I _ a z U S y o outside ok
  obtain ⟨B,agree,mem⟩ := correct a z U S y ok
  let A (i : I) := B i - Pi.single o (∑ v, B i v)
  refine ⟨A,?_,?_,?_⟩
  · intro i
    simp [A,Finset.sum_sub_distrib,Pi.single_apply]
  · intro v hv
    have ne : v ≠ o := by rintro rfl; contradiction
    rw [← agree v hv]
    funext i
    simp [column,A,ne]
  intro w hw
  let u : Bits V := w - fun _ ↦ w o
  have same : diff (ZMod 2) a z u = diff (ZMod 2) a z w := by
    funext i
    change (w (z i) - w o) - (w (a i) - w o) = w (z i) - w (a i)
    abel
  have rows : applyRows A w = applyRows B u := by
    funext i
    change A i ⬝ᵥ w = B i ⬝ᵥ u
    unfold A u
    rw [sub_dotProduct,single_dotProduct,dotProduct_sub]
    simp only [dotProduct,sum_mul]
  rw [rows,← same]
  exact mem u (same.symm ▸ hw)

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Constancy after deleting an unsubdivided link -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Relations BoxGrid Subdivision
open scoped Classical

/-- The indicator of a fiber tests equality in any target type. -/
theorem constant :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication Switch in
    ∀ {E V K : Type} (a z : E → V) (e : E), Bypass a z e →
      ∀ w : V → K, (∀ i, i ≠ e → w (a i) = w (z i)) → ∀ v u, w v = w u := by
  intro E V K a z e bypass w flat v u
  let bit (x : K) : ZMod 2 := if x = w u then 1 else 0
  have eq : bit (w v) = bit (w u) :=
    bypass (bit ∘ w) (fun i _ _ ↦ congrArg bit (flat i.val i.property)) v trivial u trivial
  by_contra ne
  simp [bit,ne] at eq

theorem subdivided :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication Switch in
    open Tracks Wall in
    ∀ {E V : Type} (a z : E → V) (D : E → ℕ) (l : E),
      D l = 0 → Bypass a z l → Bypass (source a D) (target z D) ⟨l,0⟩ := by
  intro E V a z D l direct bypass w flat
  have step (i : E) (ne : i ≠ l) (j : Fin (D i+1)) :
      w (source a D ⟨i,j⟩) = w (target z D ⟨i,j⟩) :=
    flat ⟨⟨i,j⟩,fun eq ↦ ne (congrArg Sigma.fst eq)⟩ trivial trivial
  have along (i : E) (ne : i ≠ l) (j : Fin (D i+1)) :
      w (Sum.inl (a i)) = w (source a D ⟨i,j⟩) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using
        ih.trans (step i ne j.castSucc)
  have ends (i : E) (ne : i ≠ l) : w (Sum.inl (a i)) = w (Sum.inl (z i)) := by
    simpa only [target,Fin.lastCases_last] using
      (along i ne (Fin.last _)).trans (step i ne _)
  have sites := constant a z l bypass (fun v ↦ w (Sum.inl v)) ends
  have same (v) : w v = w (Sum.inl (a l)) := by
    rcases v with v|⟨i,j⟩
    · exact sites _ _
    have ne : i ≠ l := by
      intro eq
      exact (Nat.not_lt_zero _) (j.isLt.trans_eq ((congrArg D eq).trans direct))
    exact (along i ne j.succ).symm.trans (sites _ _)
  exact fun v _ u _ ↦ (same v).trans (same u).symm

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Two rational differences determine the pinned observations -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Module Binary BoxGrid Subdivision

variable {E V I : Type} [Fintype V] {a z : E → V} {C : I → V → ℚ} {e : E}

private theorem neutral_zero (neutral : Neutral C) (w : V → ℚ)
    (same : ∀ u v, w u = w v) : obs a z e C w = 0 := by
  funext j
  rcases j with i|i
  · exact sub_eq_zero.mpr (same (z i.val) (a i.val))
  change C i ⬝ᵥ w = 0
  calc
    C i ⬝ᵥ w = ∑ v, C i v * w (a e) :=
      Finset.sum_congr rfl (fun v _ ↦ congrArg (C i v * ·) (same v (a e)))
    _ = 0 := by rw [← Finset.sum_mul,neutral i,zero_mul]

theorem determined :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Switch in
    ∀ {E V I : Type} [Fintype V] (a z : E → V) (e : E) (C : I → V → ℚ),
      Bypass a z e → Neutral C →
        ∀ y ∈ model a z e C, (∀ i : Others e, y (.inl i) = 0) → y = 0 := by
  rintro E V I _ a z e C bypass neutral _ ⟨w,rfl⟩ zero
  apply neutral_zero neutral w
  exact constant a z e bypass w fun i ne ↦ (sub_eq_zero.mp (zero ⟨i,ne⟩)).symm

omit [Fintype V] in
private theorem tied_same {S : Set V} (tied : Tied a z S) (w : V → ℚ)
    (flat : ∀ j, a j ∈ S → z j ∈ S → w (a j) = w (z j)) (u v : V)
    (hu : u ∈ S) (hv : v ∈ S) : w u = w v := by
  let bit (x : ℚ) : ZMod 2 := if x = w v then 1 else 0
  have eq : bit (w u) = bit (w v) :=
    tied (bit ∘ w) (fun j h k ↦ congrArg bit (flat j h k)) u hu v hv
  by_contra ne
  simp [bit,ne] at eq

theorem twoParameters :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Switch in
    ∀ {E V I : Type} [Fintype V] (a z : E → V) (e : E) (C : I → V → ℚ)
      (t : V → Option Unit), Neutral C → Star a z t →
        finrank ℚ (pinned (model a z e C) (pins a z e I t)) ≤ 2 := by
  intro E V I _ a z e C t neutral star
  obtain ⟨u,hu⟩ := star.1 none
  obtain ⟨v,hv⟩ := star.1 (some ())
  let f := obs a z e C
  let W := pinned (model a z e C) (pins a z e I t)
  let P := W.comap f
  let g := diff ℚ (fun b : Bool ↦ if b then a e else u)
    (fun b ↦ if b then z e else v)
  have sub : P ⊓ LinearMap.ker g ≤ P ⊓ LinearMap.ker f := by
    rintro w ⟨hw,zero⟩
    have vanish := LinearMap.mem_ker.mp zero
    have edge : w (z e) = w (a e) := sub_eq_zero.mp (congrFun vanish true)
    have pair : w v = w u := sub_eq_zero.mp (congrFun vanish false)
    have flat (j : E) (same : t (a j) = t (z j)) : w (a j) = w (z j) := by
      by_cases eq : j = e
      · exact eq.symm ▸ edge.symm
      let i : Others e := ⟨j,eq⟩
      have pin : Sum.inl i ∈ pins a z e I t := ⟨i,same,rfl⟩
      have h : f w ∈ W := hw
      exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h.2) ⟨_,pin⟩)).symm
    have reach (q) (x y : V) (hx : t x = q) (hy : t y = q) : w x = w y :=
      tied_same (star.2.1 q) w
        (fun j h k ↦ flat j ((show t (a j) = q from h).trans
          (show t (z j) = q from k).symm)) x y hx hy
    have fixed (x : V) : w x = w u := by
      rcases hx : t x with _|⟨⟩
      · exact reach _ x u hx hu
      exact (reach _ x v hx hv).trans pair
    exact ⟨hw,LinearMap.mem_ker.mpr
      (neutral_zero neutral w (fun x y ↦ (fixed x).trans (fixed y).symm))⟩
  have image : P.map f = W := by
    refine le_antisymm (Submodule.map_comap_le _ _) ?_
    intro y hy
    obtain ⟨w,rfl⟩ := hy.1
    exact ⟨w,hy,rfl⟩
  have cap : finrank ℚ (P.map g) ≤ 2 := by
    simpa only [finrank_pi,Fintype.card_bool] using (P.map g).finrank_le
  have left := finrank_map_add_finrank_inf_ker P f
  have right := finrank_map_add_finrank_inf_ker P g
  have ker := Submodule.finrank_mono sub
  rw [image] at left
  change finrank ℚ W ≤ 2
  omega

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Bounding row support by the number of distinct observations -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Function Switch
open scoped Classical

/-- Switch positive sites on and negative sites off in a fixed order.
Each successive change strictly increases the observation. -/
private theorem many_values {E V : Type} [Fintype V] {a z : E → V}
    {n : ℕ} (x : Fin n → V) (row : V → ℚ) (live : ∀ j, row (x j) ≠ 0)
    (move : Movable a z x (fun _ ↦ ())) :
    ∃ t : Fin (n+1) → V → Option Unit, (∀ k, Star a z (t k)) ∧
      StrictMono (fun k ↦ row ⬝ᵥ signal (t k)) := by
  obtain ⟨base,choose⟩ := move
  let b (k : Fin (n+1)) (j : Fin n) :=
    if j.val < k.val then decide (0 < row (x j)) else decide (row (x j) < 0)
  choose t star fixed pick using fun k ↦ choose (b k)
  have value (k j) : row (x j) * signal (t k) (x j) =
      if j.val < k.val then max (row (x j)) 0 else min (row (x j)) 0 := by
    rcases lt_or_gt_of_ne (live j) with neg|pos
    · by_cases h : j.val < k.val <;>
        simp [signal,pick,b,h,neg,neg.not_gt,max_eq_right neg.le,min_eq_left neg.le]
    by_cases h : j.val < k.val <;>
      simp [signal,pick,b,h,pos,pos.not_gt,max_eq_left pos.le,min_eq_right pos.le]
  refine ⟨t,star,?_⟩
  intro k l lt
  let j : Fin n := ⟨k.val,by omega⟩
  refine Finset.sum_lt_sum ?_ ⟨x j,mem_univ _,?_⟩
  · intro v _
    by_cases hit : v ∈ Set.range x
    · obtain ⟨i,rfl⟩ := hit
      rw [value,value]
      split_ifs <;> first | exact le_rfl | exact min_le_max | omega
    simp only [signal,fixed _ v hit,le_refl]
  rw [value,value,ite_eq_right (show ¬ j.val < k.val from lt_irrefl _),
    ite_eq_left (show j.val < l.val from lt)]
  rcases lt_or_gt_of_ne (live j) with neg|pos
  · exact (min_le_left _ _).trans_lt (neg.trans_le (le_max_right _ _))
  exact (min_le_right _ _).trans_lt (pos.trans_le (le_max_left _ _))

theorem thinFrom (obsBound : (
    open Matrix Module Binary Cap Saturation in
    open Relations Replication Subdivision BoxGrid in
    ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
      ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E) (C : I → V → ℚ),
      Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
        ∀ t : V → Option Unit, Star a z t → ∀ i, C i ⬝ᵥ signal t ∈ A)) :
    open Matrix Module Binary Cap Saturation in
    open Relations Replication Subdivision BoxGrid in
    ∀ d : ℕ, ∃ h n, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
      (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V),
      Bypass a z e → Neutral C → rho (model a z e C) ≤ d → Mobile a z S h → Thin C S n := by
  intro d
  obtain ⟨A,fin,bound⟩ := obsBound d
  refine ⟨A.ncard+1,A.ncard,?_⟩
  intro E V I _ _ _ a z e C S bypass neutral cap mobile i
  let T := {v ∈ S | C i v ≠ 0}
  by_contra! big
  obtain ⟨g⟩ : Nonempty (Fin A.ncard ↪ T) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact big.le
  let x := (Subtype.val : T → V) ∘ g
  have sub : Set.range x ⊆ S := by
    rintro _ ⟨j,rfl⟩
    exact (g j).property.1
  have move := mobile (R := Fin A.ncard) (J := Unit) (by simp) x (fun _ ↦ ())
    (Subtype.val_injective.comp g.injective) sub
  obtain ⟨t,star,strict⟩ := many_values x (C i) (fun j ↦ (g j).property.2) move
  have inside : Set.range (fun k ↦ C i ⬝ᵥ signal (t k)) ⊆ A := by
    rintro _ ⟨k,rfl⟩
    exact bound a z e C bypass neutral cap _ (star k) i
  have size := Set.ncard_le_ncard inside fin
  rw [Set.ncard_range_of_injective strict.injective,Nat.card_fin] at size
  omega

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Rank loss and the number of missing physical observations -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Binary Relations Subdivision Switch BoxGrid Module Finset
open scoped Classical

/-- On a tied graph a potential with zero differences is constant. Even
rows cannot detect the choice of that constant. -/
private theorem no_hidden {E V I : Type} [Fintype V] (a z : E → V)
    (A : I → Bits V) (even : Switch.Even A) (tied : Tied a z Set.univ) :
    system a z A ⊓ LinearMap.ker (phys E I) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨w,rfl⟩,hw⟩
  have zero : diff (ZMod 2) a z w = 0 := LinearMap.mem_ker.mp hw
  have const : ∃ c, ∀ v, w v = c := by
    cases isEmpty_or_nonempty V with
    | inl => exact ⟨0,fun v ↦ isEmptyElim v⟩
    | inr h =>
      obtain ⟨o⟩ := h
      exact ⟨w o,fun v ↦ tied w (fun e _ _ ↦
        (sub_eq_zero.mp (show w (z e) - w (a e) = 0 from congrFun zero e)).symm)
        v trivial o trivial⟩
  obtain ⟨c,hc⟩ := const
  rw [Submodule.mem_bot]
  funext j
  cases j with
  | inl e => exact congrFun zero e
  | inr i =>
    change A i ⬝ᵥ w = 0
    simp only [dotProduct,hc,← Finset.sum_mul,even i,zero_mul]

theorem near :
    open Matrix Function Cap Saturation in
    open Replication in
    ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V)
      (U : Relations.Rel E I) (A : I → Bits V) (b : ℕ),
      finrank (ZMod 2) U = finrank (ZMod 2) (tension (ZMod 2) a z) →
      distance (U.map (phys E I)) (tension (ZMod 2) a z) ≤ b →
      Switch.Even A → Tied a z Set.univ →
      (∀ w : Bits V, diff (ZMod 2) a z w ∈ U.map (phys E I) →
        Sum.elim (diff (ZMod 2) a z w) (applyRows A w) ∈ U) →
        distance (system a z A) U ≤ b := by
  intro E V I _ _ _ a z U A b dim dist even tied lift
  have proj : (system a z A).map (phys E I) = tension (ZMod 2) a z := by
    ext y
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  have rank := finrank_map_add_finrank_inf_ker (system a z A) (phys E I)
  rw [proj,no_hidden a z A even tied,finrank_bot,add_zero] at rank
  have common : U.map (phys E I) ⊓ tension (ZMod 2) a z ≤
      (system a z A ⊓ U).map (phys E I) := by
    rintro _ ⟨h,⟨w,rfl⟩⟩
    exact ⟨_,⟨⟨w,rfl⟩,lift w h⟩,rfl⟩
  have bound := (Submodule.finrank_mono common).trans (Submodule.finrank_map_le _ _)
  rw [distance_le_iff] at dist ⊢
  rw [← rank,dim]
  exact ⟨dist.2.trans (Nat.add_le_add_right bound _),dist.2.trans (Nat.add_le_add_right bound _)⟩

/-- Each nonempty fiber of the hidden word map fits in a single thin row,
since its common word is nonzero at some observation. -/
theorem fewMissing :
    open Matrix Function Cap Saturation in
    open Replication in
    ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I] (U : Relations.Rel F I)
      (C : I → V → ℚ) (S : Set V) (y : V → Bits I) (n k : ℕ),
      finrank (ZMod 2) (U ⊓ LinearMap.ker (phys F I) : Space (F ⊕ I)) ≤ k →
      Thin C S n → (∀ v ∈ S, candidates C v (y v)) →
      (∀ v ∈ S, Sum.elim (0 : Bits F) (y v) ∈ U) → S.ncard ≤ 2^k * n := by
  intro F V I _ _ _ U C S y n k rank thin cand hidden
  let W := U ⊓ LinearMap.ker (phys F I)
  let t : S → W := fun v ↦ ⟨Sum.elim (0 : Bits F) (y v),hidden v v.property,
    LinearMap.mem_ker.mpr rfl⟩
  have size : Fintype.card W ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  have fiber (w : W) : Fintype.card {v : S // t v = w} ≤ n := by
    cases isEmpty_or_nonempty {v : S // t v = w} with
    | inl => simp
    | inr h =>
      obtain ⟨v,rfl⟩ := h.some
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (cand v v.property).1
      have hit (u : {u : S // t u = t v}) : C i u.val ≠ 0 := by
        have eq : y u.val i = y v i := congrArg (fun x : W ↦ x.val (.inr i)) u.property
        exact fun hz ↦ hi (eq.symm.trans ((cand u.val u.val.property).2.1 i hz))
      let f : {u : S // t u = t v} → {u ∈ S | C i u ≠ 0} :=
        fun u ↦ ⟨u.val,u.val.property,hit u⟩
      have inj : Function.Injective f := fun _ _ eq ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : {u ∈ S | C i u ≠ 0} ↦ x.val) eq))
      have bound := thin i
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at bound
      exact (Fintype.card_le_of_injective f inj).trans bound
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv t).symm,Fintype.card_sigma]
  calc
    _ ≤ ∑ _w : W, n := sum_le_sum fun w _ ↦ fiber w
    _ = Fintype.card W * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

end GroupOptimization.DeltaModularIP.Shared.Detour
