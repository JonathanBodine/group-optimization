import GroupOptimization.DeltaModularIP.Shared.Sectors.Draw

/-! # Perimeter sectors of a grid rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def Fits (n x y u v : ℕ) :=
  0 < x ∧ 0 < y ∧ x+2 ≤ u ∧ y+2 ≤ v ∧ u < n ∧ v < n

def middle (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  rect P (x+1) (y+1) (u-1) (v-1)

def outer (P : ℕ → ℕ → Set V) (n x y u v : ℕ) :=
  area P n \ rect P x y u v

def border (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  rect P x y u v \ middle P x y u v

def sides (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  ![rect P x y u y, rect P u (y+1) u (v-1), rect P x v u v, rect P x (y+1) x (v-1)]

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # Positioning a subarray with an exterior contact -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def shift (P : ℕ → ℕ → Set V) (x y i j : ℕ) := P (x+i) (y+j)

def Anchor (a b : E → V) (H : Set E) (B : Set V) (P : ℕ → ℕ → Set V) (n : ℕ) :=
  ∃ S, Tied a b H S ∧ (S ∩ B).Nonempty ∧ (S ∩ area P n).Nonempty ∧
    Disjoint S (middle P 0 0 n n)

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # First contacts and translated layouts -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms WallGraph

theorem first :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Carve Sectors in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {B Z A : Set V},
      Rural.Feeds a b H Z B → Disjoint A B → A ⊆ Z → A.Nonempty →
      ∃ S, Tied a b H S ∧ (S ∩ B).Nonempty ∧ Disjoint S A ∧
        ∃ w ∈ A, ∃ s ∈ S, Adj a b H s w := by
  rintro E V a b H B Z A feeds dis sub ⟨x,hx⟩
  obtain ⟨D,_,tied,xd,y,yd,yb⟩ := feeds x (sub hx)
  have back : Rural.Feeds a b H D A := fun z hz ↦ ⟨D,le_rfl,tied,hz,x,xd,hx⟩
  have single : Tied a b H {y} := by
    rintro _ _ _ rfl _ rfl
    rfl
  have off : Disjoint {y} A := Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp dis yb)
  have no : ¬ Rural.reaches a b H (D \ A) {y} A := by
    rintro ⟨_,_,within,_,z,hz,za⟩
    exact (within hz).2 za
  obtain ⟨S,ys,small,conn,hit⟩ := Rural.firstHit a b H D A {y} A back
    (Set.singleton_subset_iff.mpr yd) (Set.singleton_nonempty _) single off no
  exact ⟨S,conn,⟨y,ys (Set.mem_singleton _),yb⟩,
    Set.disjoint_left.mpr fun _ h ↦ (small h).2,hit⟩

theorem move :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ x y k, x+k ≤ n → y+k ≤ n →
      Layout a b H (shift P x y) k ∧ area (shift P x y) k = rect P x y (x+k) (y+k) := by
  intro E V n a b H P layout x y k xk yk
  constructor
  · refine ⟨fun i j hi hj ↦ layout.live (x+i) (y+j) (by omega) (by omega),
      fun i j hi hj ↦ layout.tied (x+i) (y+j) (by omega) (by omega),?_,?_,?_⟩
    · intro i j s t hi hj hs ht w hw hw'
      obtain ⟨eq,eq'⟩ := layout.apart (x+i) (y+j) (x+s) (y+t)
        (by omega) (by omega) (by omega) (by omega) w hw hw'
      exact ⟨Nat.add_left_cancel eq,Nat.add_left_cancel eq'⟩
    · intro i j hi hj
      exact layout.across (x+i) (y+j) (by omega) (by omega)
    intro i j hi hj
    exact layout.along (x+i) (y+j) (by omega) (by omega)
  ext w
  constructor
  · rintro ⟨i,j,_,hi,_,hj,hw⟩
    exact ⟨x+i,y+j,by omega,by omega,by omega,by omega,hw⟩
  rintro ⟨i,j,xi,ik,yj,jk,hw⟩
  refine ⟨i-x,j-y,by omega,by omega,by omega,by omega,?_⟩
  rwa [shift,Nat.add_sub_of_le xi,Nat.add_sub_of_le yj]

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # The cycle and its chosen side for every inner rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

structure ArrayData [Fintype E] (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (c d : E → F) (q : Fin (m+1) → F) (Z : Set V) (P : ℕ → ℕ → Set V) (k : ℕ) : Prop where
  layout : Layout a b H P k
  ends : vertices a b H ⊆ Z
  feeds : Rural.Feeds a b H Z (Set.range p)
  sub : area P k ⊆ Z
  dis : Disjoint (area P k) (Set.range p)
  anchor : Anchor a b H (Set.range p) P k
  disk : Faces.Witness a b H p c d q

structure Window (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (c d : E → F) (q : Fin (m+1) → F) (Z : Set V) (P : ℕ → ℕ → Set V) (k : ℕ)
    (x y u v : ℕ) (R A : Set V) : Prop where
  fits : Fits k x y u v
  body : R ⊆ border P x y u v
  inner : middle P x y u v ⊆ A
  aside : Disjoint (outer P k x y u v) (A ∪ R)
  sub : A ⊆ Z
  page : ∃ (n : ℕ) (z : Fin (n+1) → V) (e : Fin (n+1) → E) (t : Bits F),
    Set.range z = R ∧ Page a b H p c d q z e t A
  tied : Tied a b H (A ∪ R)

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # Containment and disjointness of the chosen disks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def beneath (x y u v w z r s : ℕ) := x < w ∧ y < z ∧ r < u ∧ s < v

def apart (x y u v w z r s : ℕ) := u < w ∨ v < z ∨ r < x ∨ s < y

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # Containment and separation of rectangular windows -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Carve Rooms

private theorem in_area {V : Type} {P : ℕ → ℕ → Set V} {k x y u v : ℕ}
    (fits : Fits k x y u v) : rect P x y u v ⊆ area P k := by
  obtain ⟨_,_,_,_,uk,vk⟩ := fits
  rintro z ⟨i,j,_,iu,_,jv,h⟩
  exact ⟨i,j,Nat.zero_le _,iu.trans uk.le,Nat.zero_le _,jv.trans vk.le,h⟩

theorem below :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Sectors in
    ∀ {E V F : Type} {m k : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
      {x y u v w j r s : ℕ} {R A T B : Set V},
      Layout a b H P k → Window a b H p c d q Z P k x y u v R A →
      Window a b H p c d q Z P k w j r s T B →
      beneath x y u v w j r s → T ∪ B ⊆ A := by
  intro E V F m k a b H p c d q Z P x y u v w j r s R A T B _ first second nest
  obtain ⟨_,z₁,_,_,rfl,page₁⟩ := first.page
  obtain ⟨_,z₂,_,_,rfl,page₂⟩ := second.page
  have sub : rect P w j r s ⊆ middle P x y u v := by
    unfold beneath at nest
    rintro z ⟨i,t,wi,ir,jt,ts,h⟩
    exact ⟨i,t,by omega,by omega,by omega,by omega,h⟩
  have inside : Set.range z₂ ⊆ A := fun _ h ↦ first.inner (sub (second.body h).1)
  have off : Disjoint (Set.range z₁) B := by
    apply Set.disjoint_left.mpr
    intro z hz hb
    obtain ⟨inRect,out⟩ := first.body hz
    exact Set.disjoint_left.mp second.aside
      ⟨in_area first.fits inRect,fun h ↦ out (sub h)⟩ (Or.inl hb)
  rw [Set.union_comm]
  exact (Carve.nested page₁ page₂ second.tied inside off).1

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # Packing enough nested cycles and two square models -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def size (N k : ℕ) := 2*k + 4*N + 12

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # Restricting a disk around a clean subarray -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

def roomSize (N k : ℕ) := 2 * size N k + 2

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # The four disjoint sides of a rectangular frame -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms WallGraph

variable {E V : Type} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V}
  {n x y u v : ℕ}

private theorem classify (fit : Fits n x y u v) (s : Fin 4) {w : V}
    (h : w ∈ sides P x y u v s) :
    ∃ i j, x ≤ i ∧ i ≤ u ∧ y ≤ j ∧ j ≤ v ∧ w ∈ P i j ∧
      ¬ (x < i ∧ i < u ∧ y < j ∧ j < v) ∧
      s = (if j = y then 0 else if j = v then 2 else if i = u then 1 else 3) := by
  unfold Fits at fit
  fin_cases s <;> simp [sides] at h <;>
    obtain ⟨i,j,_,_,_,_,hit⟩ := h <;>
    refine ⟨i,j,?_,?_,?_,?_,hit,?_,?_⟩ <;> (first | omega | split_ifs <;> first | rfl | omega)

private theorem contacts (layout : Layout a b H P n) (fit : Fits n x y u v) (s : Fin 4) :
    touch a b H (sides P x y u v s) (sides P x y u v (finRotate 4 s)) := by
  unfold Fits at fit
  have next (i : ℕ) (le : i ≤ n) : touch a b H (P i (v-1)) (P i v) := by
    have h := layout.along i (v-1)
    rw [show v-1+1 = v by omega] at h
    exact h le (by omega)
  fin_cases s
  · obtain ⟨p,hp,q,hq,edge⟩ := layout.along u y (by omega) (by omega)
    refine ⟨p,⟨u,y,?_,?_,?_,?_,hp⟩,q,⟨u,y+1,?_,?_,?_,?_,hq⟩,edge⟩ <;> omega
  · obtain ⟨p,hp,q,hq,edge⟩ := next u (by omega)
    refine ⟨p,⟨u,v-1,?_,?_,?_,?_,hp⟩,q,⟨u,v,?_,?_,?_,?_,hq⟩,edge⟩ <;> omega
  · obtain ⟨p,hp,q,hq,edge⟩ := next x (by omega)
    refine ⟨q,⟨x,v,?_,?_,?_,?_,hq⟩,p,⟨x,v-1,?_,?_,?_,?_,hp⟩,edge.flip⟩ <;> omega
  obtain ⟨p,hp,q,hq,edge⟩ := layout.along x y (by omega) (by omega)
  refine ⟨q,⟨x,y+1,?_,?_,?_,?_,hq⟩,p,⟨x,y,?_,?_,?_,?_,hp⟩,edge.flip⟩ <;> omega

theorem sides_ok :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ {x y u v}, Fits n x y u v →
        Frame a b H (sides P x y u v) ∧ (⋃ i, sides P x y u v i) = border P x y u v := by
  intro E V n a b H P layout x y u v fit
  refine ⟨⟨?_,?_,contacts layout fit⟩,Set.Subset.antisymm ?_ ?_⟩
  · intro s t ne
    apply Set.disjoint_left.mpr
    intro w hs ht
    obtain ⟨i,j,_,_,_,_,hw,_,es⟩ := classify fit s hs
    obtain ⟨k,l,_,_,_,_,gw,_,et⟩ := classify fit t ht
    unfold Fits at fit
    obtain ⟨rfl,rfl⟩ := layout.apart i j k l (by omega) (by omega) (by omega) (by omega) w hw gw
    exact ne (es.trans et.symm)
  · intro s
    unfold Fits at fit
    fin_cases s <;> simp [sides] <;>
      exact (rectangular layout _ _ _ _ (by omega) (by omega) (by omega) (by omega)).2
  · intro w hw
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hw
    obtain ⟨i,j,xi,iu,yj,jv,h,off,_⟩ := classify fit s hs
    refine ⟨⟨i,j,xi,iu,yj,jv,h⟩,?_⟩
    rintro ⟨k,l,_,_,_,_,g⟩
    unfold Fits at fit
    have := layout.apart i j k l (by omega) (by omega) (by omega) (by omega) w h g
    omega
  rintro w ⟨⟨i,j,xi,iu,yj,jv,h⟩,off⟩
  unfold Fits at fit
  apply Set.mem_iUnion.mpr
  by_cases top : j = y
  · exact ⟨0,i,j,xi,iu,yj,top.le,h⟩
  by_cases bottom : j = v
  · exact ⟨2,i,j,xi,iu,bottom.ge,jv,h⟩
  by_cases right : i = u
  · exact ⟨1,i,j,right.ge,iu,by omega,by omega,h⟩
  by_cases left : i = x
  · exact ⟨3,i,j,xi,left.le,by omega,by omega,h⟩
  exact (off ⟨i,j,by omega,by omega,by omega,by omega,h⟩).elim

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # Attaching an exterior contact to a corner of a smaller square -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms

theorem narrow_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {B Z A : Set V},
      Rural.Feeds a b H Z B → Disjoint A B → A ⊆ Z → A.Nonempty →
      ∃ S, Tied a b H S ∧ (S ∩ B).Nonempty ∧ Disjoint S A ∧
        ∃ w ∈ A, ∃ s ∈ S, Adj a b H s w) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ x y k, x+k ≤ n → y+k ≤ n →
      Layout a b H (shift P x y) k ∧ area (shift P x y) k = rect P x y (x+k) (y+k)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ (B Z : Set V) (k : ℕ), 2*k+2 ≤ n → Rural.Feeds a b H Z B →
      Disjoint (area P n) B → area P n ⊆ Z →
      ∃ x, x+k ≤ n ∧ Anchor a b H B (shift P x 0) k) := by
  intro first move E V n a b H P layout B Z k room feeds dis inside
  have live : (area P n).Nonempty :=
    (rectangular layout 0 0 n n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl).1
  obtain ⟨S,tied,⟨v,vs,vb⟩,out,w,⟨i,j,_,hi,_,hj,hw⟩,s,hs,edge⟩ :=
    first feeds dis inside live
  obtain ⟨x,l,r,c,fit,li,ir,rn,lc,cr,xc,cx,apart⟩ :
      ∃ x l r c : ℕ, x+k ≤ n ∧ l ≤ i ∧ i ≤ r ∧ r ≤ n ∧ l ≤ c ∧ c ≤ r ∧
        x ≤ c ∧ c ≤ x+k ∧ (r ≤ x ∨ x+k ≤ l) := by
    by_cases left : i < k
    · exact ⟨n-k,0,n-k,n-k,by omega⟩
    exact ⟨0,k,n,k,by omega⟩
  let R := rect P l 0 r n
  have wr : w ∈ R := ⟨i,j,li,ir,Nat.zero_le _,hj,hw⟩
  have conn := (rectangular layout l 0 r n (li.trans ir) rn (Nat.zero_le _) le_rfl).2
  have join := conn.merge (tied.adjoin hs edge) ⟨w,wr,Set.mem_insert _ _⟩
  refine ⟨x,fit,R ∪ insert w S,join,⟨v,Or.inr (Or.inr vs),vb⟩,?_,?_⟩
  · rw [(move layout x 0 k fit (by omega)).2]
    obtain ⟨u,hu⟩ := layout.live c 0 (cr.trans rn) (Nat.zero_le _)
    exact ⟨u,Or.inl ⟨c,0,lc,cr,le_rfl,Nat.zero_le _,hu⟩,
      c,0,xc,cx,le_rfl,Nat.zero_le _,hu⟩
  apply Set.disjoint_left.mpr
  rintro z mem ⟨d,e,dpos,dk,epos,ek,hz⟩
  change z ∈ P (x+d) (0+e) at hz
  have za : z ∈ area P n := ⟨x+d,0+e,Nat.zero_le _,by omega,Nat.zero_le _,by omega,hz⟩
  have zr : z ∈ R := by
    rcases mem with h | eq | h
    · exact h
    · exact (Set.mem_singleton_iff.mp eq).symm ▸ wr
    exact (Set.disjoint_left.mp out h za).elim
  obtain ⟨u,t,lu,ur,_,tn,h⟩ := zr
  have same := (layout.apart u t (x+d) (0+e) (ur.trans rn) tn (by omega) (by omega) z h hz).1
  omega

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # Alternating contacts with the interior and exterior of a rectangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms

theorem opposite_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ {x y u v}, Fits n x y u v → Tied a b H (outer P n x y u v)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ {x y u v}, Fits n x y u v →
        Frame a b H (sides P x y u v) ∧ (⋃ i, sides P x y u v i) = border P x y u v) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ {x y u v}, Fits n x y u v →
      Sectors.Opposite a b H (sides P x y u v) (middle P x y u v) (outer P n x y u v)) := by
  intro outside sidesLaw E V n a b H P layout x y u v fit
  have edge := (sidesLaw layout fit).2
  have ext := outside layout fit
  obtain ⟨xp,yp,xu,yv,un,vn⟩ := fit
  have sub : middle P x y u v ⊆ rect P x y u v := by
    rintro z ⟨i,j,hi,iu,hj,jv,hz⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,hz⟩
  have beyond (i j) (hi : i ≤ n) (hj : j ≤ n) (off : i < x ∨ u < i) :
      P i j ⊆ outer P n x y u v := by
    intro z hz
    refine ⟨⟨i,j,Nat.zero_le _,hi,Nat.zero_le _,hj,hz⟩,?_⟩
    rintro ⟨r,s,xr,ru,ys,sv,h⟩
    have same := (layout.apart i j r s hi hj (by omega) (by omega) z hz h).1
    omega
  refine ⟨(rectangular layout (x+1) (y+1) (u-1) (v-1)
    (by omega) (by omega) (by omega) (by omega)).2,ext,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ h g ↦ g.2 (sub h)
  · rw [edge]
    exact Set.disjoint_left.mpr fun _ h g ↦ g.2 h
  · rw [edge]
    exact Set.disjoint_left.mpr fun _ h g ↦ h.2 g.1
  · obtain ⟨s,hs,t,ht,adj⟩ := layout.along (x+1) y (by omega) (by omega)
    exact ⟨t,⟨x+1,y+1,le_rfl,by omega,le_rfl,by omega,ht⟩,
      s,⟨x+1,y,by omega,by omega,le_rfl,le_rfl,hs⟩,adj.flip⟩
  · obtain ⟨s,hs,t,ht,adj⟩ := layout.across u (y+1) un (by omega)
    exact ⟨t,beyond (u+1) (y+1) (by omega) (by omega) (by omega) ht,
      s,⟨u,y+1,le_rfl,le_rfl,le_rfl,by omega,hs⟩,adj.flip⟩
  · obtain ⟨s,hs,t,ht,adj⟩ := layout.along (x+1) (v-1) (by omega) (by omega)
    rw [show v-1+1 = v by omega] at ht
    exact ⟨s,⟨x+1,v-1,le_rfl,by omega,by omega,le_rfl,hs⟩,
      t,⟨x+1,v,by omega,by omega,le_rfl,le_rfl,ht⟩,adj⟩
  obtain ⟨s,hs,t,ht,adj⟩ := layout.across (x-1) (y+1) (by omega) (by omega)
  rw [show x-1+1 = x by omega] at ht
  exact ⟨s,beyond (x-1) (y+1) (by omega) (by omega) (by omega) hs,
    t,⟨x,y+1,le_rfl,le_rfl,le_rfl,by omega,ht⟩,adj⟩

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # The four overlapping strips outside a rectangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms

theorem outside :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ {x y u v}, Fits n x y u v → Tied a b H (outer P n x y u v) := by
  rintro E V n a b H P layout x y u v ⟨hx,hy,xu,yv,un,vn⟩
  let L := rect P 0 0 (x-1) n
  let R := rect P (u+1) 0 n n
  let B := rect P 0 0 n (y-1)
  let T := rect P 0 (v+1) n n
  have cover : outer P n x y u v = (L ∪ B) ∪ (R ∪ T) := by
    ext w
    constructor
    · rintro ⟨⟨i,j,hi,iN,hj,jN,hw⟩,off⟩
      by_cases lt : i < x
      · exact .inl (.inl ⟨i,j,hi,by omega,hj,jN,hw⟩)
      by_cases low : j < y
      · exact .inl (.inr ⟨i,j,hi,iN,hj,by omega,hw⟩)
      by_cases gt : u < i
      · exact .inr (.inl ⟨i,j,by omega,iN,hj,jN,hw⟩)
      have high : v < j := by
        by_contra! jv
        exact off ⟨i,j,by omega,by omega,by omega,jv,hw⟩
      exact .inr (.inr ⟨i,j,hi,iN,high,jN,hw⟩)
    have out (i j) (iN : i ≤ n) (jN : j ≤ n) (hw : w ∈ P i j)
        (off : i < x ∨ j < y ∨ u < i ∨ v < j) : w ∈ outer P n x y u v := by
      refine ⟨⟨i,j,Nat.zero_le _,iN,Nat.zero_le _,jN,hw⟩,?_⟩
      rintro ⟨k,l,xk,ku,yl,lv,hw'⟩
      obtain ⟨rfl,rfl⟩ := layout.apart i j k l iN jN (by omega) (by omega) w hw hw'
      omega
    rintro ((⟨i,j,_,iu,_,jv,hw⟩ | ⟨i,j,_,iu,_,jv,hw⟩) |
      (⟨i,j,xi,iu,_,jv,hw⟩ | ⟨i,j,_,iu,yj,jv,hw⟩)) <;>
      exact out i j (by omega) (by omega) hw (by omega)
  rw [cover]
  have left := (rectangular layout 0 0 (x-1) n (by omega) (by omega) (by omega) le_rfl).2
  have base := (rectangular layout 0 0 n (y-1) (by omega) le_rfl (by omega) (by omega)).2
  have right := (rectangular layout (u+1) 0 n n un le_rfl (by omega) le_rfl).2
  have top := (rectangular layout 0 (v+1) n n (by omega) le_rfl vn le_rfl).2
  refine (left.merge base ?_).merge (right.merge top ?_) ?_
  · obtain ⟨s,hs⟩ := layout.live 0 0 (by omega) (by omega)
    exact ⟨s,⟨0,0,le_rfl,by omega,le_rfl,by omega,hs⟩,⟨0,0,le_rfl,by omega,le_rfl,by omega,hs⟩⟩
  · obtain ⟨s,hs⟩ := layout.live n n le_rfl le_rfl
    exact ⟨s,⟨n,n,un,le_rfl,by omega,le_rfl,hs⟩,⟨n,n,by omega,le_rfl,vn,le_rfl,hs⟩⟩
  obtain ⟨s,hs⟩ := layout.live 0 n (by omega) le_rfl
  exact ⟨s,.inl ⟨0,n,le_rfl,by omega,by omega,le_rfl,hs⟩,.inr ⟨0,n,le_rfl,by omega,vn,le_rfl,hs⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # The side containing the original rim is the exterior of each rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem narrow :
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ (B Z : Set V) (k : ℕ), 2*k+2 ≤ n → Rural.Feeds a b H Z B →
      Disjoint (area P n) B → area P n ⊆ Z →
      ∃ x, x+k ≤ n ∧ Anchor a b H B (shift P x 0) k := narrow_of first move

theorem opposite :
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ {x y u v}, Fits n x y u v →
      Sectors.Opposite a b H (sides P x y u v) (middle P x y u v) (outer P n x y u v) := opposite_of outside sides_ok

theorem Fits.inner (fit : Fits k x y u v) (P : ℕ → ℕ → Set V) :
    rect P x y u v ⊆ middle P 0 0 k k := by
  obtain ⟨_,_,_,_,_,_⟩ := fit
  rintro w ⟨i,j,_,_,_,_,h⟩
  exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩

theorem Fits.sub (fit : Fits k x y u v) (P : ℕ → ℕ → Set V) :
    rect P x y u v ⊆ area P k := by
  obtain ⟨_,_,_,_,_,_⟩ := fit
  rintro w ⟨i,j,_,_,_,_,h⟩
  exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩

theorem find :
    ∀ {E V F : Type} [Fintype E] {m k : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
      ArrayData a b H p c d q Z P k → ∀ {x y u v}, Fits k x y u v →
      ∃ R A, Window a b H p c d q Z P k x y u v R A := by
  intro E V F _ m k a b H p c d q Z P tab x y u v fit
  obtain ⟨fr,hQ⟩ := sides_ok tab.layout fit
  obtain ⟨n,z,e,circ⟩ := draw fr
  have body := circ.sub.trans (le_of_eq hQ)
  have sub : Set.range z ⊆ rect P x y u v := fun _ h ↦ (body h).1
  have sep := tab.dis.symm.mono_right (sub.trans (fit.sub P))
  obtain ⟨t,A,pg,inZ⟩ := Carve.choose tab.disk tab.ends circ.loop sep
  have split := separate tab.disk pg fr circ (opposite tab.layout fit)
  rcases split with ⟨inside,ext⟩ | ⟨inv,_⟩
  · exact ⟨_,_,fit,body,inside,ext,inZ,⟨n,z,e,t,rfl,pg⟩,Carve.connected pg inZ tab.feeds⟩
  obtain ⟨S,tied,⟨w,hw,hp⟩,⟨v',hv,ha⟩,miss⟩ := tab.anchor
  have small := miss.mono_right (fit.inner P)
  have meet : v' ∈ A := inv ⟨ha,Set.disjoint_left.mp small hv⟩
  have all := (attach pg.row pg.col pg.reg).2.2.1 S tied (small.mono_right sub) ⟨v',hv,meet⟩
  exact (Set.disjoint_left.mp pg.base hp (all hw)).elim

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # Carrying layouts and access to a boundary through graph agreement -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms Carve WallGraph

private theorem carry {E I V : Type} {a b : E → V} {H : Set E}
    {l r : I → V} {L : Set I} {A U : Set V} {x y : V}
    (sub : A ⊆ U) (agree : Torso.Agrees l r L U a b H)
    (hx : x ∈ A) (ne : x ≠ y) (edge : Adj a b H x y) :
    Adj l r (fringe l r L A) x y := by
  obtain ⟨i,hi,join⟩ := (agree x (sub hx) y ne).mpr edge
  refine ⟨i,⟨hi,?_⟩,join⟩
  rcases join with ⟨eq,_⟩|⟨_,eq⟩
  · exact Or.inl (eq.symm ▸ hx)
  exact Or.inr (eq.symm ▸ hx)

theorem transport :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Sectors in
    ∀ {E I V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V}
      {l r : I → V} {L : Set I} {A U : Set V},
      Layout a b H P n → area P n ⊆ A → A ⊆ U → Torso.Agrees l r L U a b H →
      Layout l r (fringe l r L A) P n := by
  intro E I V n a b H P l r L A U layout inside sub agree
  have inc (i j) (hi : i ≤ n) (hj : j ≤ n) : P i j ⊆ A :=
    fun _ h ↦ inside ⟨i,j,Nat.zero_le _,hi,Nat.zero_le _,hj,h⟩
  refine ⟨layout.live,?_,layout.apart,?_,?_⟩
  · intro i j hi hj w flat
    apply layout.tied i j hi hj w
    intro x hx y hy edge
    by_cases eq : x = y
    · exact congrArg w eq
    exact flat x hx y hy (carry sub agree (inc _ _ hi hj hx) eq edge)
  · intro i j hi hj
    obtain ⟨x,hx,y,hy,edge⟩ := layout.across i j hi hj
    refine ⟨x,hx,y,hy,carry sub agree (inc i j hi.le hj hx) ?_ edge⟩
    rintro rfl
    exact (Nat.ne_of_lt (Nat.lt_succ_self i))
      (layout.apart _ _ _ _ hi.le hj hi hj _ hx hy).1
  intro i j hi hj
  obtain ⟨x,hx,y,hy,edge⟩ := layout.along i j hi hj
  refine ⟨x,hx,y,hy,carry sub agree (inc i j hi hj.le hx) ?_ edge⟩
  rintro rfl
  exact (Nat.ne_of_lt (Nat.lt_succ_self j))
    (layout.apart _ _ _ _ hi hj.le hi hj _ hx hy).2

theorem enter :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular Sectors in
    ∀ {E I V : Type} {a b : E → V} {H : Set E} {l r : I → V} {L : Set I} {A U R : Set V},
      A ⊆ U → Torso.Agrees l r L U a b H → Tied a b H (A ∪ R) → R.Nonempty →
      Rural.Feeds l r (fringe l r L A) (A ∪ R) R := by
  rintro E I V a b H l r L A U R sub agree tied ⟨z,hz⟩ v hv
  have seed : Tied l r (fringe l r L A) {v} := by
    rintro _ _ _ rfl _ rfl
    rfl
  have comp := makeComponent l r _ (A ∪ R) {v} (Set.singleton_subset_iff.mpr hv) seed
  have start := comp.contains (Set.mem_singleton _)
  refine ⟨_,comp.within,comp.tied,start,?_⟩
  by_contra miss
  have all : A ∪ R ⊆ sector l r (fringe l r L A) (A ∪ R) {v} := by
    apply tied.closed _ hv start
    intro x hx xc y hy edge
    by_cases eq : x = y
    · exact eq ▸ xc
    have xa := hx.resolve_right (fun xr ↦ miss ⟨x,xc,xr⟩)
    exact comp.extend x xc y hy (carry sub agree xa eq edge)
  exact miss ⟨z,all (Or.inr hz),hz⟩

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # Nested windows with square grid models on both sides -/

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Rooms

private theorem square_in {E V : Type} {n : ℕ} {a b : E → V} {H : Set E}
    {P : ℕ → ℕ → Set V} (layout : Layout a b H P n) (x k : ℕ) (bound : x+k ≤ n)
    {S : Set V} (sub : rect P x x (x+k) (x+k) ⊆ S) : Tiers.Square a b H S k := by
  obtain ⟨T,model,inside⟩ := square layout x x k bound bound
  exact ⟨T,model,fun i ↦ (inside i).trans sub⟩

theorem supply_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V F : Type} {m k : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
      {x y u v w j r s : ℕ} {R A T B : Set V},
      Layout a b H P k → Window a b H p c d q Z P k x y u v R A →
      Window a b H p c d q Z P k w j r s T B →
      beneath x y u v w j r s → T ∪ B ⊆ A) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Angular Carve Sectors in
    ∀ {E V F : Type} [Fintype E] {m k N : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
      ArrayData a b H p c d q Z P (size N k) →
      ∃ R A, Tiers.Stack a b H p c d q R A (2*N+1) ∧
        Tiers.Square a b H (A (2*N+2)) k ∧
        Tiers.Square a b H (A (2*N+2) ∪ R (2*N+2))ᶜ k) := by
  intro below E V F _ m k N a b H p c d q Z P tab
  have windows (i : ℕ) (pos : 0 < i) (hi : i ≤ 2*N+2) :
      ∃ R A, Window a b H p c d q Z P (size N k)
        (k+i) (k+i) (size N k-i) (size N k-i) R A := by
    apply find tab
    unfold Fits size
    omega
  choose! R A win using windows
  refine ⟨R,A,⟨⟨?_,?_,?_⟩,fun i pos hi ↦ (win i pos hi).page,
    fun i pos hi ↦ (win i pos hi).tied⟩,?_,?_⟩
  · intro i pos hi
    obtain ⟨_,_,_,_,eq,page⟩ := (win i pos hi).page
    rw [← eq]
    exact page.reg.dis.symm
  · intro i pos hi
    obtain ⟨_,_,_,_,eq,page⟩ := (win i pos hi).page
    rw [← eq,Set.disjoint_union_right]
    exact ⟨page.sep,page.base⟩
  · intro i j pos lt hi
    apply below tab.layout (win i pos (by omega)) (win j (by omega) hi)
    unfold beneath size
    omega
  · have last := win (2*N+2) (by omega) le_rfl
    apply square_in tab.layout (k+(2*N+2)+1) k (by unfold size; omega)
    apply Set.Subset.trans _ last.inner
    rintro w ⟨i,j,xi,iu,yj,jv,hw⟩
    exact ⟨i,j,xi,by unfold size; omega,yj,by unfold size; omega,hw⟩
  have last := win (2*N+2) (by omega) le_rfl
  apply square_in tab.layout 0 k (by unfold size; omega)
  rintro w ⟨i,j,xi,iu,yj,jv,hw⟩
  apply Set.disjoint_left.mp last.aside
  have big : k ≤ size N k := by unfold size; omega
  refine ⟨⟨i,j,xi,by omega,yj,by omega,hw⟩,?_⟩
  rintro ⟨r,s,xr,ru,ys,sv,h⟩
  have eq := tab.layout.apart i j r s (by omega) (by omega) (by omega) (by omega) w hw h
  omega

end GroupOptimization.DeltaModularIP.Shared.Rectangle

/-! # Access to the original rim and simultaneous placement of an array -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem feed :
    ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {Z B : Set V},
      Torso.Four a b H Z B → Rural.Feeds a b H Z B := by
  intro E V _ a b H Z B four x hx
  have live : Tied a b H {x} := by
    rintro w _ u rfl v rfl
    rfl
  let T := sector a b H Z {x}
  have comp := makeComponent a b H Z {x} (Set.singleton_subset_iff.mpr hx) live
  have here : x ∈ T := comp.contains (Set.mem_singleton _)
  refine ⟨T,comp.within,comp.tied,here,?_⟩
  by_contra bad
  have away : T ⊆ Z \ B := fun v hv ↦ ⟨comp.within hv,fun h ↦ bad ⟨v,hv,h⟩⟩
  have size := four T away ⟨x,here⟩
  have eq : Torso.fringe a b H (Z \ T) T = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro u ⟨⟨hu,hout⟩,v,hv,h⟩
    exact hout (comp.extend _ hv _ hu h)
  simp [eq] at size

theorem locate :
    ∀ {E V F : Type} [Fintype E] {m k n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
      Layout a b H P n → vertices a b H ⊆ Z → Rural.Feeds a b H Z (Set.range p) →
      area P n ⊆ Z → Disjoint (area P n) (Set.range p) → Faces.Witness a b H p c d q →
      2*k+2 ≤ n → ∃ x, x+k ≤ n ∧ ArrayData a b H p c d q Z (shift P x 0) k := by
  intro E V F _ m k n a b H p c d q Z P grid ends feeds sub dis disk big
  obtain ⟨x,hx,anchor⟩ := narrow grid _ _ k big feeds dis sub
  obtain ⟨arr,eq⟩ := move grid x 0 k hx (by omega)
  have small : area (shift P x 0) k ⊆ area P n := by
    rw [eq]
    rintro w ⟨i,j,_,hi,_,hj,hw⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,hw⟩
  exact ⟨x,hx,arr,ends,feeds,small.trans sub,dis.mono_left small,anchor,disk⟩

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end

/-! # A clean rectangle supplies the disk for every permitted compression -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem clean_of (tr : (
    ∀ {E I V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V}
      {l r : I → V} {L : Set I} {A U : Set V},
      Layout a b H P n → area P n ⊆ A → A ⊆ U → Torso.Agrees l r L U a b H →
      Layout l r (fringe l r L A) P n)) (reach : (
    ∀ {E I V : Type} {a b : E → V} {H : Set E} {l r : I → V} {L : Set I} {A U R : Set V},
      A ⊆ U → Torso.Agrees l r L U a b H → Tied a b H (A ∪ R) → R.Nonempty →
      Rural.Feeds l r (fringe l r L A) (A ∪ R) R)) (get : (
    ∀ {E V F : Type} [Fintype E] {m k N : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
      ArrayData a b H p c d q Z P (size N k) →
      ∃ R A, Tiers.Stack a b H p c d q R A (2*N+1) ∧
        Tiers.Square a b H (A (2*N+2)) k ∧
        Tiers.Square a b H (A (2*N+2) ∪ R (2*N+2))ᶜ k)) :
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] [Nonempty F] {m k N r : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
      {U R A : Set V} {x y u v : ℕ},
      ArrayData a b H p c d q Z P r →
      Window a b H p c d q Z P r x y u v R A → A ⊆ U →
      x + roomSize N k + 2 ≤ u → y + roomSize N k + 2 ≤ v → Torso.Disk a b H U N k := by
  intro E V F _ _ _ _ m k N r a b H p c d q Z P U R A x y u v tab win sub bigX bigY I _ G dis same
  obtain ⟨n,z,e,t,rfl,pg⟩ := win.page
  obtain ⟨K,tot,ka,kb,kc,kg,F',fin,live,l,r',o,wit⟩ :=
    Carve.restrict tab.disk pg.row pg.col pg.sep pg.reg sub G dis same
  have inside : K.graph ⊆ G.graph := by
    rw [kg]
    exact fun _ h ↦ h.1
  have sg : fringe a b H A ⊆ complete a b H (closed z A) := by
    obtain ⟨hs,ht,_⟩ := attach pg.row pg.col pg.reg
    exact hs.trans ht
  have endOld (w s : V) (h : w ∈ A) (edge : Adj a b H w s) : s ∈ closed z A := by
    obtain ⟨i,hi,⟨a',b'⟩|⟨a',b'⟩⟩ := edge
    · rw [← b']
      exact (sg ⟨hi,.inl (a'.symm ▸ h)⟩).2.2
    rw [← a']
    exact (sg ⟨hi,.inr (b'.symm ▸ h)⟩).2.1
  have endNew (w s : V) (h : w ∈ A) (edge : Adj G.a G.b G.graph w s) : s ∈ closed z A := by
    by_cases diff : w = s
    · exact .inl (diff ▸ h)
    exact endOld w s h ((same w (sub h) s diff).mp edge)
  have endpoints : vertices K.a K.b K.graph ⊆ closed z A := by
    rw [kb,kc,kg]
    rintro w (⟨i,⟨hi,h|h⟩,rfl⟩|⟨i,⟨hi,h|h⟩,rfl⟩)
    · exact .inl h
    · exact endNew _ _ h ⟨i,hi,.inr ⟨rfl,rfl⟩⟩
    · exact endNew _ _ h ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
    exact .inl h
  have access : Rural.Feeds K.a K.b K.graph (closed z A) (Set.range z) := by
    rw [kb,kc,kg]
    exact reach sub same win.tied (Set.range_nonempty z)
  obtain ⟨_,_,_,_,hu,hv⟩ := win.fits
  obtain ⟨grid,eq⟩ := move tab.layout (x+1) (y+1) (roomSize N k) (by omega) (by omega)
  have zone : area (shift P (x+1) (y+1)) (roomSize N k) ⊆ A := by
    rw [eq]
    rintro w ⟨i,j,hi,hi',hj,hj',hw⟩
    exact win.inner ⟨i,j,hi,by omega,hj,by omega,hw⟩
  have model : Layout K.a K.b K.graph (shift P (x+1) (y+1)) (roomSize N k) := by
    rw [kb,kc,kg]
    exact tr grid zone sub same
  obtain ⟨i,_,field⟩ := locate (k := size N k) model endpoints access
    (zone.trans Set.subset_union_left) (pg.reg.dis.mono_left zone) wit le_rfl
  obtain ⟨R',A',tower,inn,out⟩ := get (N := N) (k := k) field
  exact Tiers.install tot kb kc inside (le_of_eq ka) pg.row.points wit tower (by omega) inn out

theorem supply :
    ∀ {E V F : Type} [Fintype E] {m k N : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
      ArrayData a b H p c d q Z P (size N k) →
      ∃ R A, Tiers.Stack a b H p c d q R A (2*N+1) ∧
        Tiers.Square a b H (A (2*N+2)) k ∧
        Tiers.Square a b H (A (2*N+2) ∪ R (2*N+2))ᶜ k := supply_of below

theorem clean :
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] [Nonempty F] {m k N r : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
      {U R A : Set V} {x y u v : ℕ},
      ArrayData a b H p c d q Z P r →
      Window a b H p c d q Z P r x y u v R A → A ⊆ U →
      x + roomSize N k + 2 ≤ u → y + roomSize N k + 2 ≤ v → Torso.Disk a b H U N k := clean_of transport enter supply

end GroupOptimization.DeltaModularIP.Shared.Rectangle

end
