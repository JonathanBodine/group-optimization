import GroupOptimization.DeltaModularIP.Shared.Tiers.Layers

/-! # Rectangular blocks of connected sets on the wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

def touch (a b : E → V) (H : Set E) (A B : Set V) :=
  ∃ s ∈ A, ∃ t ∈ B, Adj a b H s t

structure Layout (a b : E → V) (H : Set E) (P : ℕ → ℕ → Set V) (n : ℕ) : Prop where
  live : ∀ i j, i ≤ n → j ≤ n → (P i j).Nonempty
  tied : ∀ i j, i ≤ n → j ≤ n → Tied a b H (P i j)
  apart : ∀ i j s t, i ≤ n → j ≤ n → s ≤ n → t ≤ n →
    ∀ w ∈ P i j, w ∈ P s t → i = s ∧ j = t
  across : ∀ i j, i < n → j ≤ n → touch a b H (P i j) (P (i+1) j)
  along : ∀ i j, i ≤ n → j < n → touch a b H (P i j) (P i (j+1))

def rect (P : ℕ → ℕ → Set V) (x y u v : ℕ) :=
  {w | ∃ i j, x ≤ i ∧ i ≤ u ∧ y ≤ j ∧ j ≤ v ∧ w ∈ P i j}

def area (P : ℕ → ℕ → Set V) (n : ℕ) := rect P 0 0 n n

end GroupOptimization.DeltaModularIP.Shared.Rooms

end

/-! # Pairing adjacent columns and assigning the subdividing vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

open Wall Tracks

def cell (h i j : ℕ) :=
  {s : Site h | 2*i+1 ≤ col s ∧ col s ≤ 2*i+2 ∧ row s = j+1}

def raw (W : Drawing a b H h) (i j : ℕ) :=
  W.nodes '' (owner W.d ⁻¹' cell h i j)

def cX (n : ℕ) (i : Fin 4) := ![0,n,n,0] i
def cY (n : ℕ) (i : Fin 4) := ![0,0,n,n] i

end GroupOptimization.DeltaModularIP.Shared.Rooms

end

/-! # Expanding the wall cells and locating their rim contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open WallGraph Wall Tracks

private theorem owner_rim {h : ℕ} {d : Link h → ℕ} {v : Mark d} (hit : v ∈ rim d) :
    rimSite (owner d v) := by
  cases v with
  | inl s => exact hit
  | inr i =>
    change rimLink i.1 at hit
    change rimSite (lo h i.1)
    rcases hit with ⟨_,top | bottom⟩ | ⟨left,_⟩ | ⟨right,_⟩
    · exact .inl top
    · exact .inr (.inl bottom)
    · exact .inr (.inr (.inl left))
    exact .inr (.inr (.inr right))

theorem raw_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ (h : ℕ), 5 ≤ h → h%2 = 1 →
      Layout (lo h) (hi h) Set.univ (cell h) (h-1) ∧
      (∀ i s, corner h i s → s ∈ cell h (cX (h-1) i) (cY (h-1) i)) ∧
      ∀ i j, 0 < i → i+1 < h → 0 < j → j+1 < h →
        ∀ s ∈ cell h i j, ¬ rimSite s) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {h : ℕ} (W : Drawing a b H h),
      let f := fun (S : Set (Site h)) ↦ W.nodes '' (owner W.d ⁻¹' S)
      (∀ S, Tied (lo h) (hi h) Set.univ S → Tied a b H (f S)) ∧
      ∀ S T, touch (lo h) (hi h) Set.univ S T → touch a b H (f S) (f T)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {h : ℕ} (W : Drawing a b H h),
      5 ≤ h → h%2 = 1 →
      Layout a b H (raw W) (h-1) ∧ area (raw W) (h-1) ⊆ Set.range W.nodes ∧
      (∀ i s, endPoint W i s → s ∈ raw W (cX (h-1) i) (cY (h-1) i)) ∧
      ∀ i j, 0 < i → i+1 < h → 0 < j → j+1 < h →
        Disjoint (raw W i j) (outline W)) := by
  intro cells expand E V a b H h W large odd
  obtain ⟨layout,corners,interior⟩ := cells h large odd
  obtain ⟨tied,touch⟩ := expand W
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨s,hs⟩ := layout.live i j hi hj
    exact ⟨_,.inl s,hs,rfl⟩
  · exact fun i j hi hj ↦ tied _ (layout.tied i j hi hj)
  · rintro i j s t hi hj hs ht _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
    obtain rfl := W.vertices eq
    exact layout.apart i j s t hi hj hs ht (owner W.d w) hv hw
  · exact fun i j hi hj ↦ touch _ _ (layout.across i j hi hj)
  · exact fun i j hi hj ↦ touch _ _ (layout.along i j hi hj)
  · rintro _ ⟨_,_,_,_,_,_,v,_,rfl⟩
    exact Set.mem_range_self v
  · rintro i _ ⟨s,hs,rfl⟩
    exact ⟨.inl s,corners i s hs,rfl⟩
  intro i j ip ih jp jh
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
  obtain rfl := W.vertices eq
  exact interior i j ip ih jp jh (owner W.d w) hv (owner_rim hw)

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # Four disjoint exits from a block to the corners -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

def block (P : ℕ → ℕ → Set V) (x y : ℕ) := rect P x y (x+1) (y+1)

def exits (a b : E → V) (H : Set E) (A B : Set V) (p : Fin 4 → V) :=
  ∃ D : Fin 4 → Set V, Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    ∀ i, D i ⊆ A ∧ Tied a b H (D i) ∧ (D i ∩ B).Nonempty ∧ p i ∈ D i

end GroupOptimization.DeltaModularIP.Shared.Rooms

end

/-! # A single array in the original graph and on the retained vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

def double (P : ℕ → ℕ → Set V) (i j : ℕ) := block P (2*i+1) (2*j+1)

def view (P : ℕ → ℕ → Set V) (Z : Set V) (i j : ℕ) := P i j ∩ Z

structure Paired (G : Scene E V) (o : V) (Z : Set V) (P : ℕ → ℕ → Set V) (k : ℕ) : Prop where
  old : Layout G.a G.b (Torso.ordinary G o) P k
  inside : area P k ⊆ {o}ᶜ
  dis : Disjoint (area P k) G.rim
  new : Layout Prod.fst Prod.snd
    (Torso.roads G.a G.b (Torso.ordinary G o) {o}ᶜ Z) (view P Z) k

end GroupOptimization.DeltaModularIP.Shared.Rooms

end

/-! # Connectivity and grid models in rectangles of a layout -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

theorem rectangular :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ x y u v, x ≤ u → u ≤ n → y ≤ v → v ≤ n →
      (rect P x y u v).Nonempty ∧ Tied a b H (rect P x y u v) := by
  intro E V n a b H P layout x y u v xu un yv vn
  obtain ⟨o,ho⟩ := layout.live x y (xu.trans un) (yv.trans vn)
  refine ⟨⟨o,x,y,le_rfl,xu,le_rfl,yv,ho⟩,?_⟩
  intro w flat
  have sub (i j) (xi : x ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jv : j ≤ v) :
      P i j ⊆ rect P x y u v := fun _ h ↦ ⟨i,j,xi,iu,yj,jv,h⟩
  have same (i j) (xi : x ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jv : j ≤ v) :
      ∀ s ∈ P i j, ∀ t ∈ P i j, w s = w t := by
    apply layout.tied i j (iu.trans un) (jv.trans vn) w
    exact fun s hs t ht ↦ flat s (sub i j xi iu yj jv hs) t (sub i j xi iu yj jv ht)
  have bottom (i) (xi : x ≤ i) (iu : i ≤ u) : ∀ s ∈ P i y, w o = w s := by
    induction i, xi using Nat.le_induction with
    | base => exact same x y le_rfl xu le_rfl yv o ho
    | succ i xi ih =>
      obtain ⟨s,hs,t,ht,edge⟩ := layout.across i y (by omega) (yv.trans vn)
      have eq := flat s (sub i y xi (by omega) le_rfl yv hs)
        t (sub (i+1) y (by omega) iu le_rfl yv ht) edge
      exact fun z hz ↦ (ih (by omega) s hs).trans
        (eq.trans (same (i+1) y (by omega) iu le_rfl yv t ht z hz))
  have all (i j) (xi : x ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jv : j ≤ v) :
      ∀ s ∈ P i j, w o = w s := by
    induction j, yj using Nat.le_induction with
    | base => exact bottom i xi iu
    | succ j yj ih =>
      obtain ⟨s,hs,t,ht,edge⟩ := layout.along i j (iu.trans un) (by omega)
      have eq := flat s (sub i j xi iu yj (by omega) hs)
        t (sub i (j+1) xi iu (by omega) jv ht) edge
      exact fun z hz ↦ (ih (by omega) s hs).trans
        (eq.trans (same i (j+1) xi iu (by omega) jv t ht z hz))
  rintro s ⟨i,j,xi,iu,yj,jv,hs⟩ t ⟨r,k,xr,ru,yk,kv,ht⟩
  exact (all i j xi iu yj jv s hs).symm.trans (all r k xr ru yk kv t ht)

theorem square :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ x y k, x+k ≤ n → y+k ≤ n →
        Tiers.Square a b H (rect P x y (x+k) (y+k)) k := by
  intro E V n a b H P layout x y k xk yk
  let T (i : Grid.Vertex k) := P (x + i.1.val) (y + i.2.val)
  have left (i : Grid.Vertex k) : x + i.1.val ≤ n := by omega
  have right (i : Grid.Vertex k) : y + i.2.val ≤ n := by omega
  refine ⟨T,⟨fun i ↦ layout.live _ _ (left i) (right i),?_,
    fun i ↦ layout.tied _ _ (left i) (right i),?_⟩,?_⟩
  · intro i j v hi hj
    obtain ⟨h,g⟩ := layout.apart _ _ _ _ (left i) (right i) (left j) (right j) v hi hj
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) (Fin.ext (Nat.add_left_cancel g))
  · rintro (⟨i,j⟩ | ⟨i,j⟩)
    · exact layout.across (x + i.val) (y + j.val) (by omega) (by omega)
    exact layout.along (x + i.val) (y + j.val) (by omega) (by omega)
  intro i v hv
  exact ⟨x + i.1.val,y + i.2.val,by omega,by omega,by omega,by omega,hv⟩

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # A rectangular layout from consecutive column pairs of the wall -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Wall Tracks WallGraph

private theorem pointIn {h i j x : ℕ} (odd : h%2 = 1)
    (left : 2*i+1 ≤ x) (right : x ≤ 2*i+2)
    (low : j+1 ≤ h) (endX : x ≤ 2*h)
    (top : j = 0 → x ≠ 1) (bottom : j+1 = h → x ≠ 2*h) :
    ∃ s ∈ cell h i j, col s = x ∧ row s = j+1 := by
  have live : Point h x (j+1) := by
    unfold Point
    rw [odd]
    split <;> omega
  obtain ⟨s,hx,hy⟩ := (wallPoints h).2.1 x (j+1) live
  exact ⟨s,⟨hx.symm ▸ left,hx.symm ▸ right,hy⟩,hx,hy⟩

theorem cells :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ (h : ℕ), 5 ≤ h → h%2 = 1 →
      Layout (lo h) (hi h) Set.univ (cell h) (h-1) ∧
      (∀ i s, corner h i s → s ∈ cell h (cX (h-1) i) (cY (h-1) i)) ∧
      ∀ i j, 0 < i → i+1 < h → 0 < j → j+1 < h →
        ∀ s ∈ cell h i j, ¬ rimSite s := by
  intro h size odd
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j hi hj
    let x := if i = 0 then 2 else 2*i+1
    obtain ⟨s,hs,_⟩ := pointIn (i := i) (j := j) (x := x) odd
      (by unfold x; split <;> omega) (by unfold x; split <;> omega) (by omega)
      (by unfold x; split <;> omega) (by unfold x; split <;> omega) (by unfold x; split <;> omega)
    exact ⟨s,hs⟩
  · rintro i j _ _ w flat s ⟨l,r,y⟩ t ⟨l',r',y'⟩
    apply wallLine h s t (cell h i j) w (y.trans y'.symm)
    · intro u yu lo hi
      exact ⟨by omega,by omega,yu.trans y⟩
    exact fun e a b ↦ flat _ a _ b ⟨e,trivial,Or.inl ⟨rfl,rfl⟩⟩
  · rintro i j u v _ _ _ _ s ⟨l,r,y⟩ ⟨l',r',y'⟩
    omega
  · intro i j hi hj
    obtain ⟨s,hs,xs,ys⟩ := pointIn (i := i) (j := j) (x := 2*i+2) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,ht,xt,yt⟩ := pointIn (i := i+1) (j := j) (x := 2*i+3) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e,l,r⟩ := (wallSteps h s t).mpr (Or.inl ⟨by omega,ys.trans yt.symm⟩)
    exact ⟨s,hs,t,ht,e,trivial,Or.inl ⟨l,r⟩⟩
  · intro i j hi hj
    let x := 2*i+2-j%2
    obtain ⟨s,hs,xs,ys⟩ := pointIn (i := i) (j := j) (x := x) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,ht,xt,yt⟩ := pointIn (i := i) (j := j+1) (x := x) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e,l,r⟩ := (wallSteps h s t).mpr (Or.inr ⟨xs.trans xt.symm,by omega,by omega⟩)
    exact ⟨s,hs,t,ht,e,trivial,Or.inl ⟨l,r⟩⟩
  · intro i s corner
    fin_cases i <;> simp [WallGraph.corner,cell,cX,cY] at corner ⊢ <;> omega
  rintro i j _ _ _ _ s ⟨l,r,y⟩
  unfold rimSite
  omega

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # Expanding sets of sites along subdivided links -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open WallGraph Wall Tracks Subdivision

theorem expand :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {h : ℕ} (W : Drawing a b H h),
      let f := fun (S : Set (Site h)) ↦ W.nodes '' (owner W.d ⁻¹' S)
      (∀ S, Tied (lo h) (hi h) Set.univ S → Tied a b H (f S)) ∧
      ∀ S T, touch (lo h) (hi h) Set.univ S T → touch a b H (f S) (f T) := by
  intro E V a b H h W f
  constructor
  · intro S tied
    have mem (u : Tracks.Mark W.d) : W.nodes u ∈ f S ↔ owner W.d u ∈ S := by
      constructor
      · rintro ⟨v,hv,eq⟩
        exact W.vertices eq ▸ hv
      exact fun hu ↦ ⟨u,hu,rfl⟩
    refine liftTied W _ S (lo h ⁻¹' S) (Set.image_subset_range _ _)
      (fun v ↦ mem (.inl v)) (fun i j ↦ mem (.inr ⟨i,j⟩))
      (fun _ l _ ↦ l) (fun _ l ↦ .inl l) ?_
    intro w flat
    apply tied w
    rintro u hu v hv ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact flat i hu hv
    exact (flat i hv hu).symm
  rintro S T ⟨u,hu,v,hv,i,_,edge⟩
  let j := Fin.last (W.d i)
  let x := source (lo h) W.d ⟨i,j⟩
  let y := target (hi h) W.d ⟨i,j⟩
  have first (k : Fin (W.d i + 1)) : owner W.d (source (lo h) W.d ⟨i,k⟩) = lo h i := by
    cases k using Fin.cases <;> simp [source,owner]
  have last : owner W.d y = hi h i := by simp [y,j,target,owner]
  have left {A : Set (Site h)} (ha : lo h i ∈ A) : W.nodes x ∈ f A :=
    ⟨x,show owner W.d x ∈ A by rw [show owner W.d x = lo h i from first j]; exact ha,rfl⟩
  have right {A : Set (Site h)} (ha : hi h i ∈ A) : W.nodes y ∈ f A :=
    ⟨y,show owner W.d y ∈ A from last.symm ▸ ha,rfl⟩
  have adj : Adj a b H (W.nodes x) (W.nodes y) := ⟨_,W.sub _,W.reads _⟩
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,left hu,_,right hv,adj⟩
  obtain ⟨e,he,join⟩ := adj
  exact ⟨_,right hu,_,left hv,e,he,Or.symm join⟩

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # The four quadrants provide disjoint connected exits to the corners -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

theorem four :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ p : Fin 4 → V, (∀ i, p i ∈ P (cX n i) (cY n i)) →
      ∀ x y, x < n → y < n → exits a b H (area P n) (block P x y) p := by
  intro E V n a b H P layout p corner x y hx hy
  let left : Fin 4 → ℕ := ![0,x+1,x+1,0]
  let right : Fin 4 → ℕ := ![x,n,n,x]
  let top : Fin 4 → ℕ := ![0,0,y+1,y+1]
  let bottom : Fin 4 → ℕ := ![y,y,n,n]
  let D (i : Fin 4) := rect P (left i) (top i) (right i) (bottom i)
  have bounds (i : Fin 4) :
      left i ≤ right i ∧ right i ≤ n ∧ top i ≤ bottom i ∧ bottom i ≤ n := by
    fin_cases i <;> simp [left,right,top,bottom] <;> omega
  refine ⟨D,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro w ⟨u,v,lu,ur,tv,vb,h⟩ ⟨s,t,ls,sr,tt,tb,g⟩
    obtain ⟨rfl,rfl⟩ := layout.apart u v s t (ur.trans (bounds i).2.1)
      (vb.trans (bounds i).2.2.2) (sr.trans (bounds j).2.1) (tb.trans (bounds j).2.2.2) w h g
    fin_cases i <;> fin_cases j <;> simp [left,right,top,bottom] at ne lu ur tv vb ls sr tt tb <;>
      omega
  intro i
  obtain ⟨lr,rn,tb,bn⟩ := bounds i
  refine ⟨?_,(rectangular layout _ _ _ _ lr rn tb bn).2,?_,?_⟩
  · rintro w ⟨u,v,_,ur,_,vb,h⟩
    exact ⟨u,v,Nat.zero_le _,ur.trans rn,Nat.zero_le _,vb.trans bn,h⟩
  · let u := x + cX 1 i
    let v := y + cY 1 i
    have meet : left i ≤ u ∧ u ≤ right i ∧ top i ≤ v ∧ v ≤ bottom i ∧
        x ≤ u ∧ u ≤ x+1 ∧ y ≤ v ∧ v ≤ y+1 := by
      fin_cases i <;> simp [u,v,cX,cY,left,right,top,bottom] <;> omega
    obtain ⟨lu,ur,tv,vb,xu,ux,yv,vy⟩ := meet
    obtain ⟨w,h⟩ := layout.live u v (ur.trans rn) (vb.trans bn)
    exact ⟨w,⟨u,v,lu,ur,tv,vb,h⟩,⟨u,v,xu,ux,yv,vy,h⟩⟩
  refine ⟨cX n i,cY n i,?_,?_,?_,?_,corner i⟩ <;>
    fin_cases i <;> simp [cX,cY,left,right,top,bottom] <;> omega

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # The paired array in the original graph and its torso -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

theorem rawLayout :
    open Wall Tracks in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {h : ℕ} (W : Drawing a b H h),
      5 ≤ h → h%2 = 1 →
      Layout a b H (raw W) (h-1) ∧ area (raw W) (h-1) ⊆ Set.range W.nodes ∧
      (∀ i s, endPoint W i s → s ∈ raw W (cX (h-1) i) (cY (h-1) i)) ∧
      ∀ i j, 0 < i → i+1 < h → 0 < j → j+1 < h →
        Disjoint (raw W i j) (outline W) := raw_of cells expand

theorem prepare_of (proj : (
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ A Z, area P n ⊆ A →
      (∀ i j, i ≤ n → j ≤ n → (P i j ∩ Z).Nonempty) →
      Layout Prod.fst Prod.snd (Torso.roads a b H A Z) (view P Z) n)) (tile : (
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ k, 2*k+3 ≤ n → Layout a b H (double P) k)) (enter : (
    ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {A Z T B : Set V}
      {p : Fin 4 → V}, Torso.Small a b H A Z → T ⊆ A → B ⊆ A → Tied a b H B →
      Set.range p ⊆ Z → exits a b H T B p → (B ∩ Z).Nonempty)) :
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
      {W : Drawing G.a G.b (Torso.ordinary G o) h} {p : Fin 4 → V} {Z : Set V},
      Torso.CompassData G o h W p → Torso.Core G o p Z →
      ∀ k, 2*k+4 ≤ h → Paired G o Z (double (raw W)) k := by
  intro E V _ G o h W p Z data core k high
  obtain ⟨base,sub,corner,off⟩ := rawLayout W data.large data.parity
  have old := tile base k (by omega)
  have inside := sub.trans data.inside
  have bound (i j) (hi : i ≤ k) (hj : j ≤ k) :
      double (raw W) i j ⊆ area (raw W) (h-1) := by
    rintro w ⟨x,y,_,hx,_,hy,hw⟩
    exact ⟨x,y,by omega,by omega,by omega,by omega,hw⟩
  have small : area (double (raw W)) k ⊆ {o}ᶜ := by
    rintro w ⟨i,j,_,hi,_,hj,hw⟩
    exact inside (bound i j hi hj hw)
  refine ⟨old,small,?_,proj old _ _ small ?_⟩
  · rw [data.rim]
    refine Set.disjoint_left.mpr fun w hw hmem ↦ ?_
    rcases hmem with eq | rim'
    · exact small hw eq
    obtain ⟨i,j,_,hi,_,hj,x,y,hx,hx',hy,hy',hxy⟩ := hw
    exact Set.disjoint_left.mp (off x y (by omega) (by omega) (by omega) (by omega)) hxy rim'
  intro i j hi hj
  exact enter core.small inside ((bound i j hi hj).trans inside) (old.tied i j hi hj) core.corners
    (four base p (fun i ↦ corner i _ (data.corners i)) (2*i+1) (2*j+1) (by omega) (by omega))

end GroupOptimization.DeltaModularIP.Shared.Rooms

end

/-! # Four disjoint exits force a retained vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open WallGraph

theorem entry :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {A Z T B : Set V}
      {p : Fin 4 → V}, Torso.Small a b H A Z → T ⊆ A → B ⊆ A → Tied a b H B →
      Set.range p ⊆ Z → exits a b H T B p → (B ∩ Z).Nonempty := by
  intro E V _ a b H A Z T B p small ta ba tied ends paths
  obtain ⟨D,apart,exits⟩ := paths
  by_contra miss
  have sub : B ⊆ A \ Z := fun x hx ↦ ⟨ba hx,fun hz ↦ miss ⟨x,hx,hz⟩⟩
  obtain ⟨U,reg,inc⟩ := (Torso.maximal a b H A Z).1 B sub
    ((exits 0).2.2.1.mono Set.inter_subset_right) tied
  have hit (i : Fin 4) : (D i ∩ Torso.fringe a b H Z U).Nonempty := by
    obtain ⟨dt,conn,⟨x,xd,xb⟩,last⟩ := exits i
    by_contra avoid
    have stay : D i ⊆ U := by
      apply conn.closed U xd (inc xb)
      intro v _ vu w wd edge
      exact reg.full v vu w ⟨ta (dt wd),fun wz ↦ avoid ⟨w,wd,wz,v,vu,edge⟩⟩ edge
    exact (reg.inside (stay last)).2 (ends (Set.mem_range_self i))
  let f (i : Fin 4) : Torso.fringe a b H Z U := ⟨(hit i).choose,(hit i).choose_spec.2⟩
  have mem (i : Fin 4) : (f i).val ∈ D i := (hit i).choose_spec.1
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
  have many : 4 ≤ (Torso.fringe a b H Z U).ncard := by
    simpa only [Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (many.trans (small U reg.inside reg.tied))

theorem both :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {A B : Set V},
      A.Nonempty → B.Nonempty → Disjoint A B → Tied a b H (A ∪ B) → touch a b H A B := by
  rintro E V a b H A B ⟨x,hx⟩ ⟨y,hy⟩ dis tied
  by_contra miss
  have stay : A ∪ B ⊆ A := by
    apply tied.closed A (Or.inl hx) hx
    intro v _ va w hw edge
    exact hw.resolve_right (fun wb ↦ miss ⟨v,va,w,wb,edge⟩)
  exact Set.disjoint_left.mp dis (stay (Or.inr hy)) hy

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # Projecting a layout to retained vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open WallGraph

private theorem union_tied {E V : Type} {a b : E → V} {H : Set E} {S T : Set V}
    (s : Tied a b H S) (t : Tied a b H T) (edge : touch a b H S T) :
    Tied a b H (S ∪ T) := by
  obtain ⟨x,hx,y,hy,hit⟩ := edge
  have tied := (s.adjoin hx hit).merge t ⟨y,Set.mem_insert _ _,hy⟩
  rwa [Set.insert_union,Set.insert_eq_of_mem (Set.mem_union_right S hy)] at tied

theorem project_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {A B : Set V},
      A.Nonempty → B.Nonempty → Disjoint A B → Tied a b H (A ∪ B) → touch a b H A B) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ A Z, area P n ⊆ A →
      (∀ i j, i ≤ n → j ≤ n → (P i j ∩ Z).Nonempty) →
      Layout Prod.fst Prod.snd (Torso.roads a b H A Z) (view P Z) n) := by
  intro both E V n a b H P layout A Z inside live
  have sub (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : P i j ⊆ A :=
    fun _ h ↦ inside ⟨i,j,Nat.zero_le _,hi,Nat.zero_le _,hj,h⟩
  have link (i j s t : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hs : s ≤ n) (ht : t ≤ n)
      (diff : i ≠ s ∨ j ≠ t) (edge : touch a b H (P i j) (P s t)) :
      touch Prod.fst Prod.snd (Torso.roads a b H A Z) (view P Z i j) (view P Z s t) := by
    apply both (live i j hi hj) (live s t hs ht)
    · apply Set.disjoint_left.mpr
      intro w h g
      obtain ⟨u,v⟩ := layout.apart i j s t hi hj hs ht w h.1 g.1
      exact diff.elim (fun ne ↦ ne u) (fun ne ↦ ne v)
    have tied := union_tied (layout.tied i j hi hj) (layout.tied s t hs ht) edge
    have result := Torso.trace a b H A Z _ (Set.union_subset (sub i j hi hj) (sub s t hs ht)) tied
    rwa [Set.union_inter_distrib_right] at result
  refine ⟨live,?_,?_,?_,?_⟩
  · exact fun i j hi hj ↦ Torso.trace a b H A Z _ (sub i j hi hj) (layout.tied i j hi hj)
  · exact fun i j s t hi hj hs ht w h g ↦ layout.apart i j s t hi hj hs ht w h.1 g.1
  · intro i j hi hj
    exact link i j (i+1) j hi.le hj hi hj (Or.inl (by omega)) (layout.across i j hi hj)
  intro i j hi hj
  exact link i j i (j+1) hi hj.le hi hj (Or.inr (by omega)) (layout.along i j hi hj)

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # Grouping a layout into disjoint two-by-two rectangles -/

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

theorem doubled :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ k, 2*k+3 ≤ n → Layout a b H (double P) k := by
  intro E V n a b H P layout k room
  have blocks (i j) (hi : i ≤ k) (hj : j ≤ k) :=
    rectangular layout (2*i+1) (2*j+1) (2*i+1+1) (2*j+1+1)
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun i j hi hj ↦ (blocks i j hi hj).1,fun i j hi hj ↦ (blocks i j hi hj).2,?_,?_,?_⟩
  · rintro i j s t hi hj hs ht w ⟨x,y,l,r,d,u,hw⟩ ⟨v,z,l',r',d',u',hw'⟩
    obtain ⟨ex,ey⟩ := layout.apart x y v z (by omega) (by omega) (by omega) (by omega) w hw hw'
    omega
  · intro i j hi hj
    obtain ⟨s,hs,t,ht,edge⟩ := layout.across (2*i+2) (2*j+1) (by omega) (by omega)
    exact ⟨s,⟨2*i+2,2*j+1,by omega,le_rfl,le_rfl,by omega,hs⟩,
      t,⟨2*i+2+1,2*j+1,by omega,by omega,le_rfl,by omega,ht⟩,edge⟩
  intro i j hi hj
  obtain ⟨s,hs,t,ht,edge⟩ := layout.along (2*i+1) (2*j+2) (by omega) (by omega)
  exact ⟨s,⟨2*i+1,2*j+2,le_rfl,by omega,by omega,le_rfl,hs⟩,
    t,⟨2*i+1,2*j+2+1,le_rfl,by omega,by omega,by omega,ht⟩,edge⟩

end GroupOptimization.DeltaModularIP.Shared.Rooms

/-! # The projected cells form a grid with the same indices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

theorem project :
    ∀ {E V : Type} {n : ℕ} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V},
      Layout a b H P n → ∀ A Z, area P n ⊆ A →
      (∀ i j, i ≤ n → j ≤ n → (P i j ∩ Z).Nonempty) →
      Layout Prod.fst Prod.snd (Torso.roads a b H A Z) (view P Z) n := project_of both

theorem prepare :
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
      {W : Drawing G.a G.b (Torso.ordinary G o) h} {p : Fin 4 → V} {Z : Set V},
      Torso.CompassData G o h W p → Torso.Core G o p Z →
      ∀ k, 2*k+4 ≤ h → Paired G o Z (double (raw W)) k := prepare_of project doubled entry

end GroupOptimization.DeltaModularIP.Shared.Rooms

end
