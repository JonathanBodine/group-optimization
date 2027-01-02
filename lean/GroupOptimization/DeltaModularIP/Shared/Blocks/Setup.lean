import GroupOptimization.DeltaModularIP.Shared.LiftGrid.Route

/-! # Adjoining the spoke contacts to consecutive rectangular blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

structure Tile (G : Scene E V) (o : V) (P : ℕ → ℕ → Set V)
    (r x y u v : ℕ) (B : Set V) : Prop where
  fits : Fits r x y u v
  sub : B ⊆ {o}ᶜ
  tied : Tied G.a G.b (Torso.ordinary G o) B
  contain : rect P x y u v ⊆ B
  onGrid : B ∩ area P r ⊆ rect P x y u v
  spoke : ∃ s ∈ B, Adj G.a G.b G.graph o s
  extra : ∃ S, Contact G o P r (x+1) (y+1) (u-1) (v-1) S ∧ B = rect P x y u v ∪ S

end GroupOptimization.DeltaModularIP.Shared.Blocks

end

/-! # Attaching contacts inside a rectangle preserves disjointness -/

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Rooms Rectangle LiftGrid

theorem make :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {x y u v}, Fits r x y u v → x+w+4 ≤ u → y+w+4 ≤ v →
      ∃ B, Tile G o P r x y u v B := by
  intro E V G o L P r w ground x y u v fit width height
  have bounds := fit
  unfold Fits at bounds
  have inner : Fits r (x+1) (y+1) (u-1) (v-1) := by unfold Fits; omega
  obtain ⟨S,contact⟩ := ground.mark inner (by omega) (by omega)
  have sub : middle P x y u v ⊆ rect P x y u v := by
    rintro z ⟨i,j,_,_,_,_,h⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩
  have tied := (rectangular ground.layout x y u v (by omega) (by omega) (by omega) (by omega)).2
  obtain ⟨z,hz,hit⟩ := contact.live
  refine ⟨rect P x y u v ∪ S,fit,Set.union_subset ((fit.sub P).trans ground.inside) contact.sub,
    tied.merge contact.tied ⟨z,sub hit,hz⟩,Set.subset_union_left,?_,?_,S,contact,rfl⟩
  · rintro z ⟨h|h,inArea⟩
    · exact h
    apply sub
    by_contra miss
    exact Set.disjoint_left.mp contact.miss h ⟨inArea,miss⟩
  obtain ⟨s,hs,edge⟩ := contact.spoke
  exact ⟨s,Or.inr hs,edge⟩

theorem apart_ok :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {x y u v x' y' u' v'} {B T : Set V},
      Tile G o P r x y u v B → Tile G o P r x' y' u' v' T →
      Rectangle.apart x y u v x' y' u' v' → Disjoint B T := by
  intro E V G o L P r w ground x y u v x' y' u' v' B T first second sep
  have off : Disjoint T (rect P x y u v) := by
    apply Set.disjoint_left.mpr
    intro z hz h
    obtain ⟨s,t,_,_,_,_,g⟩ := second.onGrid ⟨hz,first.fits.sub P h⟩
    obtain ⟨i,j,_,_,_,_,f⟩ := h
    have a := first.fits
    have b := second.fits
    unfold Fits at a b
    unfold apart at sep
    have := ground.layout.apart i j s t (by omega) (by omega) (by omega) (by omega) z f g
    omega
  obtain ⟨S,contact,eq⟩ := first.extra
  rw [eq,Set.disjoint_union_left]
  refine ⟨off.symm,Set.disjoint_left.mpr ?_⟩
  intro z hz ht
  have dis : Disjoint (S ∪ T) (border P x y u v) := by
    rw [Set.disjoint_union_left]
    have avoid : border P x y u v ⊆ outer P r (x+1) (y+1) (u-1) (v-1) :=
      fun _ h ↦ ⟨first.fits.sub P h.1,h.2⟩
    exact ⟨contact.miss.mono_right avoid,off.mono_right Set.sdiff_subset⟩
  have bounds := second.fits
  unfold Fits at bounds
  obtain ⟨p,hp⟩ := (rectangular ground.layout x' y' u' v'
    (by omega) (by omega) (by omega) (by omega)).1
  have tp := second.contain hp
  have stop := ground.stop first.fits (S ∪ T) (Set.union_subset contact.sub second.sub)
    (contact.tied.merge second.tied ⟨z,hz,ht⟩) dis
    ⟨p,Or.inr tp,Or.inr ⟨second.fits.sub P hp,Set.disjoint_left.mp off tp⟩⟩
  obtain ⟨q,hq,hit⟩ := contact.live
  exact Set.disjoint_left.mp stop (Or.inl hq) hit

end GroupOptimization.DeltaModularIP.Shared.Blocks

/-! # A concentric family of separators around the top contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

def low (L : Set V) (P : ℕ → ℕ → Set V) (r k : ℕ) :=
  L ∪ rect P 0 0 r k

def guard (P : ℕ → ℕ → Set V) (r k i : ℕ) :=
  border P (k+i) (k+i) (r-i) (r-i)

def core (P : ℕ → ℕ → Set V) (r k i : ℕ) :=
  middle P (k+i) (k+i) (r-i) (r-i)

def rest (P : ℕ → ℕ → Set V) (r k i : ℕ) :=
  outer P r (k+i) (k+i) (r-i) (r-i)

end GroupOptimization.DeltaModularIP.Shared.Blocks

end

/-! # Connected perimeters and their nested interiors -/

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open WallGraph Rooms Rectangle

private theorem frame_union {E V : Type} {a b : E → V} {H : Set E} {Q : Fin 4 → Set V}
    (frame : Sectors.Frame a b H Q) : (⋃ i, Q i).Nonempty ∧ Tied a b H (⋃ i, Q i) := by
  obtain ⟨z,hz,_⟩ := frame.link 0
  refine ⟨⟨z,Set.mem_iUnion.mpr ⟨0,hz⟩⟩,?_⟩
  intro w eq
  have same (i) : ∀ x ∈ Q i, w z = w x := by
    induction i using Fin.induction with
    | zero =>
      exact frame.tied 0 w (fun x hx y hy ↦ eq x (Set.mem_iUnion.mpr ⟨0,hx⟩)
        y (Set.mem_iUnion.mpr ⟨0,hy⟩)) z hz
    | succ i ih =>
      have link := frame.link i.castSucc
      rw [show finRotate 4 i.castSucc = i.succ by simp] at link
      obtain ⟨p,hp,q,hq,edge⟩ := link
      intro x hx
      calc
        w z = w p := ih p hp
        _ = w q := eq p (Set.mem_iUnion.mpr ⟨_,hp⟩) q (Set.mem_iUnion.mpr ⟨_,hq⟩) edge
        _ = w x := frame.tied i.succ w (fun u hu v hv ↦
          eq u (Set.mem_iUnion.mpr ⟨_,hu⟩) v (Set.mem_iUnion.mpr ⟨_,hv⟩)) q hq x hx
  intro x hx y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact (same i x hi).symm.trans (same j y hj)

theorem bands :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {k l}, k+2*l+2 ≤ r →
      ∀ i, 0 < i → i ≤ l →
      Fits r (k+i) (k+i) (r-i) (r-i) ∧
      guard P r k i ⊆ area P r ∧ (guard P r k i).Nonempty ∧
      Tied G.a G.b (Torso.ordinary G o) (guard P r k i) ∧
      Fences.seeds (low L P r k) (guard P r k) i ⊆ L ∪ rest P r k i ∧
      core P r k l ⊆ core P r k i ∧
      ∀ j, i < j → j ≤ l → guard P r k j ⊆ core P r k i := by
  intro E V G o L P r w ground k l room i pos il
  have fit : Fits r (k+i) (k+i) (r-i) (r-i) := by
    unfold Fits
    omega
  obtain ⟨frame,eq⟩ := sides_ok ground.layout fit
  have tied := frame_union frame
  rw [eq] at tied
  have within (j) : guard P r k j ⊆ area P r := by
    rintro z ⟨⟨x,y,_,xu,_,yv,hit⟩,_⟩
    exact ⟨x,y,by omega,by omega,by omega,by omega,hit⟩
  refine ⟨fit,within i,tied.1,tied.2,?_,?_,?_⟩
  · rintro z ((hz|⟨x,y,x0,xr,y0,yk,hit⟩)|⟨j,_,ji,hj⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨⟨x,y,x0,xr,y0,by omega,hit⟩,?_⟩
      rintro ⟨s,t,_,sr,kt,tr,hit'⟩
      have := ground.layout.apart x y s t xr (by omega) (by omega) (by omega) z hit hit'
      omega
    refine Or.inr ⟨within j hj,?_⟩
    rintro ⟨x,y,kx,xr,ky,yr,hit⟩
    exact hj.2 ⟨x,y,by omega,by omega,by omega,by omega,hit⟩
  · rintro z ⟨x,y,kx,xr,ky,yr,hit⟩
    exact ⟨x,y,by omega,by omega,by omega,by omega,hit⟩
  rintro j ij jl z ⟨⟨x,y,kx,xr,ky,yr,hit⟩,_⟩
  exact ⟨x,y,by omega,by omega,by omega,by omega,hit⟩

end GroupOptimization.DeltaModularIP.Shared.Blocks

/-! # An array of blocks and the vertical approach columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

def base (k l : ℕ) := k+l+1

def pos (b w i : ℕ) := b + (w+5)*i

def last (b w i : ℕ) := pos b w i + w+4

def length (n k w : ℕ) :=
  last (base k (3*(n+1))) w n + 3*(n+1)+1

structure Table (G : Scene E V) (o : V) (P Q : ℕ → ℕ → Set V) (r b w n : ℕ) : Prop where
  tile : ∀ i j, i ≤ n → j ≤ n → Tile G o P r
    (pos b w i) (pos b w j) (last b w i) (last b w j) (Q i j)

end GroupOptimization.DeltaModularIP.Shared.Blocks

end

/-! # Tiling by consecutive blocks with a private spoke contact in each -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

variable {b : ℕ}

theorem gap (b w i : ℕ) : last b w i + 1 = pos b w (i+1) := by
  simp only [last,pos,Nat.mul_succ]
  omega

theorem before (b w : ℕ) {i j : ℕ} (h : i < j) : last b w i < pos b w j := by
  rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,gap]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem tableExists :
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ n b, 0 < b → last b w n < r →
      ∃ Q, Table G o P Q r b w n := by
  intro E V G o L P r w ground n b hb big
  have endAt (i) (hi : i ≤ n) : last b w i < r := by
    unfold last pos at big ⊢
    have le := Nat.mul_le_mul_left (w+5) hi
    omega
  have all (i j : ℕ) : ∃ B, i ≤ n → j ≤ n →
      Tile G o P r (pos b w i) (pos b w j) (last b w i) (last b w j) B := by
    by_cases h : i ≤ n ∧ j ≤ n
    · have fit : Fits r (pos b w i) (pos b w j) (last b w i) (last b w j) := by
        refine ⟨?_,?_,?_,?_,endAt _ h.1,endAt _ h.2⟩ <;> simp only [last,pos] <;> omega
      obtain ⟨B,ok⟩ := make ground fit le_rfl le_rfl
      exact ⟨B,fun _ _ ↦ ok⟩
    exact ⟨∅,fun hi hj ↦ (h ⟨hi,hj⟩).elim⟩
  choose Q hQ using all
  exact ⟨Q,⟨hQ⟩⟩

theorem tableLayout :
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {n b} {Q}, Table G o P Q r b w n →
      Layout G.a G.b (Torso.ordinary G o) Q n := by
  intro E V G o L P r w ground n b Q tab
  have contain (i j) (hi : i ≤ n) (hj : j ≤ n) {x y : ℕ} (hx : pos b w i ≤ x)
      (hx' : x ≤ last b w i) (hy : pos b w j ≤ y) (hy' : y ≤ last b w j) : P x y ⊆ Q i j :=
    fun _ hw ↦ (tab.tile i j hi hj).contain ⟨x,y,hx,hx',hy,hy',hw⟩
  have le (i) : pos b w i ≤ last b w i := by unfold last; omega
  refine ⟨?_,fun i j hi hj ↦ (tab.tile i j hi hj).tied,?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨x,hx,_⟩ := (tab.tile i j hi hj).spoke
    exact ⟨x,hx⟩
  · intro i j s t hi hj hs ht x hx hy
    have good : ¬ Rectangle.apart (pos b w i) (pos b w j) (last b w i) (last b w j)
        (pos b w s) (pos b w t) (last b w s) (last b w t) :=
      fun h ↦ Set.disjoint_left.mp
        (apart_ok ground (tab.tile i j hi hj) (tab.tile s t hs ht) h) hx hy
    exact ⟨le_antisymm (le_of_not_gt fun h ↦ good (.inr (.inr (.inl (before b w h)))))
      (le_of_not_gt fun h ↦ good (.inl (before b w h))),
      le_antisymm (le_of_not_gt fun h ↦ good (.inr (.inr (.inr (before b w h)))))
        (le_of_not_gt fun h ↦ good (.inr (.inl (before b w h))))⟩
  · intro i j hi hj
    obtain ⟨_,_,_,_,hx,hy⟩ := (tab.tile i j hi.le hj).fits
    have step := ground.layout.across _ _ hx ((le j).trans hy.le)
    rw [gap] at step
    obtain ⟨x,hx',y,hy',adj⟩ := step
    exact ⟨x,contain i j hi.le hj (le i) le_rfl le_rfl (le j) hx',
      y,contain (i+1) j hi hj le_rfl (le _) le_rfl (le _) hy',adj⟩
  intro i j hi hj
  obtain ⟨_,_,_,_,hx,hy⟩ := (tab.tile i j hi hj.le).fits
  have step := ground.layout.along _ _ ((le i).trans hx.le) hy
  rw [gap] at step
  obtain ⟨x,hx',y,hy',adj⟩ := step
  exact ⟨x,contain i j hi hj.le le_rfl (le i) (le j) le_rfl hx',
    y,contain i (j+1) hi hj le_rfl (le _) le_rfl (le _) hy',adj⟩

end GroupOptimization.DeltaModularIP.Shared.Blocks

end

/-! # Disjoint approach columns ending at the first row of tiles -/

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Rooms WallGraph

theorem approaches :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {n b} {Q}, 0 < b → Table G o P Q r b w n →
      Layout G.a G.b (Torso.ordinary G o) Q n → ∀ k,
      ∃ (t : Fin (n+1) → V) (D : Fin (n+1) → Set V),
        Fences.Arrivals G.a G.b (Torso.ordinary G o) (low L P r k) (area Q n) t D ∧
          ∀ i, t i ∈ Q i.val 0 := by
  intro E V G o L P r w ground n b Q posB table _ k
  let x (i : Fin (n+1)) := pos b w i.val
  have tile (i : Fin (n+1)) :=
    table.tile i.val 0 (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _)
  have pos0 : pos b w 0 = b := by simp [pos]
  have bound (i) : x i ≤ r := by
    have h := (tile i).fits.2.2.2.2.1
    unfold last at h
    unfold x
    omega
  have br : b ≤ r := by
    have h := (tile 0).fits.2.2.2.2.2
    unfold last at h
    omega
  have step (i) : touch G.a G.b (Torso.ordinary G o) (P (x i) (b-1)) (P (x i) b) := by
    have h := ground.layout.along (x i) (b-1) (bound i) (by omega)
    rwa [Nat.sub_add_cancel posB] at h
  choose s hs t ht edge using step
  let C (i) := rect P (x i) 0 (x i) (b-1)
  let D (i) := insert (t i) (C i)
  have col (i) (z) (hz : z ∈ D i) : ∃ j, j ≤ b ∧ z ∈ P (x i) j := by
    rcases hz with rfl | ⟨l,j,xl,lx,_,jb,h⟩
    · exact ⟨b,le_rfl,ht i⟩
    exact ⟨j,by omega,le_antisymm lx xl ▸ h⟩
  have endAt (i) : t i ∈ Q i.val 0 := by
    apply (tile i).contain
    refine ⟨x i,b,le_rfl,?_,pos0.le,?_,ht i⟩
    · unfold last x
      omega
    unfold last
    omega
  refine ⟨t,D,⟨?_,?_,?_,?_,?_⟩,endAt⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨l,hl,pl⟩ := col i z hi
    obtain ⟨m,hm,pm⟩ := col j z hj
    have eq := (ground.layout.apart _ _ _ _ (bound i) (hl.trans br) (bound j)
      (hm.trans br) z pl pm).1
    exact ne (Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0 < w+5 by omega)
      (Nat.add_left_cancel eq)))
  · intro i
    have tied := (rectangular ground.layout (x i) 0 (x i) (b-1)
      le_rfl (bound i) (Nat.zero_le _) (by omega)).2
    exact tied.adjoin ⟨x i,b-1,le_rfl,le_rfl,Nat.zero_le _,le_rfl,hs i⟩ (edge i)
  · intro i
    obtain ⟨z,hz⟩ := ground.layout.live _ _ (bound i) (Nat.zero_le _)
    exact ⟨z,Or.inr ⟨x i,0,le_rfl,le_rfl,le_rfl,Nat.zero_le _,hz⟩,
      Or.inr ⟨x i,0,Nat.zero_le _,bound i,le_rfl,Nat.zero_le _,hz⟩⟩
  · intro i
    exact ⟨Set.mem_insert _ _,i.val,0,Nat.zero_le _,Nat.le_of_lt_succ i.isLt,
      le_rfl,Nat.zero_le _,endAt i⟩
  rintro i z ⟨hit,l,j,_,ln,_,jn,hq⟩
  rcases hit with eq | ⟨u,v,_,ux,_,vb,hp⟩
  · exact eq
  have tile' := table.tile l j ln jn
  have ur := ux.trans (bound i)
  have vr : v ≤ r := by omega
  obtain ⟨a,c,_,au,jc,cv,g⟩ := tile'.onGrid
    ⟨hq,u,v,Nat.zero_le _,ur,Nat.zero_le _,vr,hp⟩
  have eq := (ground.layout.apart u v a c ur vr
    (au.trans tile'.fits.2.2.2.2.1.le) (cv.trans tile'.fits.2.2.2.2.2.le) z hp g).2
  unfold pos at jc
  omega

end GroupOptimization.DeltaModularIP.Shared.Blocks

/-! # Fitting a table of blocks inside the innermost separator -/

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Rooms

theorem setup_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ n b, 0 < b → last b w n < r →
      ∃ Q, Table G o P Q r b w n) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {n b} {Q}, Table G o P Q r b w n →
      Layout G.a G.b (Torso.ordinary G o) Q n) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {k l} {Y : Set V}, 0 < l → k+2*l+2 ≤ r →
      Y ⊆ {o}ᶜ → Tied G.a G.b (Torso.ordinary G o) Y →
      (Y ∩ area P r).Nonempty → Y ∩ area P r ⊆ core P r k l →
      Fences.Chain G.a G.b (Torso.ordinary G o) {o}ᶜ (low L P r k) Y (guard P r k) l) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {n b} {Q}, 0 < b → Table G o P Q r b w n →
      Layout G.a G.b (Torso.ordinary G o) Q n → ∀ k,
      ∃ (t : Fin (n+1) → V) (D : Fin (n+1) → Set V),
        Fences.Arrivals G.a G.b (Torso.ordinary G o) (low L P r k) (area Q n) t D ∧
          ∀ i, t i ∈ Q i.val 0) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {n k}, k ≤ n → length n k w ≤ r →
      ∃ Q, Fences.Setup G o (low L P r k) (guard P r k) Q n k) := by
  intro build layout chain approach E V G o L P r w ground n k kn room
  let l := 3*(n+1)
  let b := base k l
  change last b w n + l + 1 ≤ r at room
  have bp : 0 < b := by unfold b base; omega
  have space : k + 2*l + 2 ≤ r := by
    unfold last pos b base at room
    omega
  have bounds (i : ℕ) (hi : i ≤ n) :
      k+l+1 ≤ pos b w i ∧ last b w i ≤ r-l-1 := by
    have := Nat.mul_le_mul_left (w+5) hi
    unfold last pos b base at room ⊢
    omega
  obtain ⟨Q,table⟩ := build ground n b bp (by omega)
  have grid := layout ground table
  refine ⟨Q,?_,ground.rim.trans (Set.insert_subset_insert Set.subset_union_left),
    ?_,kn,grid,fun i hi ↦ (table.tile i 0 hi (Nat.zero_le _)).spoke,
    approach ground bp table grid k⟩
  · apply chain ground (show 0 < l by unfold l; omega) space
    · rintro z ⟨i,j,_,hi,_,hj,hz⟩
      exact (table.tile i j hi hj).sub hz
    · exact (rectangular grid 0 0 n n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl).2
    · have tile := table.tile 0 0 (Nat.zero_le _) (Nat.zero_le _)
      obtain ⟨_,_,xu,yv,ur,vr⟩ := tile.fits
      obtain ⟨z,hz⟩ := ground.layout.live (pos b w 0) (pos b w 0) (by omega) (by omega)
      have mem : z ∈ Q 0 0 :=
        tile.contain ⟨_,_,le_rfl,by omega,le_rfl,by omega,hz⟩
      exact ⟨z,⟨0,0,le_rfl,Nat.zero_le _,le_rfl,Nat.zero_le _,mem⟩,
        _,_,Nat.zero_le _,by omega,Nat.zero_le _,by omega,hz⟩
    rintro z ⟨⟨i,j,_,hi,_,hj,hz⟩,old⟩
    obtain ⟨x,y,xl,xr,yl,yr,h⟩ := (table.tile i j hi hj).onGrid ⟨hz,old⟩
    exact ⟨x,y,(bounds i hi).1.trans xl,xr.trans (bounds i hi).2,
      (bounds j hj).1.trans yl,yr.trans (bounds j hj).2,h⟩
  apply Tiers.transfer (square ground.layout 0 0 k (by omega) (by omega)) _
    (fun _ _ _ _ _ edge ↦ edge)
  rintro z ⟨i,j,_,hi,_,hj,hz⟩
  exact Or.inr ⟨i,j,Nat.zero_le _,by omega,Nat.zero_le _,by omega,hz⟩

end GroupOptimization.DeltaModularIP.Shared.Blocks

/-! # The concentric guards separate the two terminal sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Rooms WallGraph

theorem chain_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {k l}, k+2*l+2 ≤ r →
      ∀ i, 0 < i → i ≤ l →
      Fits r (k+i) (k+i) (r-i) (r-i) ∧
      guard P r k i ⊆ area P r ∧ (guard P r k i).Nonempty ∧
      Tied G.a G.b (Torso.ordinary G o) (guard P r k i) ∧
      Fences.seeds (low L P r k) (guard P r k) i ⊆ L ∪ rest P r k i ∧
      core P r k l ⊆ core P r k i ∧
      ∀ j, i < j → j ≤ l → guard P r k j ⊆ core P r k i) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rectangle LiftGrid in
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {k l} {Y : Set V}, 0 < l → k+2*l+2 ≤ r →
      Y ⊆ {o}ᶜ → Tied G.a G.b (Torso.ordinary G o) Y →
      (Y ∩ area P r).Nonempty → Y ∩ area P r ⊆ core P r k l →
      Fences.Chain G.a G.b (Torso.ordinary G o) {o}ᶜ (low L P r k) Y (guard P r k) l) := by
  rintro bands E V G o L P r w ground k l Y pos large sub conn ⟨z,hz,za⟩ inside
  have info := bands ground large
  have off (i) (hi : 0 < i) (il : i ≤ l) : Disjoint Y (guard P r k i) := by
    obtain ⟨_,areaSub,_,_,_,incl,_⟩ := info i hi il
    exact Set.disjoint_left.mpr fun _ hy hg ↦ hg.2 (incl (inside ⟨hy,areaSub hg⟩))
  refine ⟨?_,sub,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,seeds,_⟩ := info 1 (by omega) pos
    intro v hv
    rcases seeds (Or.inl hv) with h | h
    · exact ground.low h
    exact ground.inside h.1
  · intro i hi il
    obtain ⟨_,areaSub,live,tied,_⟩ := info i hi il
    exact ⟨areaSub.trans ground.inside,live,tied⟩
  · intro i hi il
    obtain ⟨_,areaSub,_,_,seeds,_⟩ := info i hi il
    apply Set.disjoint_left.mpr
    intro v hv hg
    rcases seeds hv with h | h
    · exact Set.disjoint_left.mp ground.off h (areaSub hg)
    exact h.2 hg.1
  · intro i hi il
    obtain ⟨_,_,_,_,_,_,later⟩ := info i hi il
    apply Set.disjoint_left.mpr
    rintro v (hy|⟨j,ij,jl,hj⟩) hg
    · exact Set.disjoint_left.mp (off i hi il) hy hg
    exact hg.2 (later j ij jl hj)
  rintro i hi il S su tied miss ⟨x,hx,hs⟩
  obtain ⟨fits,_,_,_,seeds,incl,later⟩ := info i hi il
  apply Set.disjoint_left.mpr
  rintro v hv (hy|⟨j,ij,jl,hj⟩)
  · have dis := ground.stop fits (S ∪ Y) (Set.union_subset su sub)
      (tied.merge conn ⟨v,hv,hy⟩) (Set.disjoint_union_left.mpr ⟨miss,off i hi il⟩)
      ⟨x,Or.inl hx,seeds hs⟩
    exact Set.disjoint_left.mp dis (Or.inr hz) (incl (inside ⟨hz,za⟩))
  exact Set.disjoint_left.mp (ground.stop fits S su tied miss ⟨x,hx,seeds hs⟩)
    hv (later j ij jl hj)

end GroupOptimization.DeltaModularIP.Shared.Blocks

/-! # The spoke alternative and the two wall configurations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

theorem chain :
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {k l} {Y : Set V}, 0 < l → k+2*l+2 ≤ r →
      Y ⊆ {o}ᶜ → Tied G.a G.b (Torso.ordinary G o) Y →
      (Y ∩ area P r).Nonempty → Y ∩ area P r ⊆ core P r k l →
      Fences.Chain G.a G.b (Torso.ordinary G o) {o}ᶜ (low L P r k) Y (guard P r k) l := chain_of bands

theorem setup :
    ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
      Ground G o L P r w → ∀ {n k}, k ≤ n → length n k w ≤ r →
      ∃ Q, Fences.Setup G o (low L P r k) (guard P r k) Q n k := setup_of tableExists tableLayout chain approaches

theorem dense : Dense := by
  intro N k w
  refine ⟨length (max N k) k w,?_⟩
  intro E V _ _ G o L P ground
  obtain ⟨Q,prepared⟩ := setup ground (le_max_right N k) le_rfl
  exact Fences.place prepared (le_max_left N k)

theorem configurations : Torso.Config := LiftGrid.finish dense

end GroupOptimization.DeltaModularIP.Shared.Blocks

end
