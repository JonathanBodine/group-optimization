import GroupOptimization.DeltaModularIP.Shared.Fences.Assign

/-! # Adding all omitted components incident with a retained set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

def bulk (a b : E → V) (H : Set E) (U Z X : Set V) :=
  X ∪ {v | ∃ T, Torso.Region a b H U Z T ∧
    (Torso.fringe a b H Z T ∩ X).Nonempty ∧ v ∈ T}

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

end

/-! # Separation and spoke contacts in the original wall array -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

def blocks (a b : E → V) (H : Set E) (U X Y R : Set V) :=
  ∀ S ⊆ U, Tied a b H S → Disjoint S R → (S ∩ X).Nonempty → Disjoint S Y

structure Contact (G : Scene E V) (o : V) (P : ℕ → ℕ → Set V)
    (n x y u v : ℕ) (S : Set V) : Prop where
  sub : S ⊆ {o}ᶜ
  tied : Tied G.a G.b (Torso.ordinary G o) S
  live : (S ∩ rect P x y u v).Nonempty
  miss : Disjoint S (outer P n x y u v)
  spoke : ∃ w ∈ S, Adj G.a G.b G.graph o w

structure Ground (G : Scene E V) (o : V) (L : Set V)
    (P : ℕ → ℕ → Set V) (n w : ℕ) : Prop where
  layout : Layout G.a G.b (Torso.ordinary G o) P n
  low : L ⊆ {o}ᶜ
  rim : G.rim ⊆ insert o L
  inside : area P n ⊆ {o}ᶜ
  off : Disjoint L (area P n)
  stop : ∀ {x y u v}, Fits n x y u v →
    blocks G.a G.b (Torso.ordinary G o) {o}ᶜ (L ∪ outer P n x y u v)
      (middle P x y u v) (border P x y u v)
  mark : ∀ {x y u v}, Fits n x y u v → x+w ≤ u → y+w ≤ v →
    ∃ S, Contact G o P n x y u v S

def roads (G : Scene E V) (o : V) (Z : Set V) :=
  Torso.roads G.a G.b (Torso.ordinary G o) {o}ᶜ Z

structure Rim (G : Scene E V) (o : V) (L : Set V) (p : Fin 4 → V)
    (P : ℕ → ℕ → Set V) (n : ℕ) : Prop where
  low : L ⊆ {o}ᶜ
  rim : G.rim ⊆ insert o L
  off : Disjoint L (area P n)
  corners : Set.range p ⊆ L
  tied : Tied G.a G.b (Torso.ordinary G o) L

structure Sheet [Fintype V] (G : Scene E V) (o : V) (L Z : Set V) (p : Fin 4 → V)
    (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V) (n : ℕ) : Prop where
  rim : Rim G o L p P n
  core : Torso.Core G o p Z
  pair : Paired G o Z P n
  tab : ArrayData Prod.fst Prod.snd (roads G o Z) p c d q Z (Rooms.view P Z) n

def Zone (G : Scene E V) (o : V) (Z : Set V) (p : Fin 4 → V)
    (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V) (n x y u v : ℕ)
    (R A : Set V) :=
  Window Prod.fst Prod.snd (roads G o Z) p c d q Z (Rooms.view P Z) n x y u v R A

structure Anchor (G : Scene E V) (o : V) (Z A R S : Set V) : Prop where
  low : S ⊆ {o}ᶜ
  tied : Tied G.a G.b (Torso.ordinary G o) S
  hit : (S ∩ Z).Nonempty
  miss : Disjoint (S ∩ Z) (A ∪ R)

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

end

/-! # Lifting a connected retained set together with all incident regions -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open WallGraph Torso

theorem enlarge :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms Rectangle in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U Z X : Set V),
      Z ⊆ U → X ⊆ Z → Tied Prod.fst Prod.snd (Torso.roads a b H U Z) X →
      let B := bulk a b H U Z X
      B ⊆ U ∧ B ∩ Z = X ∧ Tied a b H B := by
  intro E V a b H U Z X zu xz tied B
  refine ⟨?_,Set.Subset.antisymm ?_ (fun _ hx ↦ ⟨Or.inl hx,xz hx⟩),?_⟩
  · rintro x (hx | ⟨T,reg,_,h⟩)
    · exact zu (xz hx)
    exact (reg.inside h).1
  · rintro x ⟨hx | ⟨T,reg,_,h⟩,hz⟩
    · exact hx
    exact ((reg.inside h).2 hz).elim
  have sub : expand a b H U Z X ⊆ B := by
    rintro x (hx | ⟨T,reg,⟨p,hp,_⟩,h⟩)
    · exact Or.inl hx
    exact Or.inr ⟨T,reg,⟨p,hp.2,hp.1⟩,h⟩
  intro w flat x hx y hy
  have link (v) (hv : v ∈ B) : ∃ p ∈ X, w v = w p := by
    rcases hv with h | ⟨T,reg,hit,h⟩
    · exact ⟨v,h,rfl⟩
    have inside : T ⊆ B := fun _ hu ↦ Or.inr ⟨T,reg,hit,hu⟩
    obtain ⟨p,⟨_,u,hu,edge⟩,hp⟩ := hit
    have eq := reg.tied w (fun i hi j hj ↦ flat i (inside hi) j (inside hj)) v h u hu
    exact ⟨p,hp,eq.trans (flat u (inside hu) p (Or.inl hp) edge)⟩
  obtain ⟨p,hp,xp⟩ := link x hx
  obtain ⟨q,hq,yq⟩ := link y hy
  have conn := (Torso.lift a b H U Z X zu xz tied).2.2
  have eq := conn w (fun i hi j hj ↦ flat i (sub hi) j (sub hj)) p (Or.inl hp) q (Or.inl hq)
  exact xp.trans (eq.trans yq.symm)

theorem touching :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms Rectangle in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U Z X S : Set V),
      Z ⊆ U → X ⊆ Z → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
      (S ∩ bulk a b H U Z X).Nonempty →
      (S ∩ Z ∩ X).Nonempty ∨ touch Prod.fst Prod.snd (Torso.roads a b H U Z) (S ∩ Z) X := by
  rintro E V a b H U Z X S _ xz su tied ⟨z,hz,zz⟩ ⟨v,hv,h | ⟨T,reg,⟨x,xf,hx⟩,vt⟩⟩
  · exact Or.inl ⟨v,⟨hv,xz h⟩,h⟩
  have exit : (S ∩ fringe a b H Z T).Nonempty := by
    by_contra miss
    have all : S ⊆ T := by
      apply tied.closed T hv vt
      intro i _ hi j hj edge
      refine reg.full i hi j ⟨su hj,?_⟩ edge
      exact fun h ↦ miss ⟨j,hj,h,i,hi,edge⟩
    exact (reg.inside (all hz)).2 zz
  obtain ⟨y,hy,yf⟩ := exit
  by_cases eq : y = x
  · exact Or.inl ⟨y,⟨hy,yf.1⟩,eq.symm ▸ hx⟩
  exact Or.inr ⟨y,⟨hy,yf.1⟩,x,hx,(y,x),⟨yf.1,xf.1,eq,Or.inr ⟨T,reg,yf,xf⟩⟩,Or.inl ⟨rfl,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # Avoiding enlarged interiors and locating a contact with the apex -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

theorem safe_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rooms Rectangle in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U Z X S : Set V),
      Z ⊆ U → X ⊆ Z → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
      (S ∩ bulk a b H U Z X).Nonempty →
      (S ∩ Z ∩ X).Nonempty ∨ touch Prod.fst Prod.snd (Torso.roads a b H U Z) (S ∩ Z) X) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rooms Rectangle in
    ∀ {E V F : Type} {a b : E → V} {H : Set E} {U Z X S : Set V}
      {m k : ℕ} {p : Fin (m+1) → V} {c d : V × V → F} {q : Fin (m+1) → F}
      {P : ℕ → ℕ → Set V} {x y u v : ℕ} {R A : Set V},
      Window Prod.fst Prod.snd (Torso.roads a b H U Z) p c d q Z P k x y u v R A →
      Z ⊆ U → X ⊆ A → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
      Disjoint (S ∩ Z) (A ∪ R) → Disjoint S (bulk a b H U Z X)) := by
  intro touch E V F a b H U Z X S m k p c d q P x y u v R A win zu xa su tied hit off
  obtain ⟨_,z,_,_,rfl,page⟩ := win.page
  obtain ⟨fr,ends,_,_⟩ := Carve.attach page.row page.col page.reg
  apply Set.disjoint_left.mpr
  intro w hw hb
  rcases touch a b H U Z X S zu (xa.trans win.sub) su tied hit ⟨w,hw,hb⟩ with
    ⟨s,hs,hx⟩ | ⟨s,hs,t,ht,e,he,edge⟩
  · exact Set.disjoint_left.mp off hs (Or.inl (xa hx))
  apply Set.disjoint_left.mp off hs
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (ends (fr ⟨he,Or.inr (xa ht)⟩)).2.1
  exact (ends (fr ⟨he,Or.inl (xa ht)⟩)).2.2

theorem dirty :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery Rooms Rectangle in
    ∀ {E V : Type} {G : Scene E V} {o : V} {Z X B : Set V},
      let H := Torso.ordinary G o
      ¬ Torso.Clean G H {o}ᶜ Z X → bulk G.a G.b H {o}ᶜ Z X ⊆ B →
      B ⊆ {o}ᶜ → Disjoint B G.rim → ∃ w ∈ B, Adj G.a G.b G.graph o w := by
  intro E V G o Z X B H notClean sub off rim
  by_contra miss
  have clean : Disjoint B (Torso.mark G H) := by
    apply Set.disjoint_left.mpr
    rintro w hw (hr | ⟨e,⟨he,ne⟩,rfl⟩ | ⟨e,⟨he,ne⟩,rfl⟩)
    · exact Set.disjoint_left.mp rim hw hr
    · have eq : G.b e = o := by
        by_contra no
        exact ne ⟨he,off hw,no⟩
      exact miss ⟨_,hw,e,he,Or.inr ⟨rfl,eq⟩⟩
    have eq : G.a e = o := by
      by_contra no
      exact ne ⟨he,no,off hw⟩
    exact miss ⟨_,hw,e,he,Or.inl ⟨eq,rfl⟩⟩
  apply notClean
  refine ⟨clean.mono_left (fun _ hx ↦ sub (Or.inl hx)),fun T ↦ clean.mono_left ?_⟩
  exact fun _ ht ↦ sub (Or.inr ⟨T.val,T.property.1,T.property.2,ht⟩)

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # A prepared array and the two possibilities for the marked regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

def pitch (N k : ℕ) := roomSize N k + 4

def Dense : Prop :=
  ∀ N k w : ℕ, ∃ n, ∀ {E V : Type} [Fintype E] [Fintype V] {G : Scene E V} {o : V}
    {L : Set V} {P : ℕ → ℕ → Set V}, Ground G o L P n w → Torso.Levels G N k

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

end

/-! # Locating a subarray simultaneously in the original and retained graphs -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Rooms Rectangle WallGraph

theorem shrink :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {G : Scene E V} {o : V} {p : Fin 4 → V} {L Z : Set V}
      {P : ℕ → ℕ → Set V} {n : ℕ}, Rim G o L p P n → Paired G o Z P n →
      ∀ x k, x+k ≤ n → Rim G o L p (shift P x 0) k ∧ Paired G o Z (shift P x 0) k := by
  intro E V G o p L Z P n rim pair x k bound
  obtain ⟨old,eq⟩ := Rectangle.move pair.old x 0 k bound (by omega)
  have sub : area (shift P x 0) k ⊆ area P n := by
    rw [eq]
    rintro v ⟨i,j,_,_,_,_,h⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩
  exact ⟨⟨rim.low,rim.rim,rim.off.mono_right sub,rim.corners,rim.tied⟩,
    old,sub.trans pair.inside,pair.dis.mono_left sub,
    (Rectangle.move pair.new x 0 k bound (by omega)).1⟩

theorem start_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
      {W : Drawing G.a G.b (Torso.ordinary G o) h},
      Torso.CompassData G o h W p → ∀ n, 2*n+4 ≤ h →
      ∃ L, Rim G o L p (double (raw W)) n) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
      {W : Drawing G.a G.b (Torso.ordinary G o) h} {Z : Set V},
      Torso.CompassData G o h W p → Torso.Core G o p Z → ∀ n, 4*n+8 ≤ h →
      ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (L : Set V)
        (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V),
        Sheet G o L Z p c d q P n) := by
  intro rimArray E V _ G o h p W Z data core n large
  have bound : 2*(2*n+2)+4 ≤ h := by omega
  obtain ⟨L,rim⟩ := rimArray data (2*n+2) bound
  have pair := prepare data core (2*n+2) bound
  obtain ⟨F,fin,live,c,d,q,disk⟩ := (Faces.realize data core).1
  have ends : vertices Prod.fst Prod.snd (roads G o Z) ⊆ Z := by
    rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact he.1
    exact he.2.1
  let P := double (raw W)
  have sub : area (view P Z) (2*n+2) ⊆ area P (2*n+2) ∩ Z := by
    rintro w ⟨i,j,l,r,t,b,hw,hz⟩
    exact ⟨⟨i,j,l,r,t,b,hw⟩,hz⟩
  have dis := rim.off.symm.mono (sub.trans Set.inter_subset_left) rim.corners
  obtain ⟨x,hx,tab⟩ := locate (m := 3) (k := n) pair.new ends (feed core.four)
    (sub.trans Set.inter_subset_right) dis disk le_rfl
  obtain ⟨small,both⟩ := shrink rim pair x n hx
  exact ⟨F,fin,live,L,c,d,q,shift P x 0,small,core,both,tab⟩

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # The old rim and the two sides of a window give anchors -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Rooms Rectangle

variable {V : Type} (P : ℕ → ℕ → Set V) (Z : Set V) (n x y u v : ℕ)

private theorem rect_view :
    rect (view P Z) x y u v = rect P x y u v ∩ Z := by
  ext w
  constructor
  · rintro ⟨i,j,l,r,t,b,h,hz⟩
    exact ⟨⟨i,j,l,r,t,b,h⟩,hz⟩
  rintro ⟨⟨i,j,l,r,t,b,h⟩,hz⟩
  exact ⟨i,j,l,r,t,b,h,hz⟩

private theorem outer_view :
    outer (view P Z) n x y u v = outer P n x y u v ∩ Z := by
  ext
  simp only [outer,area,rect_view,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

private theorem border_view :
    border (view P Z) x y u v = border P x y u v ∩ Z := by
  ext
  simp only [border,middle,rect_view,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

theorem anchors :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      Anchor G o Z A R L ∧ Anchor G o Z A R (outer P n x y u v) ∧
      Anchor G o Z ((A ∪ R)ᶜ) R (middle P x y u v) ∧ R ⊆ border P x y u v := by
  intro E V F _ G o L Z p c d q P n x y u v R A sheet zone
  have fit := zone.fits
  have sub : R ⊆ border P x y u v := by
    have h := zone.body
    rw [border_view] at h
    exact h.trans Set.inter_subset_left
  have old := sheet.pair.old
  have new := sheet.pair.new
  have bounds := fit
  unfold Fits at bounds
  obtain ⟨_,z,e,t,eq,pg⟩ := zone.page
  have pin : p 0 ∈ L ∩ Z :=
    ⟨sheet.rim.corners (Set.mem_range_self _),sheet.core.corners (Set.mem_range_self _)⟩
  refine ⟨⟨sheet.rim.low,sheet.rim.tied,⟨p 0,pin⟩,?_⟩,
    ⟨fun _ h ↦ sheet.pair.inside h.1,outside old fit,?_,?_⟩,
    ⟨?_,(rectangular old (x+1) (y+1) (u-1) (v-1) (by omega) (by omega)
      (by omega) (by omega)).2,?_,?_⟩,sub⟩
  · have miss : Disjoint (L ∩ Z) R :=
      sheet.rim.off.mono Set.inter_subset_left
        (sub.trans (Set.sdiff_subset.trans (fit.sub P)))
    have tied := Torso.trace G.a G.b (Torso.ordinary G o) {o}ᶜ Z L sheet.rim.low sheet.rim.tied
    rw [Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr ?_,miss⟩
    intro w hw ha
    rw [← eq] at miss
    have all := (Carve.attach pg.row pg.col pg.reg).2.2.1 (L ∩ Z) tied miss ⟨w,hw,ha⟩
    exact Set.disjoint_left.mp pg.base (Set.mem_range_self _) (all pin)
  · obtain ⟨w,hw,hz⟩ := new.live 0 0 (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨w,⟨⟨0,0,by omega,by omega,by omega,by omega,hw⟩,?_⟩,hz⟩
    rintro ⟨i,j,_,_,_,_,h⟩
    have := old.apart 0 0 i j (by omega) (by omega) (by omega) (by omega) w hw h
    omega
  · rw [← outer_view]
    exact zone.aside
  · rintro w ⟨i,j,_,_,_,_,h⟩
    exact sheet.pair.inside ⟨i,j,by omega,by omega,by omega,by omega,h⟩
  · obtain ⟨w,hw,hz⟩ := new.live (x+1) (y+1) (by omega) (by omega)
    exact ⟨w,⟨x+1,y+1,le_rfl,by omega,le_rfl,by omega,hw⟩,hz⟩
  apply Set.disjoint_left.mpr
  intro w hw
  have inA : w ∈ A := by
    apply zone.inner
    unfold middle at *
    rwa [rect_view]
  exact fun h ↦ h.elim (fun off ↦ off (Or.inl inA)) (fun hit ↦ (sub hit).2 hw.1)

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # A contact with the apex inside nested windows -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Rectangle Rooms

theorem mark_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      Anchor G o Z A R L ∧ Anchor G o Z A R (outer P n x y u v) ∧
      Anchor G o Z ((A ∪ R)ᶜ) R (middle P x y u v) ∧ R ⊆ border P x y u v) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V F : Type} {a b : E → V} {H : Set E} {U Z X S : Set V}
      {m k : ℕ} {p : Fin (m+1) → V} {c d : V × V → F} {q : Fin (m+1) → F}
      {P : ℕ → ℕ → Set V} {x y u v : ℕ} {R A : Set V},
      Window Prod.fst Prod.snd (Torso.roads a b H U Z) p c d q Z P k x y u v R A →
      Z ⊆ U → X ⊆ A → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
      Disjoint (S ∩ Z) (A ∪ R) → Disjoint S (bulk a b H U Z X)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Scenery in
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A T B : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      Zone G o Z p c d q P n (x+1) (y+1) (u-1) (v-1) T B →
      ¬ Torso.Clean G (Torso.ordinary G o) {o}ᶜ Z B →
      ∃ S, Contact G o P n x y u v S) := by
  intro anchors safe E V F _ G o L Z p c d q P n x y u v R A T B sheet first second bad
  have nestled : B ∪ T ⊆ A := by
    rw [Set.union_comm]
    apply below sheet.tab.layout first second
    obtain ⟨_,_,_,_,_,_⟩ := first.fits
    unfold beneath
    omega
  let S := bulk G.a G.b (Torso.ordinary G o) {o}ᶜ Z (B ∪ T)
  obtain ⟨low,_,tied⟩ := enlarge G.a G.b (Torso.ordinary G o) {o}ᶜ Z (B ∪ T)
    sheet.core.inside (nestled.trans first.sub) second.tied
  have avoid {D} (anchor : Anchor G o Z A R D) : Disjoint S D :=
    (safe first sheet.core.inside nestled anchor.low anchor.tied anchor.hit anchor.miss).symm
  obtain ⟨left,right,_⟩ := anchors sheet first
  refine ⟨S,low,tied,?_,avoid right,dirty bad ?_ low ?_⟩
  · have borderT := (anchors sheet second).2.2.2
    obtain ⟨_,z,_,_,eq,_⟩ := second.page
    have hz : z 0 ∈ T := eq ▸ Set.mem_range_self 0
    obtain ⟨i,j,xi,iu,yj,jv,h⟩ := (borderT hz).1
    obtain ⟨_,_,_,_,_,_⟩ := first.fits
    exact ⟨z 0,Or.inl (Or.inr hz),i,j,by omega,by omega,by omega,by omega,h⟩
  · rintro w (hw | ⟨D,reg,⟨r,hr,rb⟩,wd⟩)
    · exact Or.inl (Or.inl hw)
    exact Or.inr ⟨D,reg,⟨r,hr,Or.inl rb⟩,wd⟩
  apply Set.disjoint_left.mpr
  intro w hw rim
  exact Set.disjoint_left.mp (avoid left) hw
    ((sheet.rim.rim rim).resolve_left (fun eq ↦ low hw eq))

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # Lifting the separation of a window to the original graph -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open WallGraph Rectangle

theorem stop_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      Anchor G o Z A R L ∧ Anchor G o Z A R (outer P n x y u v) ∧
      Anchor G o Z ((A ∪ R)ᶜ) R (middle P x y u v) ∧ R ⊆ border P x y u v) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      blocks G.a G.b (Torso.ordinary G o) {o}ᶜ (L ∪ outer P n x y u v)
        (middle P x y u v) (border P x y u v)) := by
  intro anchors E V F _ G o L Z p c d q P n x y u v R A sheet zone S sub tied off meet
  obtain ⟨left,right,mid,rim⟩ := anchors sheet zone
  obtain ⟨_,z,_,_,rfl,page⟩ := zone.page
  obtain ⟨_,_,retain,_⟩ := Carve.attach page.row page.col page.reg
  obtain ⟨T,base,hit⟩ : ∃ T, Anchor G o Z A (Set.range z) T ∧ (S ∩ T).Nonempty := by
    obtain ⟨w,hw,hl|hr⟩ := meet
    · exact ⟨L,left,w,hw,hl⟩
    exact ⟨_,right,w,hw,hr⟩
  apply Set.disjoint_left.mpr
  intro w hw hm
  let D := (S ∪ T) ∪ middle P x y u v
  have conn : Tied G.a G.b (Torso.ordinary G o) D :=
    (tied.merge base.tied hit).merge mid.tied ⟨w,Or.inl hw,hm⟩
  have low : D ⊆ {o}ᶜ := Set.union_subset (Set.union_subset sub base.low) mid.low
  have trace := Torso.trace G.a G.b _ _ Z D low conn
  have miss : Disjoint (D ∩ Z) (Set.range z) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨((hs|ht)|hm),hz⟩ hr
    · exact Set.disjoint_left.mp off hs (rim hr)
    · exact Set.disjoint_left.mp base.miss ⟨ht,hz⟩ (Or.inr hr)
    exact Set.disjoint_left.mp mid.miss ⟨hm,hz⟩ (Or.inr hr)
  obtain ⟨i,hi⟩ := mid.hit
  have inside : i ∈ A := by
    by_contra ha
    apply Set.disjoint_left.mp mid.miss hi
    by_cases hr : i ∈ Set.range z
    · exact Or.inr hr
    exact Or.inl (fun h ↦ hr (h.resolve_left ha))
  have all := retain _ trace miss ⟨i,⟨Or.inr hi.1,hi.2⟩,inside⟩
  obtain ⟨j,hj⟩ := base.hit
  exact Set.disjoint_left.mp base.miss hj (Or.inl (all ⟨Or.inl (Or.inr hj.1),hj.2⟩))

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # Passing from a wall to the marked array when no clean disk suffices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

theorem safe :
    ∀ {E V F : Type} {a b : E → V} {H : Set E} {U Z X S : Set V}
      {m k : ℕ} {p : Fin (m+1) → V} {c d : V × V → F} {q : Fin (m+1) → F}
      {P : ℕ → ℕ → Set V} {x y u v : ℕ} {R A : Set V},
      Window Prod.fst Prod.snd (Torso.roads a b H U Z) p c d q Z P k x y u v R A →
      Z ⊆ U → X ⊆ A → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
      Disjoint (S ∩ Z) (A ∪ R) → Disjoint S (bulk a b H U Z X) := safe_of touching

theorem stop :
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      blocks G.a G.b (Torso.ordinary G o) {o}ᶜ (L ∪ outer P n x y u v)
        (middle P x y u v) (border P x y u v) := stop_of anchors

theorem mark :
    ∀ {E V F : Type} [Fintype V] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n x y u v : ℕ} {R A T B : Set V},
      Sheet G o L Z p c d q P n → Zone G o Z p c d q P n x y u v R A →
      Zone G o Z p c d q P n (x+1) (y+1) (u-1) (v-1) T B →
      ¬ Torso.Clean G (Torso.ordinary G o) {o}ᶜ Z B →
      ∃ S, Contact G o P n x y u v S := mark_of anchors safe

theorem marked :
    ∀ {E V F : Type} [Fintype V] [Fintype F] [Nonempty F] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
      {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n N k : ℕ},
      Sheet G o L Z p c d q P n → ¬ Torso.Either G o Z N k → Ground G o L P n (pitch N k) := by
  intro E V F _ _ _ G o L Z p c d q P n N k sh no
  refine ⟨sh.pair.old,sh.rim.low,sh.rim.rim,sh.pair.inside,sh.rim.off,?_,?_⟩
  · intro x y u v fit
    obtain ⟨R,A,w⟩ := Rectangle.find sh.tab fit
    exact stop sh w
  intro x y u v fit hx hy
  obtain ⟨R,A,outer⟩ := Rectangle.find sh.tab fit
  unfold pitch at hx hy
  have good : Fits n (x+1) (y+1) (u-1) (v-1) := by
    obtain ⟨_,_,_,_,_,_⟩ := fit
    unfold Fits
    omega
  obtain ⟨T,B,inner⟩ := Rectangle.find sh.tab good
  apply mark sh outer inner
  intro clear
  exact no (Or.inr ⟨B,inner.sub,clear,Rectangle.clean sh.tab inner Set.Subset.rfl
    (by omega) (by omega)⟩)

theorem finish_of (beginAt : (
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
      {W : Drawing G.a G.b (Torso.ordinary G o) h} {Z : Set V},
      Torso.CompassData G o h W p → Torso.Core G o p Z → ∀ n, 4*n+8 ≤ h →
      ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (L : Set V)
        (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V),
        Sheet G o L Z p c d q P n)) :
    Dense → Torso.Config := by
  intro dense N k
  obtain ⟨n,run⟩ := dense N k (pitch N k)
  refine ⟨4*n+8,?_⟩
  intro E V _ _ _ G o h W p high data Z core
  obtain ⟨F,fin,live,L,c,d,q,P,sh⟩ := beginAt data core n high.le
  by_contra no
  exact no (Or.inl (run (marked sh no)))

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

end

/-! # The outer layer of raw cells surrounds the doubled array -/

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open WallGraph Rooms Rectangle Tracks

theorem rimArray :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery in
    ∀ {E V : Type} {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
      {W : Drawing G.a G.b (Torso.ordinary G o) h},
      Torso.CompassData G o h W p → ∀ n, 2*n+4 ≤ h →
      ∃ L, Rim G o L p (double (raw W)) n := by
  intro E V G o h p W data n room
  obtain ⟨layout,sub,_,off⟩ := rawLayout W data.large data.parity
  let L := outer (raw W) (h-1) 1 1 (h-2) (h-2)
  have large := data.large
  have fits : Fits (h-1) 1 1 (h-2) (h-2) := by
    unfold Fits
    omega
  have cover : outline W ⊆ L := by
    intro z hz
    refine ⟨?_,?_⟩
    · obtain ⟨v,_,rfl⟩ := hz
      let s := owner W.d v
      obtain ⟨left,right,low,high,_⟩ := (wallPoints h).1 s
      refine ⟨(col s - 1)/2,row s - 1,Nat.zero_le _,by omega,Nat.zero_le _,by omega,v,?_,rfl⟩
      change s ∈ Rooms.cell h ((col s - 1)/2) (row s - 1)
      exact ⟨by omega,by omega,by omega⟩
    rintro ⟨i,j,hi,ih,hj,jh,cellHit⟩
    exact Set.disjoint_left.mp (off i j hi (by omega) hj (by omega)) cellHit hz
  refine ⟨L,fun _ hz ↦ data.inside (sub hz.1),?_,?_,data.wall.trans cover,
    outside layout fits⟩
  · rw [data.rim]
    exact Set.insert_subset_insert cover
  apply Set.disjoint_left.mpr
  rintro z hz ⟨i,j,_,hi,_,hj,x,y,xl,xr,yl,yr,hit⟩
  exact hz.2 ⟨x,y,by omega,by omega,by omega,by omega,hit⟩

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

/-! # The last construction needed for the marked array -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem start :
    open Relations WallGraph Scenery Rooms Rectangle in
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
      {W : Drawing G.a G.b (Torso.ordinary G o) h} {Z : Set V},
      Torso.CompassData G o h W p → Torso.Core G o p Z → ∀ n, 4*n+8 ≤ h →
      ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (L : Set V)
        (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V),
        Sheet G o L Z p c d q P n := start_of rimArray

theorem finish :
    open Relations WallGraph Scenery Rooms Rectangle in
    Dense → Torso.Config := finish_of start

end GroupOptimization.DeltaModularIP.Shared.LiftGrid

end
