import GroupOptimization.DeltaModularIP.Shared.Brick.Model
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Place

/-! # A protected wall rectangle in the original labelling -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

open Brick

def edgeFringe (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) : Set (strip D T q x y t l) :=
  Subtype.val ⁻¹' (Sum.inr '' fringe D t l)

def Fit (r x y t : ℕ) (X : Set (Site r)) (p : Site (12*t) → Site r)
    (l : Link (12*t) → Link r) :=
  Placed x y p l ∧ middleBox r x y t ⊆ X ∧ Set.range p ⊆ X

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Placing the rectangle in a prescribed square -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

theorem fitting :
    open Brick in
    ∀ r a b n t : ℕ, room r a b n → 24*t+2 ≤ n →
      ∃ (x y : ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
        Fit r x y t (square r a b n) p l := by
  intro r a b n t room' enough
  obtain ⟨xa,xb,ya,yb⟩ := room'
  let x := a + (a+b)%2
  have mm : a ≤ x ∧ x ≤ a+1 ∧ (x+b)%2 = 0 := by unfold x; omega
  obtain ⟨p,l,pl⟩ := place r (12*t) x b (by omega) (by omega) (by omega) (by omega) mm.2.2
  refine ⟨x,b,p,l,pl,?_,?_⟩
  · intro P h
    simp only [square,Set.mem_ofPred_eq]
    simp only [middleBox,square,Set.mem_ofPred_eq] at h
    omega
  rintro _ ⟨P,rfl⟩
  obtain ⟨_,_,_,_,_,_⟩ := (wallPoints _).1 P
  simp only [square,Set.mem_ofPred_eq,pl.column,pl.level]
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Choosing connected physical parts before placing the rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

open Block

def Connected {V : Type} (T : Relations.Rel F V) (q : F → H) :=
  ∀ i, Clique.Component (T.map (phys F V)) (fiber q (q i))

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A choice of scale for parts using the exceptional vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

def Mode (X A : Set (Site r)) (m : ℕ) :=
  if m = 0 then Disjoint X A else
    ∀ i j, room r i j m → square r i j m ⊆ X → (square r i j m ∩ A).Nonempty

def Level (s : ℕ → ℕ) := 24 * s 0 + 2

def required (s : ℕ → ℕ) := max (Level s) (24 * s (Level s) + 2)

def oddSites (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r) :=
  {P | ∃ j, Active D T q j P ∧ meets T q j (.inl o)}

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Choosing a rectangle that avoids the exceptional sites or meets them at scale -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open PortCut

theorem chooseScale :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall Perimeter in
    open Patchwork Fringe in
    ∀ r a b n (s : ℕ → ℕ) (A : Set (Site r)),
      room r a b n → required s ≤ n →
      ∃ m ≤ Level s, ∃ (x y : ℕ) (p : Site (12*s m) → Site r) (l : Link (12*s m) → Link r),
        Fit r x y (s m) (square r a b n) p l ∧ Mode (middleBox r x y (s m)) A m := by
  intro r a b n s A fits enough
  by_cases avoid : ∃ i j, room r i j (Level s) ∧
      square r i j (Level s) ⊆ square r a b n ∧ Disjoint (square r i j (Level s)) A
  · obtain ⟨i,j,space,sub,dis⟩ := avoid
    obtain ⟨x,y,p,l,pl,mid,sites⟩ := fitting r i j (Level s) (s 0) space le_rfl
    exact ⟨0,Nat.zero_le _,x,y,p,l,⟨pl,mid.trans sub,sites.trans sub⟩,dis.mono_left mid⟩
  obtain ⟨x,y,p,l,fit⟩ := fitting r a b n (s (Level s)) fits ((le_max_right ..).trans enough)
  refine ⟨Level s,le_rfl,x,y,p,l,fit,?_⟩
  rw [Mode,ite_eq_right (show Level s ≠ 0 by unfold Level; omega)]
  intro i j space sub
  by_contra empty
  exact avoid ⟨i,j,space,sub.trans fit.2.1,Set.disjoint_left.mpr fun z hz ha ↦ empty ⟨z,hz,ha⟩⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A reusable regular rectangle for the geometric argument -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

structure Panel (a m t : ℕ) where
  F : Type
  [finite : Fintype F]
  r : ℕ
  x : ℕ
  y : ℕ
  D : Link r → ℕ
  T : Relations.Rel F (Mark D)
  q : F → F
  o : Site r
  p : Site (12*t) → Site r
  l : Link (12*t) → Link r
  high : a+20 ≤ t
  shift : Placed x y p l
  remote : o ∉ Set.range p
  outside : o ∉ middleBox r x y t
  faithful : Faithful T
  even : EvenMarks T
  parts : Supports T q
  connected : Connected T q
  patch : Patch D T q (middleBox r x y t) o a
  mode : Mode (middleBox r x y t) (oddSites D T q o) m
  regular : Regular (rectangle D T q x y t l)

attribute [instance] Panel.finite

variable {a b m t : ℕ}

abbrev Panel.Labels (P : Panel a m t) := ↥(strip P.D P.T P.q P.x P.y t P.l)
def Panel.R (P : Panel a m t) : Space P.Labels := rectangle P.D P.T P.q P.x P.y t P.l
def Panel.B (P : Panel a m t) : Set P.Labels := edgeFringe P.D P.T P.q P.x P.y t P.l
def Panel.lengths (P : Panel a m t) := P.D ∘ P.l
def Panel.steps (P : Panel a m t) : Steps P.lengths → P.Labels :=
  label P.D P.T P.q P.x P.y t P.l

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Grounding every site outside paths met by a shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {r : ℕ} {D : Link r → ℕ}

def roots (D : Link r → ℕ) (A : Set (Link r)) (o : Site r) : Set (Mark D) :=
  Sum.inl '' (insert o (lo r '' A ∪ hi r '' A))

def exceptions (A : Set (Link r)) := lo r '' A

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A test on a physical factor meeting a shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Local (q : F → F) (h : F) (z : Bits (F ⊕ V)) :=
  ∀ e, q e ≠ h → z (.inl e) = 0

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Grounded potentials and physical equations on a rectangular panel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.interior (P : Panel a m t) := middleBox P.r P.x P.y t
def Panel.partsUsed (P : Panel a m t) := touched P.D P.T P.q P.interior
def Panel.own (P : Panel a m t) := owner P.D
def Panel.mapNode (P : Panel a m t) := node P.D P.p P.l

abbrev Panel.labels (P : Panel a m t) := strip P.D P.T P.q P.x P.y t P.l

def Panel.physical (P : Panel a m t) (S : Set P.Labels) : Set P.F :=
  Sum.inl ⁻¹' (Subtype.val '' S)

def Panel.coordinates (P : Panel a m t) :=
  (phys P.F (Steps P.D)).comp (PartialDevice.embed P.labels)

def Panel.output (P : Panel a m t) :=
  (restrictCoords (ZMod 2) P.labels).comp
    (emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D))

def Panel.solutions (P : Panel a m t) := center (dual P.T) {Sum.inr (Sum.inl P.o)}

def Panel.potential (P : Panel a m t) :=
  (read (ZMod 2) P.mapNode).comp (marks P.F (Mark P.D))

def Panel.groups (P : Panel a m t) (S : Set P.Labels) :=
  Brick.hit (Brick.strands P.steps) S

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Tests supported on separated physical factors of a small shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.blocked (P : Panel a m t) (S : Set P.Labels) :=
  P.p '' exceptions (P.groups S)

def Panel.points (P : Panel a m t) (S : Set P.Labels) : Set (Site P.r) :=
  {u | ∃ i ∈ P.physical S, ∃ v, v ≠ .inl P.o ∧ P.own v = u ∧ meets P.T P.q (P.q i) v}

def Panel.clear (P : Panel a m t) (S : Set P.Labels) :=
  {u ∈ P.points S | ∀ w ∈ P.blocked S, ¬ far a u w}

def Panel.zeroAt (P : Panel a m t) (S : Set P.Labels) (b : Site (12*t)) :=
  (restrictCoords (ZMod 2) (roots P.lengths (P.groups S) b)).comp P.potential

def Panel.test (P : Panel a m t) (S : Set P.Labels) (z : Bits (P.F ⊕ Mark P.D)) :
    Bits P.Labels →ₗ[ZMod 2] ZMod 2 where
  toFun x := phys P.F (Mark P.D) z ⬝ᵥ P.coordinates (S.indicator x)
  map_add' x y := by
    have eq : S.indicator (x+y) = S.indicator x + S.indicator y := Set.indicator_add S x y
    rw [eq,map_add,dotProduct_add]
  map_smul' c x := by
    have eq : S.indicator (c • x) = c • S.indicator x := by
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [eq,map_smul,dotProduct_smul,RingHom.id_apply]

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Sets of sites occupied by the labels of a panel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.sites (P : Panel a m t) (S : Set P.Labels) : Set (Site P.r) :=
  P.points S ∪ P.blocked S ∪ P.p '' (hi (12*t) '' P.groups S)

def Panel.loc (P : Panel a m t) (e : P.Labels) := P.sites {e}

def siteLimit (a : ℕ) := (2 + 4 * Brick.allowance 10 + 1) * ((2*a+1)*(2*a+1))

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Separating the two shores of a gap in an occupied region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Splits (U : Space E) (S T : Set E) : Prop :=
  ∀ x ∈ U, (∀ e ∉ S ∪ T, x e = 0) → S.indicator x ∈ U

def Apart (U : Space E) (S T : Set E) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, (∀ e ∈ S, y e = x e) ∧ ∀ e ∈ T, y e = 0

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A square annulus and a zero strip for a local cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {r : ℕ}

def depth (c : Site r) (d : ℕ) : Prop :=
  d+10 ≤ col c ∧ col c+d+10 ≤ 2*r ∧ d+10 ≤ row c ∧ row c+d+10 ≤ r

def Panel.deep (P : Panel a m t) (c : Site P.r) (d : ℕ) : Prop :=
  depth c d ∧ ∀ v, far d c v → v ∈ P.interior

def ring (c : Site r) (j k : ℕ) := {v | far k c v ∧ ¬ far j c v}

def Panel.gap (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels) : Prop :=
  (∀ v ∈ P.sites S, far u c v) ∧ (∀ v ∈ P.sites T, ¬ far (8*u) c v)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # The four overlapping strips of a square annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall Perimeter

theorem belt :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut in
    open Patchwork Fringe Block in
    ∀ r u (c : Site r), 10 ≤ u → depth c (8*u) →
      ∀ w : Bits (Site r),
      (∀ i, lo r i ∈ ring c (2*u) (6*u) → hi r i ∈ ring c (2*u) (6*u) →
        w (lo r i) = w (hi r i)) →
      ∃ b, ∀ v ∈ ring c (2*u) (6*u), w v = b := by
  intro r u c hu deep w step
  unfold WallRegion.depth at deep
  let L := col c - 6*u
  let R := col c + 6*u
  let B := row c - 6*u
  let T := row c + 6*u
  have point (x y : ℕ) (hx : L ≤ x ∧ x ≤ R) (hy : B ≤ y ∧ y ≤ T) :
      ∃ v : Site r, col v = x ∧ row v = y := by
    apply (wallPoints r).2.1
    unfold Point
    dsimp [L,R,B,T] at hx hy
    split_ifs <;> omega
  have lr : L ≤ R := by unfold L R; omega
  have bt : B ≤ T := by unfold B T; omega
  obtain ⟨sw,swx,swy⟩ := point L B ⟨le_rfl,lr⟩ ⟨le_rfl,bt⟩
  obtain ⟨se,sex,sey⟩ := point R B ⟨lr,le_rfl⟩ ⟨le_rfl,bt⟩
  obtain ⟨nw,nwx,nwy⟩ := point L T ⟨le_rfl,lr⟩ ⟨bt,le_rfl⟩
  have strip (l h b d : ℕ) (bounds : L ≤ l ∧ l+3 ≤ h ∧ h ≤ R ∧ B ≤ b ∧ b ≤ d ∧ d ≤ T)
      (side : h + 2*u < col c ∨ col c + 2*u < l ∨ d + 2*u < row c ∨ row c + 2*u < b) :
      ∀ p ∈ box (col (r := r)) row l h b d, ∀ q ∈ box col row l h b d, w p = w q := by
    dsimp [L,R,B,T] at bounds
    have sub : box (col (r := r)) row l h b d ⊆ ring c (2*u) (6*u) := by
      intro v hv
      simp only [box,ring,Set.mem_ofPred_eq,far,within,close] at hv ⊢
      omega
    exact rectTied r l h b d (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) w (fun i a z ↦ step i (sub a) (sub z))
  have bottom := strip L R B (row c - 2*u - 1) (by unfold L R B T; omega) (by omega)
  have left := strip L (col c - 2*u - 1) B T (by unfold L R B T; omega) (by omega)
  have right := strip (col c + 2*u + 1) R B T (by unfold L R B T; omega) (by omega)
  have top := strip L R (row c + 2*u + 1) T (by unfold L R B T; omega) (by omega)
  have across : w se = w sw := by
    apply bottom <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  have up : w nw = w sw := by
    apply left <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  refine ⟨w sw,fun v hv ↦ ?_⟩
  simp only [ring,Set.mem_ofPred_eq,far,within,close] at hv
  have cases : col v + 2*u < col c ∨ col c + 2*u < col v ∨
      row v + 2*u < row c ∨ row c + 2*u < row v := by omega
  rcases cases with h|h|h|h
  · apply left <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  · refine (right v ?_ se ?_).trans across <;> simp only [box,Set.mem_ofPred_eq] <;>
      unfold L R B T at * <;> omega
  · apply bottom <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  refine (top v ?_ nw ?_).trans up <;> simp only [box,Set.mem_ofPred_eq] <;>
    unfold L R B T at * <;> omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Direct splits and projection width inside a protected set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Mask (U : Space E) (D A : Set E) :=
  ∀ x ∈ U, ∃ y ∈ U, ∀ e ∈ D, y e = A.indicator x e

def Panel.shields (P : Panel a m t) (D A : Set P.Labels) :=
  A ⊆ D ∧ Disjoint (P.sites A) (P.sites Dᶜ)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Subwalls and the sets of labels that see them -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.touches (P : Panel a m t) (X : Set (Site P.r)) :=
  {e | (P.loc e ∩ X).Nonempty}

def Panel.withinSet (P : Panel a m t) (X : Set (Site P.r)) :=
  {e | P.loc e ⊆ X}

structure Window (P : Panel a m t) where
  h : ℕ
  x : ℕ
  y : ℕ
  p : Site h → Site P.r
  l : Link h → Link P.r
  high : 2 ≤ h
  placed : Placed x y p l
  sub : Set.range p ⊆ Set.range P.p
  keep : ∀ i : Steps (P.D ∘ l), Sum.inr (step P.D l i) ∈ P.labels

def Window.edges (W : Window P) : Steps (P.D ∘ W.l) → P.Labels :=
  fun i ↦ ⟨Sum.inr (step P.D W.l i),W.keep i⟩

def Window.streets (W : Window P) := Set.range W.edges
def Window.nodes (W : Window P) := Set.range (node P.D W.p W.l)
def Window.tiles (W : Window P) := Set.range W.p

def Panel.all (P : Panel a m t) : Window P where
  h := 12*t
  x := P.x
  y := P.y
  p := P.p
  l := P.l
  high := by have := P.high; omega
  placed := P.shift
  sub := Set.Subset.rfl
  keep i := (P.steps i).property

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Attaching physical factors to the steps of a subwall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Window.sees (W : Window P) (h : P.F) :=
  h ∈ P.partsUsed ∧ ∀ v, v ≠ .inl P.o → meets P.T P.q h v → v ∈ W.nodes

def Window.links (W : Window P) (h : P.F) :=
  W.sees h ∧ ∃ v, v ≠ .inl P.o ∧ meets P.T P.q h v ∧
    (meets P.T P.q h (.inl P.o) →
      ∃ g, W.sees g ∧ meets P.T P.q g (.inl P.o) ∧ ¬ meets P.T P.q g v)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Connected labels in a disk in either polarity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def ball {r : ℕ} (c : Site r) (u : ℕ) := {v | far u c v}

def Together (U : Space E) (D A : Set E) :=
  A ⊆ D ∧ ∀ S, Mask U D S → A ⊆ S ∨ A ⊆ Sᶜ

def Window.related (W : Window P) (e : P.Labels) :=
  e ∈ W.streets ∨ ∃ i : P.F, e.val = Sum.inl i ∧ W.links (P.q i)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # All the marks of a piece stay together -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

def Live (V : Space M) := ∀ i, ∃ y ∈ V, y i ≠ 0

def CellMark (V : Space M) (s : M → C) :=
  Live V ∧ ∀ i, Device.Shape V (fiber s i)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A bounded diameter for every piece meeting the center -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def start (a m : ℕ) := 4*(a+m+10)

def reach (a m : ℕ) := start a m * 8^(siteLimit a + 1)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A connected union of marks containing the specified inner pieces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

def Joins (U : Space E) (t : E → C) (X Y : Set C) :=
  Y ⊆ X ∧ ∀ Z, Mask U (t ⁻¹' X) (t ⁻¹' Z) → Y ⊆ Z ∨ Y ⊆ Zᶜ

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # The connected compressed graph and independence on unions of pieces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

structure Reflects [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (t : E → C) (s : M → C) : Prop where
  lives : Live V
  uses : Set.range s ⊆ Set.range t
  joins : ∀ X, Joins U t X X → Together V (s ⁻¹' X) (s ⁻¹' X)
  forward : ∀ X Y, Disjoint X Y → Apart U (t ⁻¹' X) (t ⁻¹' Y) → Apart V (s ⁻¹' X) (s ⁻¹' Y)
  backward : ∀ X Y, Disjoint X Y → Apart (dual U) (t ⁻¹' X) (t ⁻¹' Y) →
    Apart (dual V) (s ⁻¹' X) (s ⁻¹' Y)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A protected central disk in panel coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.central (P : Panel a m t) (c : Site P.r) :=
  col c = P.x + 12*t ∧ row c = P.y + 6*t

def Panel.blocks (P : Panel a m t) (z : P.Labels → P.Labels) (X : Set (Site P.r)) :=
  z '' P.touches X

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Independence and connectivity of disk and band supports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

def Panel.peripheral (P : Panel a m t) (z : P.Labels → P.Labels) (s : M → P.Labels) :=
  (s ⁻¹' Brick.free z P.B)ᶜ

def Panel.broad (P : Panel a m t) (z : P.Labels → P.Labels) (s : M → P.Labels)
    (L : Space P.Labels) (V : Space M) [Fintype M] (b : ℕ) :=
  ∀ X ⊆ Brick.free z P.B,
    branchWidth (project L (z ⁻¹' X)) ≤ b + 3 * branchWidth (project V (s ⁻¹' X))

def Panel.encloses (P : Panel a m t) (z : P.Labels → P.Labels) (X : Set P.Labels)
    (A B : Set (Site P.r)) :=
  P.blocks z A ⊆ X ∧ X ⊆ P.blocks z B

def base (a m b w : ℕ) :=
  80*(start a m + Brick.height (b + 3*w + 1) + reach a m)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Separating the central marks from every peripheral mark -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

def Separates (V : Space M) (A B J : Set M) :=
  ∃ I O, Disjoint I O ∧ I ∪ O = Bᶜ ∧ A ⊆ I ∧ J ⊆ O ∧ Splits V I O

structure Bands [Fintype M] (V : Space M) (J : Set M) (n w : ℕ) where
  disk : Set M
  belt : Fin n → Set M
  live : Live V
  whole : Together V Set.univ Set.univ
  wide : w < branchWidth (project V disk)
  joins : Together V disk disk
  clear : Disjoint disk J
  linked : ∀ i, Together V (belt i) (belt i)
  split : ∀ i, Separates V disk (belt i) J
  apart : ∀ i, Apart V disk (belt i)
  paired : ∀ i j, i ≠ j → Apart V (belt i) (belt j)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # The remaining geometric selection on an explicit graph with a protected interior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

open Brick DeviceClique Compass

def Pick (Q : Geometry) {a m t : ℕ} (P : Panel a m t) (u n h w : ℕ) :=
  ∀ {M : Type} [Fintype M] (L : Space P.Labels) (z : P.Labels → P.Labels)
    (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Model P.R L P.lengths P.steps z s f → Lacks n (L.map f) →
    (∀ c ∈ free z P.B, (Block.fiber z c).ncard ≤ u) →
    (∀ X ⊆ free z P.B, branchWidth (project L (z ⁻¹' X)) ≤
        u + 3 * branchWidth (project (L.map f) (s ⁻¹' X))) →
    ∃ X ⊆ free z P.B, Selected (@Q) (L.map f) (s ⁻¹' X) h w

def Search (Q : Geometry) :=
  ∀ a m u n : ℕ, ∃ h : ℕ, ∀ w, ∃ t₀, ∀ t, t₀ ≤ t → ∀ P : Panel a m t, Pick (@Q) P u n h w

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Locating all active coordinates of a retained part -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem physical_used {S : Set P.Labels} {i : P.F}
    (hi : i ∈ P.physical S) : P.q i ∈ P.partsUsed := by
  obtain ⟨d,_,hd⟩ := hi
  have inc : Sum.inl i ∈ P.labels := hd ▸ (show d.val ∈ P.labels from d.property)
  rcases inc with ⟨j,hj,eq⟩|⟨j,_,eq⟩
  · obtain rfl := Sum.inl.inj eq
    exact hj
  exact (Sum.inr_ne_inl eq).elim

theorem locality :
    ∀ a m t (P : Panel a m t), ∀ h ∈ P.partsUsed, ∀ v, v ≠ .inl P.o →
      meets P.T P.q h v → v ∈ Set.range P.mapNode ∧
        ∀ w, w ≠ .inl P.o → meets P.T P.q h w → far a (P.own v) (P.own w) := by
  intro a m t P h used v vo hv
  obtain ⟨u,hu,w,own,hit⟩ := used
  have ne : w ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = u from own).symm ▸ hu)
  have loc := P.patch h ⟨u,hu,w,own,hit⟩
  exact ⟨inside _ _ _ _ _ P.D P.p P.l P.high P.shift u hu v
    (loc u _ ⟨w,ne,own,hit⟩ ⟨v,vo,rfl,hv⟩),
    fun z zo hz ↦ loc _ _ ⟨v,vo,rfl,hv⟩ ⟨z,zo,rfl,hz⟩⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Covering the occupied sites by a separated set and strand endpoints -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Tracks Wall
open scoped Classical

theorem sites :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels), P.sites S = ⋃ e ∈ S, P.loc e := by
  intro a m t P S
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ((⟨i,⟨e,he,eq⟩,seen⟩|⟨v,⟨l,⟨e,path,he⟩,eq⟩,hv⟩)|⟨v,⟨l,⟨e,path,he⟩,eq⟩,hv⟩)
    · exact ⟨e,he,.inl (.inl ⟨i,⟨e,rfl,eq⟩,seen⟩)⟩
    · exact ⟨e,he,.inl (.inr ⟨v,⟨l,⟨e,path,rfl⟩,eq⟩,hv⟩)⟩
    exact ⟨e,he,.inr ⟨v,⟨l,⟨e,path,rfl⟩,eq⟩,hv⟩⟩
  rintro ⟨e,he,(⟨i,⟨_,rfl,eq⟩,seen⟩|⟨v,⟨l,⟨_,path,rfl⟩,eq⟩,hv⟩)|⟨v,⟨l,⟨_,path,rfl⟩,eq⟩,hv⟩⟩
  · exact .inl (.inl ⟨i,⟨_,he,eq⟩,seen⟩)
  · exact .inl (.inr ⟨v,⟨l,⟨_,path,he⟩,eq⟩,hv⟩)
  exact .inr ⟨v,⟨l,⟨_,path,he⟩,eq⟩,hv⟩

private theorem near_self {r a : ℕ} (u : Site r) : far a u u := by
  simp [far,within,close]

private theorem separated_cover {r : ℕ} (a : ℕ) (S : Set (Site r)) :
    ∃ A ⊆ S, (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ far a u v) ∧
      ∀ u ∈ S, ∃ v ∈ A, far a u v := by
  let family := {A : Set (Site r) | A ⊆ S ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ far a u v}
  obtain ⟨A,⟨sub,sep⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨∅,Set.empty_subset _,by simp⟩
  refine ⟨A,sub,sep,?_⟩
  intro u hu
  by_contra! miss
  have out : u ∉ A := fun h ↦ miss u h (near_self _)
  have good : insert u A ∈ family := by
    refine ⟨Set.insert_subset hu sub,?_⟩
    rintro v (rfl|hv) w (rfl|hw) ne
    · exact (ne rfl).elim
    · exact miss _ hw
    · exact fun h ↦ miss _ hv ⟨h.1.symm,h.2.symm⟩
    exact sep v hv w hw ne
  have count := best _ good
  rw [Set.ncard_insert_of_notMem out] at count
  omega

theorem net_of_few (small : (
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels) (A : Set (Site P.r)),
      A ⊆ P.clear S → (∀ u ∈ A, ∀ w ∈ A, u ≠ w → ¬ far a u w) →
        A.ncard ≤ cutOrder P.R S + (2*(P.groups S).ncard+1))) :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels), ∃ A : Set (Site P.r),
      A.ncard ≤ cutOrder P.R S + 4*(P.groups S).ncard+1 ∧
      ∀ u ∈ P.sites S, ∃ v ∈ A, far a u v := by
  intro a m t P S
  obtain ⟨A,sub,sep,cover⟩ := separated_cover a (P.clear S)
  let B := P.p '' (hi (12*t) '' P.groups S)
  refine ⟨A ∪ P.blocked S ∪ B,?_,?_⟩
  · have loBound : (P.blocked S).ncard ≤ (P.groups S).ncard :=
      le_trans Set.ncard_image_le Set.ncard_image_le
    have hiBound : B.ncard ≤ (P.groups S).ncard :=
      le_trans Set.ncard_image_le Set.ncard_image_le
    have count := small _ _ _ P S A sub sep
    have first := Set.ncard_union_le A (P.blocked S)
    have second := Set.ncard_union_le (A ∪ P.blocked S) B
    omega
  rintro u ((hu|hu)|hu)
  · by_cases close : ∃ v ∈ P.blocked S, far a u v
    · obtain ⟨v,hv,near⟩ := close
      exact ⟨v,.inl (.inr hv),near⟩
    push Not at close
    obtain ⟨v,hv,near⟩ := cover u ⟨hu,close⟩
    exact ⟨v,.inl (.inl hv),near⟩
  · exact ⟨u,.inl (.inr hu),near_self _⟩
  exact ⟨u,.inr hu,near_self _⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Testing a shore with a bounded number of pinned potential coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Relations Binary Module PartialDevice
open scoped Classical

theorem signals :
    open Finset Matrix Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {E J : Type} [Fintype J] (U : Space E) (g : Bits E →ₗ[ZMod 2] Bits J),
      (∀ j, ∃ x ∈ U, g x j = 1 ∧ ∀ i, i ≠ j → g x i = 0) → U.map g = ⊤ := by
  intro E J _ U g units
  choose x mem one zero using units
  apply top_unique
  intro y _
  refine ⟨∑ j, y j • x j,U.sum_mem fun j _ ↦ U.smul_mem _ (mem j),?_⟩
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_eq_single i,one,mul_one]
  exact fun j ne ↦ by rw [zero j i (Ne.symm ne),mul_zero]

private theorem restricted_rank {F I J : Type} [Fintype F] [Fintype I]
    (Y : Space F) (p : Bits F →ₗ[ZMod 2] Bits I) (q : Bits F →ₗ[ZMod 2] Bits J)
    (vanish : ∀ x ∈ Y, p x = 0 → q x = 0) :
    finrank (ZMod 2) (Y.map q) ≤ Nat.card I := by
  have sub : Y ⊓ LinearMap.ker p ≤ Y ⊓ LinearMap.ker q :=
    fun x hx ↦ ⟨hx.1,LinearMap.mem_ker.mpr (vanish x hx.1 (LinearMap.mem_ker.mp hx.2))⟩
  have bound := Submodule.finrank_mono sub
  have left := finrank_map_add_finrank_inf_ker Y p
  have right := finrank_map_add_finrank_inf_ker Y q
  have size := (Y.map p).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at size
  omega

theorem readRank :
    open Finset Matrix Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {F E I J : Type} [Fintype F] [Fintype E] [Fintype I] [Fintype J]
      (U : Space F) (f : Bits F →ₗ[ZMod 2] Bits E) (S : Set E)
      (p : Bits F →ₗ[ZMod 2] Bits I) (g : Bits E →ₗ[ZMod 2] Bits J),
      (∀ x, g (S.indicator x) = g x) → (U.map f).map g = ⊤ →
      (∀ x ∈ U, (∀ i ∉ S, f x i = 0) → p x = 0 → g (f x) = 0) →
      Nat.card J ≤ cutOrder (U.map f) S + Nat.card I := by
  intro F E I J _ _ _ _ U f S p g mask full vanish
  let h := g.comp (embed S)
  have read (x : Bits E) : h (restrictCoords (ZMod 2) S x) = g x := by
    have eq : embed S (restrictCoords (ZMod 2) S x) = S.indicator x := by
      funext i
      by_cases hi : i ∈ S <;> simp [embed,Set.indicator,hi]
    exact (congrArg g eq).trans (mask x)
  have onto : (project (U.map f) S).map h = ⊤ := by
    rw [project,← Submodule.map_comp,show h.comp (restrictCoords (ZMod 2) S) = g from
      LinearMap.ext read]
    exact full
  let Y := U ⊓ LinearMap.ker ((restrictCoords (ZMod 2) Sᶜ).comp f)
  have rank : finrank (ZMod 2) (Y.map (g.comp f)) ≤ Nat.card I := by
    apply restricted_rank Y p
    rintro x ⟨hx,zero⟩
    exact vanish x hx fun i hi ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨i,hi⟩
  have sub : (sectionSpace (U.map f) S).map h ≤ Y.map (g.comp f) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩ := mem_sectionSpace.mp hv
    exact ⟨x,⟨hx,LinearMap.mem_ker.mpr zero⟩,(read _).symm⟩
  have bound := (Submodule.finrank_mono sub).trans rank
  have loss := distance_map_le (sectionSpace (U.map f) S) (project (U.map f) S) h
  rw [onto,distance_of_le le_top,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,
    ← cutOrder_eq_distance] at loss
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Fixing the annular constant and cutting the retained labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.allowed (P : Panel a m t) (b : ZMod 2) :=
  ∀ h ∈ P.partsUsed, meets P.T P.q h (.inl P.o) → b = 0

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Placing a translated window around a deep site -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Subdivision Tracks Wall PortCut
open scoped Classical

variable {a m t s x y k : ℕ} {P : Panel a m t}
    {p : Site s → Site P.r} {l : Link s → Link P.r}

/-- Both endpoints of each smaller link lie in the original panel wall,
so all steps of the corresponding path were retained. -/
private theorem keep_steps (placed : Placed x y p l) (sub : Set.range p ⊆ Set.range P.p)
    (i : Steps (P.D ∘ l)) : Sum.inr (step P.D l i) ∈ P.labels := by
  have link (j : Link s) : l j ∈ Set.range P.l :=
    (fill _ _ _ _ _ _ P.shift).2 _ (sub ⟨_,(placed.left j).symm⟩)
      (sub ⟨_,(placed.right j).symm⟩)
  refine .inr ⟨_,?_,rfl⟩
  have all (e : Steps P.D) (he : e.1 ∈ Set.range P.l) : e ∈ Set.range (step P.D P.l) := by
    obtain ⟨j,n⟩ := e
    change j ∈ Set.range P.l at he
    obtain ⟨f,rfl⟩ := he
    exact ⟨⟨f,n⟩,rfl⟩
  exact all _ (link i.1)

/-- One extra lattice spacing covers the far endpoint of any link
whose first endpoint is in the requested square. -/
private theorem near_nodes (placed : Placed x y p l) (c : Site P.r)
    (inside : ∀ Q, far (k+1) c Q → Q ∈ Set.range p) :
    ∀ v, far k c (P.own v) → v ∈ Set.range (node P.D p l) := by
  rintro (Q|⟨e,i⟩) near
  · change far k c Q at near
    obtain ⟨u,rfl⟩ := inside Q (by unfold far within close at near ⊢; omega)
    exact ⟨.inl u,rfl⟩
  change far k c (lo P.r e) at near
  have step := (wallSteps P.r _ _).mp ⟨e,rfl,rfl⟩
  have hit : e ∈ Set.range l := by
    apply (fill _ _ _ _ _ _ placed).2 <;> apply inside <;>
      unfold far within close at near ⊢ <;> omega
  obtain ⟨j,rfl⟩ := hit
  exact ⟨.inr ⟨j,i⟩,rfl⟩

theorem frame :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (k : ℕ), 2 ≤ k → P.deep c (10*k) →
      ∃ W : Window P, k ≤ W.h ∧
        (∀ v, far k c v → v ∈ W.tiles) ∧ (∀ v ∈ W.tiles, far (10*k) c v) ∧
        (∀ v, far k c (P.own v) → v ∈ W.nodes) := by
  intro a m t P c k size deep
  have bounds := deep.1
  unfold depth at bounds
  -- Adjust the horizontal translation by at most one to preserve parity.
  let y := row c - 3*k
  let x := col c - 6*k + (col c - 6*k + y)%2
  have parity : (x+y)%2 = 0 := by unfold x; omega
  obtain ⟨p,l,placed⟩ := place P.r (6*k) x y (by unfold x; omega) (by unfold y; omega)
    (by unfold x; omega) (by unfold y; omega) parity
  have inside (Q : Site P.r) (near : far (k+1) c Q) : Q ∈ Set.range p := by
    unfold far within close at near
    apply (fill _ _ _ _ _ _ placed).1 <;> dsimp only [x,y] <;> omega
  have outside : ∀ Q ∈ Set.range p, far (10*k) c Q := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨lx,hx,ly,hy,_⟩ := (wallPoints _).1 u
    unfold far within close
    rw [placed.column,placed.level]
    unfold x y
    omega
  have sub : Set.range p ⊆ Set.range P.p := by
    intro Q hQ
    have member := deep.2 Q (outside Q hQ)
    have high := P.high
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq] at member
    apply (fill _ _ _ _ _ _ P.shift).1 <;> omega
  refine ⟨⟨6*k,x,y,p,l,by omega,placed,sub,keep_steps placed sub⟩,?_,?_,
    outside,near_nodes (P := P) placed c inside⟩
  · change k ≤ 6*k
    omega
  intro Q near
  apply inside
  unfold far within close at near ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Every retained part links to the full translated wall -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall PortCut

variable {a m t : ℕ}

theorem panelSize (P : Panel a m t) : P.x + 24*t ≤ 2*P.r ∧ P.y + 12*t ≤ P.r := by
  have point : Point (12*t) (24*t) (12*t) := by
    have size := P.high
    unfold Point
    split_ifs <;> omega
  obtain ⟨v,x,y⟩ := (wallPoints _).2.1 _ _ point
  have valid := (wallPoints _).1 (P.p v)
  rw [P.shift.column,P.shift.level,x,y] at valid
  exact ⟨valid.2.1,valid.2.2.2.1⟩

private theorem distant (P : Panel a m t) (size : 4*(a+m+10) ≤ t) (w : Site P.r) :
    ∃ i j, room P.r i j m ∧ square P.r i j m ⊆ P.interior ∧
      ∀ v ∈ square P.r i j m, ¬ far a v w := by
  obtain ⟨width,height⟩ := panelSize P
  let i := if col w ≤ P.x+12*t then P.x+13*t else P.x+10*t
  refine ⟨i,P.y+5*t,?_,?_,?_⟩
  · unfold room i
    split_ifs <;> omega
  · intro v hv
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq,i] at hv ⊢
    split_ifs at hv <;> omega
  intro v hv near
  simp only [square,Set.mem_ofPred_eq,i] at hv
  unfold far within close at near
  split_ifs at hv <;> omega

theorem allLink :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t), 4*(a+m+10) ≤ t → ∀ h ∈ P.partsUsed, P.all.links h := by
  intro a m t P size h used
  have sees (g) (hg : g ∈ P.partsUsed) : P.all.sees g :=
    ⟨hg,fun v ne meet ↦ (locality a m t P g hg v ne meet).1⟩
  refine ⟨sees h used,?_⟩
  obtain ⟨w,hw,v,own,hit⟩ := used
  have ne : v ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = w from own).symm ▸ hw)
  refine ⟨v,ne,hit,?_⟩
  intro odd
  have mode := P.mode
  unfold Mode at mode
  split at mode
  · exact (Set.disjoint_left.mp mode hw ⟨h,⟨v,own,hit⟩,odd⟩).elim
  obtain ⟨i,j,space,sub,away⟩ := distant P size w
  obtain ⟨u,hu,g,⟨z,uz,live⟩,remote⟩ := mode i j space sub
  have active : g ∈ P.partsUsed := ⟨u,sub hu,z,uz,live⟩
  have nz : z ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = u from uz).symm ▸ sub hu)
  refine ⟨g,sees g active,remote,fun meet ↦ away u hu ?_⟩
  exact P.patch g active u w ⟨z,nz,uz,live⟩ ⟨v,ne,own,meet⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Propagating a constant across overlapping annuli -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall

theorem longBelt :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ r u (c : Site r), 10 ≤ u → depth c (128*u) →
      ∀ w : Bits (Site r),
      (∀ i, lo r i ∈ ring c (2*u) (96*u) → hi r i ∈ ring c (2*u) (96*u) →
        w (lo r i) = w (hi r i)) →
      ∃ b, ∀ v ∈ ring c (2*u) (96*u), w v = b := by
  intro r u c size deep w step
  unfold depth at deep
  have band (s : ℕ) (low : u ≤ s) (high : s ≤ 16*u) :
      ∃ b, ∀ v ∈ ring c (2*s) (6*s), w v = b := by
    have sub : ring c (2*s) (6*s) ⊆ ring c (2*u) (96*u) := by
      intro v hv
      simp only [ring,Set.mem_ofPred_eq,far,within,close] at hv ⊢
      omega
    exact belt r s c (by omega) (by unfold depth; omega) w
      (fun i left right ↦ step i (sub left) (sub right))
  obtain ⟨b,base⟩ := band u le_rfl (by omega)
  -- A point five radii to the right lies in both the current and the
  -- next annulus, so doubling the scale preserves the same constant.
  have grow (s : ℕ) (low : u ≤ s) (high : s ≤ 8*u)
      (known : ∀ v ∈ ring c (2*u) (6*s), w v = b) :
      ∀ v ∈ ring c (2*u) (6*(2*s)), w v = b := by
    obtain ⟨d,next⟩ := band (2*s) (by omega) (by omega)
    have point : Point r (col c + 5*s) (row c) := by
      unfold Point
      split_ifs <;> omega
    obtain ⟨p,hx,hy⟩ := (wallPoints r).2.1 _ _ point
    have same : d = b := by
      refine (next p ?_).symm.trans (known p ?_) <;>
        simp only [ring,Set.mem_ofPred_eq,far,within,close] <;> omega
    intro v hv
    by_cases near : far (6*s) c v
    · exact known v ⟨near,hv.2⟩
    refine (next v ⟨hv.1,?_⟩).trans same
    unfold far within close at near ⊢
    omega
  have h₂ := grow u le_rfl (by omega) base
  have h₄ := grow (2*u) (by omega) (by omega) h₂
  have h₈ := grow (2*(2*u)) (by omega) (by omega) h₄
  have h₁₆ := grow (2*(2*(2*u))) (by omega) (by omega) h₈
  refine ⟨b,?_⟩
  rwa [show 96*u = 6*(2*(2*(2*(2*u)))) by omega]

end GroupOptimization.DeltaModularIP.Shared.WallRegion
