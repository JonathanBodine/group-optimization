import GroupOptimization.DeltaModularIP.Shared.Roles.Cancel

/-! # Reading ordered samples in either direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def view (G : Series X) (b : Bool) :=
  if b then G.pair.map Prod.swap else G.pair

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # Marginals, reversal and readings of oriented samples -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Filter Sample

theorem marginal :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} (G : Series X) (b : Bool) {p : X → Prop},
      ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in view G b, p z.1) ∧
      ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in view G b, p z.2) := by
  intro X G b p
  cases b
  · exact project G p
  · exact (project G p).symm

theorem bothView {X : Type} (G : Series X) (b : Bool) {p : X → Prop}
    (e : ∀ᶠ x in G.one, p x) : ∀ᶠ z : X × X in view G b, p z.1 ∧ p z.2 :=
  ((marginal G b (p := p)).1.mp e).and ((marginal G b (p := p)).2.mp e)

theorem realize :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} (G : Series X) (b : Bool) {p : X × X → Prop},
      (∀ᶠ z in view G b, p z) → many p := by
  intro X G b p h
  cases b
  · exact G.spread h
  · intro n
    obtain ⟨f, good⟩ := G.spread (p := fun z ↦ p z.swap) h n
    exact ⟨fun i ↦ f i.rev, fun _ _ lt ↦ good _ _ (Fin.rev_lt_rev.mpr lt)⟩

theorem watch :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ b (i j : Role A) a, ∀ᶠ z : X × X in view A.G b,
        reading (Roles.extend (A.world z.1)) (i.idx z.1) (j.idx z.2) a = seen P i j b ∧
        reading (Roles.extend (A.world z.2)) (i.idx z.2) (j.idx z.1) a = seen P i j (!b) := by
  intro X h k A P obs b i j a
  unfold Roles.observes at obs
  cases b
  · exact (obs.above i j a).and (obs.below i j a)
  · exact (obs.below i j a).and (obs.above i j a)

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Coordinates and cuts in oriented tracks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def sign (d : Bool) (x : ℤ) := if d then -x else x

def track (F : Frame h k) (i : ℤ) := F.layout.place (site F i)

def pos (F : Frame h k) (d : Bool) (i : ℤ) (a : Bool) :=
  sign d (2*(F.layout.pos (site F i,a) : ℤ))

def cut (F : Frame h k) (d : Bool) (a : Fin k) (c : ℤ) :=
  sign d (2*(F.layout.gap a (link F c) : ℤ)-1)

def entry (F : Frame h k) (d : Bool) (i : ℤ) :=
  decide (pos F d i true < pos F d i false)

def early (F : Frame h k) (d : Bool) (a : Fin k) (c : ℤ) :=
  F.layout.base a (link F c) + if d then 1 else 0

def val (F : Frame h k) (i : ℤ) (a : Bool) (c : ℤ) :=
  reading (Roles.extend F) i c a

def left (F : Frame h k) (d : Bool) (i j : ℤ) :=
  ∀ a b, pos F d i a < pos F d j b

def active (F : Frame h k) (a : Fin k) (c : ℤ) :=
  Segments.switches F.layout.place F.layout.pos a (F.layout.gap a (link F c))

def follows (F : Frame h k) (a b : Fin k) (d e : Bool) :=
  ∀ c t, active F a c → active F a t → active F b c → active F b t →
    cut F d a c < cut F d a t → cut F e b c ≤ cut F e b t

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # Oriented endpoints and the half-integral cut rule -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Roles

private theorem flipLt {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ) (x y : Bool) :
    pos F (!d) i x < pos F (!d) j y ↔ pos F d j y < pos F d i x := by
  cases d <;> simp [pos, sign]

theorem interval :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ),
      pos F d i (entry F d i) < pos F d i (!entry F d i) ∧
      entry F (!d) i = !entry F d i ∧
      (track F i = track F j → site F i ≠ site F j → left F d i j ∨ left F d j i) ∧
      (left F d i j ↔ left F (!d) j i) := by
  intro h k F d i j
  have distinct : pos F d i false ≠ pos F d i true := by
    have ne := F.layout.distinct (site F i)
    cases d <;> simp only [pos, sign, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have flip (i j : ℤ) : left F d i j ↔ left F (!d) j i :=
    ⟨fun h a b ↦ (flipLt F d j i a b).mpr (h b a),
      fun h a b ↦ (flipLt F d j i b a).mp (h b a)⟩
  refine ⟨?_, ?_, ?_, flip i j⟩
  · rcases lt_or_gt_of_ne distinct with lt | gt
    · simpa [entry, lt.not_gt] using lt
    · simp [entry, gt]
  · rcases lt_or_gt_of_ne distinct with lt | gt
    · simp [entry, flipLt, lt, lt.not_gt]
    · simp [entry, flipLt, gt, gt.not_gt]
  · intro eq ne
    have cmp := F.layout.disjoint (site F i) (site F j) ne eq
    have increasing (i j : ℤ)
        (h : ∀ x y, F.layout.pos (site F i, x) < F.layout.pos (site F j, y)) :
        left F false i j := by
      intro x y
      simp [pos, sign, h x y]
    cases d with
    | false => exact cmp.imp (increasing i j) (increasing j i)
    | true =>
      exact cmp.symm.imp (fun h ↦ (flip i j).mpr (increasing j i h))
        (fun h ↦ (flip j i).mpr (increasing i j h))

theorem cutLaw :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i c : ℤ) (x : Bool),
      (val F i x c = early F d (track F i) c ↔ pos F d i x < cut F d (track F i) c) ∧
      (val F i x c ≠ early F d (track F i) c ↔ cut F d (track F i) c < pos F d i x) := by
  intro h k F d i c x
  have read : val F i x c = F.layout.base (track F i) (link F c) ↔
      F.layout.pos (site F i,x) < F.layout.gap (track F i) (link F c) :=
    F.layout.read (site F i,x) (link F c)
  have flip : ∀ a b : ZMod 2, a = b + 1 ↔ ¬a = b := by decide
  cases d <;> simp only [early, pos, cut, sign, Bool.false_eq_true, ite_false, ite_true,
    add_zero, ne_eq, flip, read] <;> omega

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Active cuts and compatible orientations -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Roles

theorem activeAt :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j c : ℤ) (x y : Bool),
      track F i = track F j → pos F d i x < cut F d (track F i) c →
      cut F d (track F i) c < pos F d j y → active F (track F i) c := by
  intro h k F d i j c x y same low high
  cases d <;> simp [pos, cut, sign] at low high
  · refine ⟨⟨(site F i,x),rfl,?_⟩, ⟨(site F j,y),same.symm,?_⟩⟩ <;> omega
  · refine ⟨⟨(site F j,y),same.symm,?_⟩, ⟨(site F i,x),rfl,?_⟩⟩ <;> omega

theorem compatible :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (a b : Fin k) (d : Bool), ∃ e, follows F a b d e := by
  intro h k F a b d
  rcases F.layout.agree a b with same | opposite
  · refine ⟨d, ?_⟩
    intro c t ac at' bc bt lt
    have forward := same (link F c) ⟨ac,bc⟩ (link F t) ⟨at',bt⟩
    have reverse := same (link F t) ⟨at',bt⟩ (link F c) ⟨ac,bc⟩
    cases d <;> simp [cut, sign] at lt ⊢ <;> omega
  · refine ⟨!d, ?_⟩
    intro c t ac at' bc bt lt
    have forward := opposite (link F c) ⟨ac,bc⟩ (link F t) ⟨at',bt⟩
    have reverse := opposite (link F t) ⟨at',bt⟩ (link F c) ⟨ac,bc⟩
    cases d <;> simp [cut, sign] at lt ⊢ <;> omega

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Progression along a track and bracketing a switch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def run (i : Role A) (b d : Bool) :=
  ∀ᶠ z : X × X in view A.G b, left (A.world z.1) d (i.idx z.1) (i.idx z.2)

def across (i j : Role A) (b d : Bool) :=
  ∀ᶠ z : X × X in view A.G b, left (A.world z.1) d (i.idx z.1) (j.idx z.2)

def brace (i c : Role A) (b d : Bool) :=
  ∀ᶠ z : X × X in view A.G b, ∀ a,
    let F := A.world z.1
    pos F d (i.idx z.1) a < cut F d (track F (i.idx z.1)) (c.idx z.2) ∧
    cut F d (track F (i.idx z.1)) (c.idx z.1) < pos F d (i.idx z.2) a

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # Detecting an active cut and transporting its orientation -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Filter Roles Sample

variable {X : Type} {h k : ℕ} {A : Study X h k}

private theorem three (G : Series X) (b : Bool) {p : X × X → Prop}
    (good : ∀ᶠ z in view G b, p z) : ∃ x y z, p (x,y) ∧ p (y,z) := by
  obtain ⟨f,all⟩ := realize G b good 3
  exact ⟨f 0,f 1,f 2,all 0 1 (by decide),all 1 2 (by decide)⟩

theorem enabledOf (mt : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool),
      ∀ᶠ z : X × X in view A.G b, A.world z.1 = A.world z.2 ∧
        track (A.world z.1) (i.idx z.1) = track (A.world z.1) (i.idx z.2) ∧
        site (A.world z.1) (i.idx z.1) ≠ site (A.world z.1) (i.idx z.2))) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i c : Role A) (b d : Bool), brace i c b d →
      ∀ᶠ x in A.G.one, active (A.world x) (track (A.world x) (i.idx x)) (c.idx x) := by
  intro X h k A i c b d br
  by_contra bad
  have off := bothView A.G b (Ultrafilter.eventually_not.mpr bad)
  obtain ⟨x,y,z,⟨⟨world,xy,_⟩,first,_,absent⟩,⟨⟨_,yz,_⟩,last,_⟩⟩ :=
    three A.G b ((mt i b).and (br.and off))
  have low := (first false).1
  have high := (last false).2
  dsimp only at world xy yz low high absent
  rw [world] at xy low
  rw [← xy] at high absent
  exact absent (activeAt _ d _ _ _ false false (xy.trans yz) low high)

-- In a three-term sample both outer cuts are active in the middle world,
-- with the middle position strictly between them.
private def compares (i c : Role A) (d : Bool) (x y : X) :=
  let F := A.world x
  let a := track F (i.idx x)
  A.world x = A.world y ∧ a = track F (i.idx y) ∧
    active F a (c.idx x) ∧ active F a (c.idx y) ∧
    pos F d (i.idx x) false < cut F d a (c.idx y) ∧
    cut F d a (c.idx x) < pos F d (i.idx y) false

private theorem tests (mt : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool),
      ∀ᶠ z : X × X in view A.G b, A.world z.1 = A.world z.2 ∧
        track (A.world z.1) (i.idx z.1) = track (A.world z.1) (i.idx z.2) ∧
        site (A.world z.1) (i.idx z.1) ≠ site (A.world z.1) (i.idx z.2))) (en : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i c : Role A) (b d : Bool), brace i c b d →
      ∀ᶠ x in A.G.one, active (A.world x) (track (A.world x) (i.idx x)) (c.idx x))) {i c : Role A} {b d : Bool}
    (br : brace i c b d) : ∀ᶠ z : X × X in view A.G b, compares i c d z.1 z.2 := by
  filter_upwards [mt i b, bothView A.G b (en i c b d br), br] with z eq hit test
  refine ⟨eq.1,eq.2.1,hit.1,?_,test false⟩
  rw [eq.2.1, eq.1]
  exact hit.2

private theorem straddle {i c : Role A} {d : Bool} {x y z : X}
    (first : compares i c d x y) (last : compares i c d y z) :
    let F := A.world y
    let a := track F (i.idx y)
    active F a (c.idx x) ∧ active F a (c.idx z) ∧ cut F d a (c.idx x) < cut F d a (c.idx z) := by
  obtain ⟨world, same, left, _, _, low⟩ := first
  rw [same, world] at left low
  exact ⟨left,last.2.2.2.1,low.trans last.2.2.2.2.1⟩

theorem transferOf (mt : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool),
      ∀ᶠ z : X × X in view A.G b, A.world z.1 = A.world z.2 ∧
        track (A.world z.1) (i.idx z.1) = track (A.world z.1) (i.idx z.2) ∧
        site (A.world z.1) (i.idx z.1) ≠ site (A.world z.1) (i.idx z.2))) (en : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i c : Role A) (b d : Bool), brace i c b d →
      ∀ᶠ x in A.G.one, active (A.world x) (track (A.world x) (i.idx x)) (c.idx x))) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j c : Role A) (b d e f : Bool),
      brace i c b d → brace j c b e →
      (∀ᶠ x in A.G.one, follows (A.world x)
        (track (A.world x) (i.idx x)) (track (A.world x) (j.idx x)) d f) → f = e := by
  intro X h k A i j c b d e f brI brJ follow
  obtain ⟨x,y,z,⟨xyI,xyJ,_,mid⟩,⟨yzI,yzJ,_⟩⟩ :=
    three A.G b ((tests mt en brI).and ((tests mt en brJ).and (bothView A.G b follow)))
  obtain ⟨ix,iz,inc⟩ := straddle xyI yzI
  obtain ⟨jx,jz,strict⟩ := straddle xyJ yzJ
  have weak := mid _ _ ix iz jx jz inc
  dsimp only at weak strict
  cases f <;> cases e <;> simp [cut,sign] at strict weak ⊢ <;> omega

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Moving positions on a common track -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Filter Sample Roles

theorem matchTracks :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool),
      ∀ᶠ z : X × X in view A.G b, A.world z.1 = A.world z.2 ∧
        track (A.world z.1) (i.idx z.1) = track (A.world z.1) (i.idx z.2) ∧
        site (A.world z.1) (i.idx z.1) ≠ site (A.world z.1) (i.idx z.2) := by
  intro X h k A i b
  obtain ⟨a, fixed⟩ := stable A.G.one (fun x ↦ track (A.world x) (i.idx x))
  have distinct : ∀ᶠ z : X × X in view A.G b,
      A.world z.1 = A.world z.2 ∧ i.idx z.1 ≠ i.idx z.2 := by
    cases b
    · exact A.common.and i.move
    · exact (A.common.and i.move).mono fun _ e ↦ ⟨e.1.symm, Ne.symm e.2⟩
  filter_upwards [distinct, bothView A.G b fixed, bothView A.G b (i.room 0)]
    with z hz eq bounds
  obtain ⟨common, ne⟩ := hz
  rw [← common] at eq bounds
  refine ⟨common, eq.1.trans eq.2.symm, ?_⟩
  intro same
  have one := site_val (A.world z.1) _ bounds.1.1.le (by omega)
  have two := site_val (A.world z.1) _ bounds.2.1.le (by omega)
  rw [same] at one
  exact ne (one.symm.trans two)

theorem direction :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool), ∃ d, run i b d := by
  intro X h k A i b
  suffices run i b false ∨ run i b true from
    this.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  unfold run
  rw [← Ultrafilter.eventually_or]
  filter_upwards [matchTracks i b] with z hz
  have law := interval (A.world z.1) false (i.idx z.1) (i.idx z.2)
  exact (law.2.2.1 hz.2.1 hz.2.2).imp_right
    (interval (A.world z.1) false (i.idx z.2) (i.idx z.1)).2.2.2.mp

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # An observed switch determines the starting value -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem braced :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c b d, brace i c b d → hits P i c ∧
        ∀ᶠ x in A.G.one, early (A.world x) d (track (A.world x) (i.idx x)) (c.idx x) = seen P i c b := by
  intro X h k A P obs i c b d br
  have start : ∀ᶠ x in A.G.one, early (A.world x) d (track (A.world x) (i.idx x))
      (c.idx x) = seen P i c b := by
    apply (marginal A.G b).2.mpr
    filter_upwards [matchTracks i b, br,watch obs b i c false] with z hs cross rd
    rw [← hs.1, ← hs.2.1]
    exact ((cutLaw _ _ _ _ _).1.mpr (cross false).1).symm.trans rd.1
  refine ⟨?_,start⟩
  obtain ⟨z,hs,cross,r,e⟩ := ((matchTracks i b).and
    (br.and ((watch obs b i c false).and ((marginal A.G b).1.mp start)))).exists
  have late := (cutLaw (A.world z.1) d (i.idx z.2) (c.idx z.1) false).2.mpr
    (by rw [← hs.2.1]; exact (cross false).2)
  have rv : val (A.world z.2) (i.idx z.2) false (c.idx z.1) = seen P i c (!b) := r.2
  rw [← hs.1] at rv
  rw [rv,← hs.2.1,e] at late
  cases b
  · exact Ne.symm late
  exact late

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # Gaps between consecutive site segments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def inside (F : Frame h k) (i : ℤ) := 0 ≤ i ∧ i ≤ F.n

def later (F : Frame h k) (d : Bool) (i j : ℤ) :=
  inside F j ∧ track F i = track F j ∧ left F d i j

def gap (F : Frame h k) (d : Bool) (i j : ℤ) :=
  inside F i ∧ later F d i j ∧ ∀ t, later F d i t → t = j ∨ left F d j t

def nextSite (F : Frame h k) (d : Bool) (i : ℤ) :=
  if h : ∃ j, gap F d i j then h.choose else i

def passage {A : Study X h k} (i j : Role A) (b d : Bool) :=
  run i b d ∧ across j i b d ∧
    ∀ᶠ x in A.G.one, gap (A.world x) d (i.idx x) (j.idx x)

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # Consecutive moving sites inherit the direction of a run -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Filter Sample Roles

theorem passageOf (succGap : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i : ℤ),
      inside F i → (∃ t, later F d i t) → gap F d i (nextSite F d i))) (uniqueGap : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j t : ℤ),
      gap F d i t → gap F d j t → i = j)) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b d : Bool), run i b d →
      ∃ j : Role A, j.idx = (fun x ↦ nextSite (A.world x) d (i.idx x)) ∧ passage i j b d := by
  intro X h k A i b d motion
  have interior : ∀ᶠ x in A.G.one, inside (A.world x) (i.idx x) :=
    (i.room 0).mono fun _ e ↦ ⟨e.1.le, by omega⟩
  have next : ∀ᶠ z : X × X in view A.G b,
      later (A.world z.1) d (i.idx z.1) (i.idx z.2) := by
    filter_upwards [matchTracks i b, bothView A.G b interior, motion] with z match' bound lt
    exact ⟨match'.1.symm ▸ bound.2, match'.2.1, lt⟩
  let f := fun x ↦ nextSite (A.world x) d (i.idx x)
  have good : ∀ᶠ x in A.G.one, gap (A.world x) d (i.idx x) (f x) := by
    apply (marginal A.G b).1.mpr
    filter_upwards [next, bothView A.G b interior] with z after bound
    exact succGap _ _ _ bound.1 ⟨_, after⟩
  have move : moves A.G f := by
    filter_upwards [both A.G good, A.common, i.move] with z gaps eq ne
    intro same
    obtain ⟨g₁, g₂⟩ := gaps
    rw [eq, same] at g₁
    exact ne (uniqueGap _ _ _ _ _ g₁ g₂)
  obtain ⟨j, eq⟩ := moving A f move (good.mono fun _ g ↦ g.2.1.1)
  refine ⟨j, eq, motion, ?_, by rw [eq]; exact good⟩
  have sep : ∀ᶠ z : X × X in view A.G b, 0 < |i.idx z.2 - f z.1| := by
    obtain ⟨a, c⟩ := separation A.G i.idx f i.move 0
    cases b
    · exact c
    · exact a
  unfold across
  rw [eq]
  filter_upwards [next, bothView A.G b good, sep] with z later' gaps far
  exact (gaps.1.2.2 _ later').resolve_left (fun same ↦ by simp [same] at far)

theorem passOrder :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j : Role A) (b d : Bool), passage i j b d →
      run j b d ∧ across i j b d ∧ ¬same i j := by
  rintro X h k A i j b d ⟨motion, cross, gaps⟩
  have right : ∀ᶠ z : X × X in view A.G b,
      left (A.world z.1) d (i.idx z.2) (j.idx z.2) := by
    filter_upwards [matchTracks i b, bothView A.G b gaps] with z eq g
    rw [eq.1]
    exact g.2.2.1.2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [cross, right] with z lt le
    exact fun x y ↦ lt_trans (lt x false) (le false y)
  · filter_upwards [motion, right] with z lt le
    exact fun x y ↦ lt_trans (lt x false) (le false y)
  · intro same
    obtain ⟨x, g, e⟩ := (gaps.and same).exists
    have lt := g.2.1.2.2 false false
    rw [e] at lt
    exact lt_irrefl _ lt

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Existence of the next segment and uniqueness of its predecessor -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Roles

variable {h k : ℕ} {F : Frame h k} {d : Bool} {i j t : ℤ}

private theorem compareSites (hi : inside F i) (hj : inside F j)
    (eq : track F i = track F j) (ne : i ≠ j) : left F d i j ∨ left F d j i := by
  apply (interval F d i j).2.2.1 eq
  intro same
  apply ne
  rw [← site_val F i hi.1 hi.2, ← site_val F j hj.1 hj.2, same]

theorem nextGap :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i : ℤ),
      inside F i → (∃ t, later F d i t) → gap F d i (nextSite F d i) := by
  intro h k F d i hi existsLater
  have ex : ∃ j, gap F d i j := by
    let S := {t | later F d i t}
    have fin : S.Finite :=
      (Set.finite_Icc (0 : ℤ) F.n).subset (fun _ ht ↦ ht.1)
    obtain ⟨j,hj,minimal⟩ := Set.exists_min_image S (fun t ↦ pos F d t false) fin existsLater
    change later F d i j at hj
    refine ⟨j,hi,hj,?_⟩
    intro t ht
    by_cases e : t = j
    · exact Or.inl e
    right
    exact (compareSites hj.1 ht.1 (hj.2.1.symm.trans ht.2.1) (Ne.symm e)).resolve_right
      (fun lt ↦ (minimal t ht).not_gt (lt false false))
  rw [nextSite, dite_eq_left ex]
  exact ex.choose_spec

private theorem noEarlier (a : gap F d i t) (b : gap F d j t) (lt : left F d i j) :
    False := by
  have jt := b.2.1.2.2 false false
  rcases a.2.2 j ⟨b.1,a.2.1.2.1.trans b.2.1.2.1.symm,lt⟩ with eq | back
  · subst j
    exact lt_irrefl _ jt
  · exact jt.not_gt (back false false)

theorem uniqueGap :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j t : ℤ),
      gap F d i t → gap F d j t → i = j := by
  intro h k F d i j t a b
  by_contra ne
  exact (compareSites (d := d) a.1 b.1 (a.2.1.2.1.trans b.2.1.2.1.symm) ne).elim
    (noEarlier a b) (noEarlier b a)

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Reading changes across an oriented cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

theorem switched :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j c : ℤ) (a e : Bool),
      track F i = track F j → pos F d i a < pos F d j e →
        (val F i a c ≠ val F j e c ↔
          pos F d i a < cut F d (track F i) c ∧ cut F d (track F i) c < pos F d j e) := by
  intro h k F d i j c a e same lt
  have leftLaw := cutLaw F d i c a
  have rightLaw := cutLaw F d j c e
  rw [← same] at rightLaw
  have alt : ∀ x y z : ZMod 2, x ≠ y ↔ (x = z ∧ y ≠ z) ∨ (x ≠ z ∧ y = z) := by
    decide
  rw [alt _ _ (early F d (track F i) c), leftLaw.1, rightLaw.2, leftLaw.2, rightLaw.1]
  exact or_iff_left (fun h ↦ (lt_trans h.1 lt).not_ge h.2.le)

theorem atSite :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i c : ℤ), (Roles.extend F).jump i c = 1 →
      val F i (entry F d i) c = early F d (track F i) c ∧
      pos F d i (entry F d i) < cut F d (track F i) c ∧
      cut F d (track F i) c < pos F d i (!entry F d i) := by
  intro h k F d i c edge
  have ne : val F i (entry F d i) c ≠ val F i (!entry F d i) c := by
    unfold val Timed.reading
    cases entry F d i <;> simp [edge]
  have span := (switched F d i i c _ _ rfl (interval F d i i).1).mp ne
  exact ⟨(cutLaw F d i c _).1.mpr span.1, span⟩

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # A cut between two local readings is bracketed across samples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem enclose :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i u v c : Role A) (b d a e : Bool),
      across i u b d → across v i b d →
      (∀ᶠ x in A.G.one,
        let F := A.world x
        track F (i.idx x) = track F (u.idx x) ∧
        pos F d (u.idx x) a < cut F d (track F (u.idx x)) (c.idx x) ∧
        cut F d (track F (u.idx x)) (c.idx x) < pos F d (v.idx x) e) →
      brace i c b d := by
  intro X h k A i u v c b d a e before after inside
  filter_upwards [matchTracks i b,before,after,bothView A.G b inside] with z hs l r h
  intro t
  dsimp only at *
  obtain ⟨⟨one,_,right⟩,⟨two,left',_⟩⟩ := h
  rw [← hs.1] at two left'
  constructor
  · rw [hs.2.1,two]
    exact (l t a).trans left'
  rw [one]
  exact right.trans (r e t)

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # The order of two sites facing the same gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

def Changes (F : Frame h k) (d : Bool) (i j c : ℤ) :=
  val F i (!entry F d i) c ≠ val F j (entry F d j) c

def between (P : Model A) (b : Bool) (i j c : Role A) :=
  toward P b i c ∧ toward P b c j

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # A side comparison determined by the reading of a hit -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Roles GroupOptimization.DeltaModularIP.Shared.Cross

theorem sideTest :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c b, hits P i c →
        (reading P.inner i c (face P i (!b)) = seen P i c b ↔ toward P b i c) := by
  intro X h k A P obs i c b edge
  obtain ⟨_, live, rule⟩ := readings obs i c
  refine ⟨?_, fun dir ↦ rule edge b dir _⟩
  intro eq
  have diff : seen P i c b ≠ seen P i c (!b) := by
    cases b
    · exact edge
    · exact Ne.symm edge
  have off : ¬spatial P i c := fun sp ↦ diff (eq.symm.trans (live sp (!b)))
  have ord : ordered P := (sampled obs).2
  have tie := (nearFacts obs c c (equivalences.2.1.refl c)).2.1
  obtain ⟨_, _, pre, post, _⟩ := beforeLaws P ord
  have cmp : precedes P i c ∨ precedes P c i := by
    rcases (links P ord i c).2 off edge with h | h
    · exact .inl (post _ _ _ h.2 tie.2)
    · exact .inr (pre _ _ _ tie.1 h.2)
  have alt : toward P b i c ∨ toward P (!b) i c := by
    cases b
    · exact cmp
    · exact cmp.symm
  exact alt.resolve_right fun dir ↦ diff (eq.symm.trans (rule edge (!b) dir _))

end GroupOptimization.DeltaModularIP.Shared.Oriented
