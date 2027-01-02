import GroupOptimization.DeltaModularIP.Shared.Oriented.Transfer

/-! # Different readings force an oriented cut between the samples -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Filter Sample Roles
open GroupOptimization.DeltaModularIP.Shared.Cross

private theorem adjacentPairs {X : Type} (G : Series X) (b : Bool)
    {p r t : X × X → Prop} (h : ∀ᶠ z in view G b, p z)
    (step : ∀ x y z, p (x,y) → p (x,z) → p (y,z) → r (x,y) ∧ t (y,z)) :
    ∀ᶠ z in view G b, r z ∧ t z := by
  apply Eventually.and
  · by_contra bad
    obtain ⟨f,hf⟩ := realize G b (h.and (Ultrafilter.eventually_not.mpr bad)) 3
    have xy := hf 0 1 (by decide)
    exact xy.2 (step _ _ _ xy.1 (hf 0 2 (by decide)).1 (hf 1 2 (by decide)).1).1
  · by_contra bad
    obtain ⟨f,hf⟩ := realize G b (h.and (Ultrafilter.eventually_not.mpr bad)) 3
    have yz := hf 1 2 (by decide)
    exact yz.2 (step _ _ _ (hf 0 1 (by decide)).1 (hf 0 2 (by decide)).1 yz.1).2

private theorem straddle {h k : ℕ} (F : Frame h k) (d a : Bool) (i j c : ℤ)
    (same : track F i = track F j) (lt : left F d i j) (ne : val F i a c ≠ val F j a c) :
    pos F d i a < cut F d (track F i) c ∧ cut F d (track F i) c < pos F d j a := by
  have hi := cutLaw F d i c a
  have hj := cutLaw F d j c a
  rw [← same] at hj
  by_cases e : val F i a c = early F d (track F i) c
  · exact ⟨hi.1.mp e, hj.2.mp (fun h ↦ ne (e.trans h.symm))⟩
  have e' := hj.2.mpr (lt_trans (hi.2.mp e) (lt a a))
  have uniq : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y := by decide
  exact (ne (uniq _ _ _ e e')).elim

theorem detectedOf (mt : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b : Bool),
      ∀ᶠ z : X × X in view A.G b, A.world z.1 = A.world z.2 ∧
        track (A.world z.1) (i.idx z.1) = track (A.world z.1) (i.idx z.2) ∧
        site (A.world z.1) (i.idx z.1) ≠ site (A.world z.1) (i.idx z.2))) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c b d, run i b d → hits P i c → brace i c b d := by
  intro X h k A P obs i c b d prog hit
  have diff : seen P i c b ≠ seen P i c (!b) := by
    cases b
    · exact hit
    · exact Ne.symm hit
  unfold brace
  apply eventually_all.mpr
  intro a
  apply adjacentPairs A.G b ((mt i b).and (prog.and (watch obs b i c a)))
  intro x y z xy xz yz
  have wxy : A.world x = A.world y := xy.1.1
  have wxz : A.world x = A.world z := xz.1.1
  have tr : track (A.world x) (i.idx x) = track (A.world x) (i.idx y) := xy.1.2.1
  have read : val (A.world x) (i.idx x) a (c.idx y) ≠
      val (A.world x) (i.idx z) a (c.idx y) := by
    have later : val (A.world z) (i.idx z) a (c.idx y) = seen P i c (!b) := yz.2.2.2
    rw [← wxz] at later
    exact fun eq ↦ diff (xy.2.2.1.symm.trans (eq.trans later))
  obtain ⟨before,after⟩ := straddle _ d _ _ _ _ xz.1.2.1 xz.2.1 read
  refine ⟨before, ?_⟩
  rw [tr, wxy] at after
  exact after

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # A change in cross readings and comparison of orientations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

theorem detected :
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c b d, run i b d → hits P i c → brace i c b d := detectedOf matchTracks

theorem enabled :
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i c : Role A) (b d : Bool), brace i c b d →
      ∀ᶠ x in A.G.one, active (A.world x) (track (A.world x) (i.idx x)) (c.idx x) := enabledOf matchTracks

theorem transfer :
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j c : Role A) (b d e f : Bool),
      brace i c b d → brace j c b e →
      (∀ᶠ x in A.G.one, follows (A.world x)
        (track (A.world x) (i.idx x)) (track (A.world x) (j.idx x)) d f) → f = e := transferOf matchTracks enabled

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # The first reading at a moving site -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Roles GroupOptimization.DeltaModularIP.Shared.Cross

theorem firstOf (siteTest : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i c : ℤ), (Roles.extend F).jump i c = 1 →
      val F i (entry F d i) c = early F d (track F i) c ∧
      pos F d i (entry F d i) < cut F d (track F i) c ∧
      cut F d (track F i) c < pos F d i (!entry F d i))) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i b d, run i b d →
        ∀ᶠ x in A.G.one, entry (A.world x) d (i.idx x) = face P i b := by
  intro X h k A P obs i b d prog
  have diag : spatial P i i := ((lines obs).1 i i).mpr (.inl (equivalences.1.refl i))
  have live := ((Cross.read P (sampled obs).2 i i).2 diag).1
  have start := (braced obs i i b d (detected obs i i b d prog live)).2
  have read := (readings obs i i).2.1 diag b
  filter_upwards [i.room 0, start, obs.diag i i (face P i b)] with x room init same
  have jump : (Roles.extend (A.world x)).jump (i.idx x) (i.idx x) = 1 :=
    ((extended (A.world x)).2 _ _ room.1.le (by omega) room.1.le (by omega)).mpr (.inl rfl)
  have low := (cutLaw (A.world x) d (i.idx x) (i.idx x) (face P i b)).1.mp
    (same.trans (read.trans init.symm))
  have high := (siteTest _ d _ _ jump).2.2
  by_contra ne
  have eq := (by decide : ∀ a c : Bool, a ≠ c → (!a) = c) _ _ ne
  rw [eq] at high
  exact low.not_ge high.le

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Identifying the entry reading at a site -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

theorem firstFace :
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i b d, run i b d →
        ∀ᶠ x in A.G.one, entry (A.world x) d (i.idx x) = face P i b := firstOf atSite

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # The neighbor across an interior gap moves along the same track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

theorem passageExists :
    open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i : Role A) (b d : Bool), run i b d →
      ∃ j : Role A, j.idx = (fun x ↦ nextSite (A.world x) d (i.idx x)) ∧ passage i j b d := passageOf nextGap uniqueGap

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # Shared cuts and the order across a gap -/

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Filter Roles
open GroupOptimization.DeltaModularIP.Shared.Cross

private theorem observedJump {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}
    (obs : observes A P) {j c : Role A} (s : spatial P j c) :
    ∀ᶠ x in A.G.one, (Roles.extend (A.world x)).jump (j.idx x) (c.idx x) = 1 := by
  filter_upwards [obs.diag j c false, obs.diag j c true] with x base total
  change (Roles.extend (A.world x)).base (j.idx x) (c.idx x) = P.inner.base j c at base
  change (Roles.extend (A.world x)).base (j.idx x) (c.idx x) +
    (Roles.extend (A.world x)).jump (j.idx x) (c.idx x) = P.inner.base j c + P.inner.jump j c at total
  rw [base] at total
  exact (add_left_cancel total).trans s

theorem shared :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i j b d, passage i j b d → ∀ c, spatial P j c → brace i c b d := by
  intro X h k A P obs i j b d pass c s
  obtain ⟨motion,before,_⟩ := passOrder i j b d pass
  apply enclose i j j c b d (face P j b) (!face P j b) before pass.2.1
  filter_upwards [pass.2.2, firstFace obs j b d motion, observedJump obs s] with x g faceEq jump
  have bounds := (atSite _ d _ _ jump).2
  rw [faceEq] at bounds
  exact ⟨g.2.1.2.1, bounds⟩

theorem gapOrderOf (st : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i c b, hits P i c →
        (reading P.inner i c (face P i (!b)) = seen P i c b ↔ toward P b i c))) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ i j b d, passage i j b d → aligned P i j ∧ toward P b i j := by
  intro X h k A P obs loc i j b d pass
  have diag : spatial P j j := ((lines obs).1 j j).mpr (.inl (equivalences.1.refl j))
  have prev : spatial P j (shift j (-1)) := by
    apply ((lines obs).1 _ _).mpr
    right
    rw [shift_add, neg_add_cancel, shift_zero]
    exact equivalences.1.refl j
  obtain ⟨live,start⟩ := braced obs i j b d (shared obs i j b d pass j diag)
  refine ⟨(classify obs loc i j).1.mpr ⟨?_, live⟩, (st obs i j b live).mp ?_⟩
  · exact (braced obs i _ b d (shared obs i j b d pass _ prev)).1
  obtain ⟨x,g,jump,init,read⟩ :=
    (pass.2.2.and ((observedJump obs diag).and (start.and (obs.diag i j (face P i (!b)))))).exists
  have low := (atSite _ d _ _ jump).2.1
  rw [← g.2.1.2.1] at low
  have earlier := lt_trans (g.2.1.2.2 (face P i (!b)) _) low
  exact read.symm.trans (((cutLaw _ d _ _ _).1.mpr earlier).trans init)

end GroupOptimization.DeltaModularIP.Shared.Oriented

/-! # Exactly the columns of intervening lines change across a gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k} {P : Model A} {i j c : Role A} {b d : Bool}

theorem crossing (obs : observes A P) (h : passage i j b d)
    (change : ∀ᶠ x in A.G.one, Changes (A.world x) d (i.idx x) (j.idx x) (c.idx x)) :
    brace i c b d ∧ brace j c b d := by
  have src := firstFace obs i b d h.1
  obtain ⟨rj,_,_⟩ := passOrder _ _ _ _ h
  have dst := firstFace obs j b d rj
  let l := face P i (!b)
  let r := face P j b
  have cuts : ∀ᶠ x in A.G.one, let F := A.world x
      pos F d (i.idx x) l < cut F d (track F (i.idx x)) (c.idx x) ∧
      cut F d (track F (i.idx x)) (c.idx x) < pos F d (j.idx x) r := by
    filter_upwards [change,src,dst,h.2.2] with x diff a e gap
    have opp : face P i (!b) = !face P i b := by cases b <;> simp [face]
    unfold Changes at diff
    rw [a,e,← opp] at diff
    exact (switched _ d _ _ _ l r gap.2.1.2.1 (gap.2.1.2.2 _ _)).mp diff
  exact ⟨enclose i i j c b d l r h.1 h.2.1 (cuts.mono fun x hc ↦ ⟨rfl,hc⟩),
    enclose j i j c b d l r h.2.1 rj ((cuts.and h.2.2).mono fun x hx ↦
      ⟨hx.2.2.1.2.1.symm,hx.1⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.Oriented

end

/-! # The gap test for a moving column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem gapOrder :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ i j b d, passage i j b d → aligned P i j ∧ toward P b i j := gapOrderOf sideTest

private theorem oppositeSeen {A : Study X h k} {P : Model A} {i c : Role A}
    (hit : hits P i c) (b : Bool) (a : ZMod 2) :
    a ≠ seen P i c b ↔ a = seen P i c (!b) := by
  have bit : ∀ x y u : ZMod 2, x ≠ y → (u ≠ x ↔ u = y) := by decide
  cases b
  · exact bit _ _ _ hit
  exact bit _ _ _ (Ne.symm hit)

theorem changeTest :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ i j b d, passage i j b d → ∀ c,
        (∀ᶠ x in A.G.one, Changes (A.world x) d (i.idx x) (j.idx x) (c.idx x)) ↔
          hits P i c ∧ between P b i j c := by
  intro X h k A P obs loc i j b d pass c
  have src := firstFace obs i b d pass.1
  have rj := (passOrder _ _ _ _ pass).1
  have dst := firstFace obs j b d rj
  let a := face P i (!b)
  let e := face P j b
  have opp : a = !face P i b := by cases b <;> simp [a,face]
  have fixed : ∀ᶠ x in A.G.one,
      (!entry (A.world x) d (i.idx x)) = a ∧ entry (A.world x) d (j.idx x) = e ∧
      val (A.world x) (i.idx x) a (c.idx x) = reading P.inner i c a ∧
      val (A.world x) (j.idx x) e (c.idx x) = reading P.inner j c e := by
    filter_upwards [src,dst,obs.diag i c a,obs.diag j c e] with x hi hj u v
    exact ⟨(congrArg Bool.not hi).trans opp.symm,hj,u,v⟩
  have test (hj : hits P j c) :
      reading P.inner j c e ≠ seen P j c b ↔ toward P b c j := by
    have h := sideTest obs j c (!b) hj
    rw [Bool.not_not] at h
    rw [oppositeSeen hj, (sideOrder obs b).1]
    exact h
  constructor
  · intro change
    obtain ⟨u,v⟩ := crossing obs pass change
    obtain ⟨hi,ei⟩ := braced obs i c b d u
    obtain ⟨hj,ej⟩ := braced obs j c b d v
    refine ⟨hi,(sideTest obs _ _ b hi).mp ?_,(test hj).mp ?_⟩ <;>
      obtain ⟨x,diff,g,il,jl,h₁,h₂,h₃,h₄⟩ :=
        (change.and (pass.2.2.and (ei.and (ej.and fixed)))).exists <;>
      unfold Changes at diff <;> rw [h₁,h₂] at diff <;>
      obtain ⟨l,r⟩ := (switched _ d _ _ _ a e g.2.1.2.1 (g.2.1.2.2 _ _)).mp diff
    · exact h₃.symm.trans (((cutLaw _ _ _ _ _).1.mpr l).trans il)
    rw [g.2.1.2.1] at r
    rw [← h₄,← jl]
    exact (cutLaw _ _ _ _ _).2.mpr r
  rintro ⟨hi,u,v⟩
  have align := (gapOrder obs loc i j b d pass).1
  have hj : hits P j c := by
    rw [(hit obs _ _).1,← (show (outer P).jump i = (outer P).jump j from align)]
    exact (hit obs _ _).1.mp hi
  have ei := (braced obs _ _ _ _ (detected obs _ _ _ _ pass.1 hi)).2
  have ej := (braced obs _ _ _ _ (detected obs _ _ _ _ rj hj)).2
  filter_upwards [pass.2.2,ei,ej,fixed] with x g il jl vals
  obtain ⟨h₁,h₂,h₃,h₄⟩ := vals
  rw [g.2.1.2.1] at il
  have readI : reading P.inner i c a = seen P i c b := (sideTest obs i c b hi).mpr u
  unfold Changes
  rw [h₁,h₂,h₃,h₄,readI,← il,jl]
  exact Ne.symm ((test hj).mpr v)

end GroupOptimization.DeltaModularIP.Shared.Oriented

end
