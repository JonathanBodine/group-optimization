import GroupOptimization.DeltaModularIP.Shared.Oriented.Test
import GroupOptimization.DeltaModularIP.Shared.Partners.Bound

/-! # Choosing a partner among the candidates in a gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def candidate (F : Frame h k) (d : Bool) (i j u : ℤ) :=
  u = j ∨ (0 < u ∧ u < F.n ∧ Changes F d i j (u-1) ∧ Changes F d i j u)

def turn (F : Frame h k) (d : Bool) (i u : ℤ) :=
  decide (¬follows F (track F i) (track F u) d false)

def earlier (F : Frame h k) (d : Bool) (i u v : ℤ) :=
  val F u (!entry F (turn F d i u) u) v = early F (turn F d i u) (track F u) v

def least (F : Frame h k) (d : Bool) (i j u : ℤ) :=
  candidate F d i j u ∧ ∀ v, candidate F d i j v → ¬earlier F d i v u

def choice (F : Frame h k) (d : Bool) (i j : ℤ) :=
  if h : ∃ u, least F d i j u then h.choose else j

def proposal (h k : ℕ) : Partners.Rule h k := fun F r ↦
  let i := (r.1.val : ℤ)
  let d := decide (r.2 = entry F false i)
  let j := nextSite F d i
  let u := choice F d i j
  (site F u,entry F (turn F d i u) u)

variable {A : Study X h k}

def eligible (i j u : Role A) (d : Bool) :=
  ∀ᶠ x in A.G.one, candidate (A.world x) d (i.idx x) (j.idx x) (u.idx x)

end GroupOptimization.DeltaModularIP.Shared.Preference

end

/-! # A candidate in a moving gap is a moving coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Filter Sample Roles Oriented

private theorem inGap {h k : ℕ} {F : Frame h k} {i j c : ℤ} {d : Bool}
    (g : gap F d i j) (ch : Changes F d i j c) :
    pos F d i (!entry F d i) < cut F d (track F i) c ∧
    cut F d (track F i) c < pos F d j (entry F d j) :=
  (switched F d i j c _ _ g.2.1.2.1 (g.2.1.2.2 _ _)).mp ch

theorem lift :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} (i j : Role A) (b d : Bool), passage i j b d →
      ∀ f : X → ℤ, (∀ᶠ x in A.G.one, candidate (A.world x) d (i.idx x) (j.idx x) (f x)) →
        ∃ u : Role A, u.idx = f := by
  intro X h k A i j b d pass f cand
  apply moving A f
  · unfold candidate at cand
    rcases Ultrafilter.eventually_or.mp cand with same | changes
    · filter_upwards [both A.G same, j.move] with z eq ne
      rwa [eq.1, eq.2]
    have diff : ∀ᶠ z : X × X in view A.G b, f z.1 ≠ f z.2 := by
      filter_upwards [matchTracks i b, pass.2.1, bothView A.G b pass.2.2,
        bothView A.G b changes] with z common sep gaps ch
      intro eq
      have low := (inGap gaps.1 ch.1.2.2.2).2
      have high := (inGap gaps.2 ch.2.2.2.2).1
      rw [← common.1, ← common.2.1, ← eq] at high
      exact (lt_trans low (sep _ _)).not_ge high.le
    cases b
    · exact diff
    · have rev : ∀ᶠ z : X × X in A.G.pair, f z.2 ≠ f z.1 := diff
      exact rev.mono fun _ ne ↦ ne.symm
  · filter_upwards [cand, pass.2.2] with x c g
    rcases c with eq | ch
    · rw [eq]
      exact g.2.1.1
    · exact ⟨ch.1.le, ch.2.1.le⟩

end GroupOptimization.DeltaModularIP.Shared.Preference

/-! # Recognizing candidates from the columns on either side of a site -/

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Filter Roles Oriented GroupOptimization.DeltaModularIP.Shared.Cross

theorem recognize :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ i j b d, passage i j b d → ∀ u,
        eligible i j u d ↔ aligned P i u ∧ toward P b i u ∧ (same u j ∨ toward P b u j) := by
  intro X h k A P obs loc i j b d pass u
  have test := changeTest obs loc i j b d pass
  have align := (classify obs loc i u).1
  have move := (sideOrder obs b).2.2.2
  have refl := (equivalences (A := A)).2.1.refl
  unfold eligible candidate
  rw [Ultrafilter.eventually_or]
  constructor
  · rintro (eq | both)
    · obtain ⟨sameTrack,dir⟩ := gapOrder obs loc i j b d pass
      have nearU := equivalences.2.2.1 u j eq
      have rows : (outer P).jump u = (outer P).jump j := by
        funext c
        have h := (smallChange obs u j eq).1 c
        simp only [outer, Pi.add_apply, h.1, h.2.1]
      exact ⟨Eq.trans sameTrack rows.symm, (move i u i j (refl i) nearU).mpr dir, .inl eq⟩
    · have left := (test (shift u (-1))).mp (by
        simpa only [shift, sub_eq_add_neg] using both.mono (fun _ e ↦ e.2.2.1))
      have right := (test u).mp (both.mono fun _ e ↦ e.2.2.2)
      exact ⟨align.mpr ⟨left.1,right.1⟩,right.2.1,.inr right.2.2⟩
  · rintro ⟨sameTrack,dir,eq | before⟩
    · exact .inl eq
    right
    obtain ⟨left,right⟩ := align.mp sameTrack
    have nearU := equivalences.2.2.2 u (-1)
    have prev := (test (shift u (-1))).mpr
      ⟨left,(move _ _ _ _ (refl i) nearU).mp dir,(move _ _ _ _ nearU (refl j)).mp before⟩
    have here := (test u).mpr ⟨right,dir,before⟩
    filter_upwards [u.room 0,prev,here] with x room l r
    exact ⟨room.1,by simpa using room.2,by simpa only [sub_eq_add_neg,shift] using l,r⟩

end GroupOptimization.DeltaModularIP.Shared.Preference

/-! # Orienting the candidates and reading their relative order -/

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Filter Sample Roles Oriented
open GroupOptimization.DeltaModularIP.Shared.Cross

private theorem contact {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}
    (obs : observes A P) {i u : Role A} (aligned' : aligned P i u) : hits P i u := by
  have diag : spatial P u u := ((lines obs).1 u u).mpr (.inl (equivalences.1.refl u))
  have live := ((Cross.read P (sampled obs).2 u u).2 diag).1
  rw [(hit obs i u).1, show (outer P).jump i = (outer P).jump u from aligned']
  exact (hit obs u u).1.mp live

private theorem turnFollows {h k : ℕ} (F : Frame h k) (d : Bool) (i u : ℤ) :
    follows F (track F i) (track F u) d (turn F d i u) := by
  by_cases h : follows F (track F i) (track F u) d false
  · simp [turn,h]
  obtain ⟨e,ok⟩ := compatible F (track F i) (track F u) d
  cases e
  · exact (h ok).elim
  · simpa [turn,h] using ok

theorem turnOfTrack :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i u b d, run i b d → aligned P i u →
      ∃ e, run u b e ∧ ∀ᶠ x in A.G.one, turn (A.world x) d (i.idx x) (u.idx x) = e := by
  intro X h k A P obs i u b d motion eq
  obtain ⟨e,prog⟩ := direction u b
  obtain ⟨f,fixed⟩ := stable A.G.one (fun x ↦ turn (A.world x) d (i.idx x) (u.idx x))
  have follow : ∀ᶠ x in A.G.one,
      follows (A.world x) (track (A.world x) (i.idx x)) (track (A.world x) (u.idx x)) d f := by
    filter_upwards [fixed] with x hx
    rw [← hx]
    exact turnFollows _ _ _ _
  have law := transfer i u u b d e f (detected obs _ _ _ _ motion (contact obs eq))
    (detected obs _ _ _ _ prog (contact obs rfl)) follow
  exact ⟨e,prog,fixed.mono fun _ hx ↦ hx.trans law⟩

theorem compare :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed GroupOptimization.DeltaModularIP.Shared.Alignment in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i u v b d, run i b d → aligned P i u → aligned P i v →
      ∀ᶠ x in A.G.one,
        earlier (A.world x) d (i.idx x) (u.idx x) (v.idx x) ↔ toward P b u v := by
  intro X h k A P obs i u v b d motion iu iv
  obtain ⟨e,prog,fixed⟩ := turnOfTrack obs i u b d motion iu
  have uv : aligned P u v := by
    unfold aligned at iu iv ⊢
    exact iu.symm.trans iv
  have live := contact obs uv
  have init := (braced obs u v b e (detected obs u v b e prog live)).2
  have opposite : (!face P u b) = face P u (!b) := by cases b <;> simp [face]
  filter_upwards [fixed,firstFace obs u b e prog,init,obs.diag u v (face P u (!b))]
    with x eq first start read
  unfold earlier
  rw [eq,first,opposite,start]
  unfold Oriented.val
  rw [read]
  exact sideTest obs u v b live

end GroupOptimization.DeltaModularIP.Shared.Preference

/-! # Excluding failures of the strict order on candidates -/

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Filter Roles

theorem firstChoiceOf (fail : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ), ¬ least F d i j (choice F d i j) →
      ∃ a b c, candidate F d i j a ∧ candidate F d i j b ∧ candidate F d i j c ∧
        earlier F d i a b ∧ earlier F d i b c ∧ (a = b ∨ ¬earlier F d i a c))) (cmp : (
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i u v b d, run i b d → aligned P i u → aligned P i v →
      ∀ᶠ x in A.G.one,
        earlier (A.world x) d (i.idx x) (u.idx x) (v.idx x) ↔ toward P b u v)) :
    open Finset Function in
    open scoped Classical in
    open Relations Border Timed Sample Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
      ∀ᶠ x in A.G.one,
        let F := A.world x
        least F d (i.idx x) (j.idx x) (choice F d (i.idx x) (j.idx x)) := by
  intro X h k A P obs loc i j b d pass
  by_contra notFirst
  have bad := Ultrafilter.eventually_not.mpr notFirst
  choose! a c e witness using fun x ↦ fail (A.world x) d (i.idx x) (j.idx x)
  have wrong := bad.mono witness
  obtain ⟨u,rfl⟩ := lift i j b d pass a (wrong.mono fun _ h ↦ h.1)
  obtain ⟨v,rfl⟩ := lift i j b d pass c (wrong.mono fun _ h ↦ h.2.1)
  obtain ⟨w,rfl⟩ := lift i j b d pass e (wrong.mono fun _ h ↦ h.2.2.1)
  have test := recognize obs loc i j b d pass
  have au := ((test u).mp (wrong.mono fun _ h ↦ h.1)).1
  have av := ((test v).mp (wrong.mono fun _ h ↦ h.2.1)).1
  have aw := ((test w).mp (wrong.mono fun _ h ↦ h.2.2.1)).1
  obtain ⟨_,irrefl,trans,_⟩ := sideOrder obs b
  obtain ⟨x,⟨_,_,_,uv,vw,issue⟩,uu',uv',vw',uw'⟩ :=
    (wrong.and ((cmp obs i u u b d pass.1 au au).and
      ((cmp obs i u v b d pass.1 au av).and
        ((cmp obs i v w b d pass.1 av aw).and (cmp obs i u w b d pass.1 au aw))))).exists
  rcases issue with eq | miss
  · rw [← eq] at uv
    exact irrefl u (uu'.mp uv)
  exact miss (uw'.mpr (trans u v w (uv'.mp uv) (vw'.mp vw)))

end GroupOptimization.DeltaModularIP.Shared.Preference

/-! # The least finite candidate selects a consecutive line -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem closestOf (first : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
      ∀ᶠ x in A.G.one,
        let F := A.world x
        least F d (i.idx x) (j.idx x) (choice F d (i.idx x) (j.idx x)))) (cmp : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i u v b d, run i b d → aligned P i u → aligned P i v →
      ∀ᶠ x in A.G.one,
        earlier (A.world x) d (i.idx x) (u.idx x) (v.idx x) ↔ toward P b u v)) :
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
      ∃ u : Role A, consecutive P b i u ∧
        ∀ᶠ x in A.G.one, choice (A.world x) d (i.idx x) (j.idx x) = u.idx x := by
  intro X h k A P obs loc i j b d pass
  have ok := first obs loc i j b d pass
  let f (x : X) := choice (A.world x) d (i.idx x) (j.idx x)
  obtain ⟨u,ef⟩ := lift i j b d pass f (ok.mono fun _ h ↦ h.1)
  have full : ∀ᶠ x in A.G.one, least (A.world x) d (i.idx x) (j.idx x) (u.idx x) := by
    rw [ef]
    exact ok
  have eu : eligible i j u d := full.mono fun _ h ↦ h.1
  have test := recognize obs loc i j b d pass
  obtain ⟨al,lt,whereU⟩ := (test u).mp eu
  refine ⟨u,⟨al,lt,?_⟩,Eventually.of_forall fun x ↦ congrFun ef.symm x⟩
  intro v av iv vu
  have vj : toward P b v j := by
    rcases whereU with eq|uj
    · exact ((sideOrder obs b).2.2.2 v u v j (equivalences.2.1.refl _)
        (equivalences.2.2.1 _ _ eq)).mp vu
    exact (sideOrder obs b).2.2.1 _ _ _ vu uj
  have ev : eligible i j v d := (test v).mpr ⟨av,iv,Or.inr vj⟩
  obtain ⟨x,small,cand,compare⟩ := (full.and (ev.and (cmp obs i v u b d pass.1 av al))).exists
  exact small.2 _ cand (compare.mpr vu)

end GroupOptimization.DeltaModularIP.Shared.Preference

end

/-! # Finite predecessor sets and witnesses to failure of choice -/

namespace GroupOptimization.DeltaModularIP.Shared.Preference

theorem minimal :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {I : Type} (S : Set I) (r : I → I → Prop), S.Finite → S.Nonempty →
      (∀ i ∈ S, ¬r i i) → (∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ S, r i j → r j u → r i u) →
        ∃ i ∈ S, ∀ j ∈ S, ¬r j i := by
  intro I S r fin ne irr trans
  let pred := fun i ↦ {j ∈ S | r j i}
  obtain ⟨i, hi, low⟩ := Set.exists_min_image S (fun i ↦ (pred i).ncard) fin ne
  refine ⟨i, hi, ?_⟩
  intro j hj ji
  have sub : pred j ⊂ pred i := by
    refine ⟨fun k hk ↦ ⟨hk.1, trans k hk.1 j hj i hi hk.2 ji⟩, ?_⟩
    exact fun rev ↦ irr j hj (rev (show j ∈ pred i from ⟨hj, ji⟩)).2
  exact (Set.ncard_lt_ncard sub (fin.subset fun _ e ↦ e.1)).not_ge (low j hj)

theorem failure :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ), ¬ least F d i j (choice F d i j) →
      ∃ a b c, candidate F d i j a ∧ candidate F d i j b ∧ candidate F d i j c ∧
        earlier F d i a b ∧ earlier F d i b c ∧ (a = b ∨ ¬earlier F d i a c) := by
  intro h k F d i j bad
  let S := {u | candidate F d i j u}
  have fin : S.Finite := by
    apply ((Set.finite_Ioo (0 : ℤ) F.n).insert j).subset
    intro u hu
    rcases hu with eq | h
    · exact .inl eq
    · exact .inr ⟨h.1, h.2.1⟩
  by_contra none
  have irr : ∀ u ∈ S, ¬earlier F d i u u := by
    intro u hu e
    exact none ⟨u, u, u, hu, hu, hu, e, e, .inl rfl⟩
  have ex : ∃ u, least F d i j u := by
    apply minimal S (earlier F d i) fin ⟨j, .inl rfl⟩ irr
    intro a ha b hb c hc ab bc
    by_contra ac
    exact none ⟨a, b, c, ha, hb, hc, ab, bc, .inr ac⟩
  apply bad
  rw [choice, dite_eq_left ex]
  exact ex.choose_spec

end GroupOptimization.DeltaModularIP.Shared.Preference

/-! # Recovering the proposal from a direction of the sample -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment
open GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

private theorem selectDir (F : Frame h k) (d : Bool) (i : ℤ) (a : Bool)
    (e : a = !entry F d i) : decide (a = entry F false i) = d := by
  subst a
  cases d
  · simp
  have h := (interval F false i i).2.1
  change entry F true i = _ at h
  simp [h]

theorem faithfulOf (closest : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
      ∃ u : Role A, consecutive P b i u ∧
        ∀ᶠ x in A.G.one, choice (A.world x) d (i.idx x) (j.idx x) = u.idx x)) (turnEq : (
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      ∀ i u b d, run i b d → aligned P i u →
      ∃ e, run u b e ∧ ∀ᶠ x in A.G.one, turn (A.world x) d (i.idx x) (u.idx x) = e)) :
    ∀ h k : ℕ, Partners.faithful (proposal h k) := by
  intro h k X A P obs loc i b
  obtain ⟨d,prog⟩ := direction i b
  obtain ⟨j,tag,pass⟩ := passageExists i b d prog
  obtain ⟨u,nearby,select⟩ := closest obs loc i j b d pass
  obtain ⟨e,advance,facing⟩ := turnEq obs i u b d prog nearby.1
  refine ⟨u,nearby,?_⟩
  filter_upwards [firstFace obs i b d prog,firstFace obs u b e advance,
    i.room 0,select,facing] with x src dst bounds chosen turnDir
  have coord := site_val (A.world x) (i.idx x) bounds.1.le (by omega)
  have dir := selectDir (A.world x) d (i.idx x) (face P i (!b))
    (by rw [src]; cases b <;> simp [face])
  have nextPos : j.idx x = nextSite (A.world x) d (i.idx x) := congrFun tag x
  dsimp only [proposal]
  rw [coord,dir,← nextPos,chosen,turnDir,dst]

end GroupOptimization.DeltaModularIP.Shared.Preference

end

/-! # A rule on all finite frames -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Preference

open Finset Function Filter
open scoped Classical

theorem firstChoice :
    open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
      ∀ᶠ x in A.G.one,
        let F := A.world x
        least F d (i.idx x) (j.idx x) (choice F d (i.idx x) (j.idx x)) := firstChoiceOf failure Preference.compare

theorem closest :
    open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}, observes A P →
      Local (outer P) → ∀ (i j : Role A) b d, passage i j b d →
      ∃ u : Role A, consecutive P b i u ∧
        ∀ᶠ x in A.G.one, choice (A.world x) d (i.idx x) (j.idx x) = u.idx x := closestOf firstChoice Preference.compare

theorem faithful :
    open Relations Border Timed Sample Roles Oriented GroupOptimization.DeltaModularIP.Shared.Alignment in
    open GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ h k : ℕ, Partners.faithful (proposal h k) := faithfulOf closest turnOfTrack

theorem proposals : Partners.Proposals := fun h k ↦ ⟨_,faithful h k⟩

end GroupOptimization.DeltaModularIP.Shared.Preference

end
