import GeneralDeltaIP.Paper3.WallDiskOps
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical


open Faces Angular
open scoped Matrix

variable {E V F : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V}
    {c d : E → F} {q : Fin 4 → F} {u : F}
    {x y z o : V} {i j k e f g : E}

/-!
## Replacing a facial triangle by a three-ray star

Keep the old triangle as auxiliary edges. Two new faces replace its
corners at j and k, and the remainder of the old face is the third
new triangle. At their common vertex x both sectors must be updated.
-/

structure Corner (a b : E → V) (H : Set E) (x : V) (j k : E)
    (c d : E → F) (q : Fin 4 → F) (u : F) : Prop where
  first : c j = u
  second : c k = u
  isolated : ∀ i ∈ H, incident a b x i →
    d i ≠ u ∧ (i ≠ j → i ≠ k → c i ≠ u)
  internal : ∀ n, q n ≠ u

abbrev alpha (F : Type) : F ⊕ Bool := .inr false
abbrev beta (F : Type) : F ⊕ Bool := .inr true

structure Split (H : Set E) (e f g j k : E) (c d : E → F) (u : F) (L R : E → F ⊕ Bool) :
    Prop where
  le : L e = alpha F
  lf : L f = alpha F
  lg : L g = beta F
  re : R e = beta F
  rf : R f = Sum.inl u
  rg : R g = Sum.inl u
  lj : L j = alpha F
  lk : L k = beta F
  right : ∀ i ∈ H, R i = Sum.inl (d i)
  left : ∀ i ∈ H, i ≠ j → i ≠ k → L i = Sum.inl (c i)

theorem splitDisk (h : Fresh a b H p o) (l : Arm a b o x e)
    (r : Arm a b o y f) (t : Arm a b o z g) (xy : Edge a b H x y j)
    (xz : Edge a b H x z k) (yz : y ≠ z) (c d : E → F) (u : F) :
    ∃ L R, Split H e f g j k c d u L R := by
  let L (i : E) := if i = e ∨ i = f ∨ i = j then alpha F
    else if i = g ∨ i = k then beta F else Sum.inl (c i)
  let R (i : E) := if i = e then beta F
    else if i = f ∨ i = g then Sum.inl u else Sum.inl (d i)
  have distinct (i) (hi : i ∈ H) : i ≠ e ∧ i ≠ f ∧ i ≠ g :=
    ⟨fun a ↦ h.out l (a ▸ hi),fun a ↦ h.out r (a ▸ hi),fun a ↦ h.out t (a ▸ hi)⟩
  obtain ⟨ke,kf,_⟩ := distinct k xz.mem
  have gj := Ne.symm (distinct j xy.mem).2.2
  have kj := Ne.symm (xy.split xz yz)
  have ge := Ne.symm (l.diff t xz.diff)
  have gf := Ne.symm (r.diff t yz)
  have fe := Ne.symm (l.diff r xy.diff)
  refine ⟨L,R,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp [L,R,ge,gf,gj,fe,ke,kf,kj]
  · intro i hi
    obtain ⟨ie,if',ig⟩ := distinct i hi
    simp [R,ie,if',ig]
  intro i hi ij ik
  obtain ⟨ie,if',ig⟩ := distinct i hi
  simp [L,ie,if',ig,ij,ik]

variable {L R : E → F ⊕ Bool}

theorem splitSides (pos : Corner a b H x j k c d q u)
    (split : Split H e f g j k c d u L R) (ne : j ≠ k) (v : Bits E) (s : Bits (Fin 4)) :
    sides L R (insert e (insert f (insert g H))) (Sum.inl ∘ q) v s ↔
      v e = v f + v g ∧ sides c d H q (v + Pi.single j (v f) + Pi.single k (v g)) s := by
  constructor
  · rintro ⟨w,read,gap⟩
    have ev := read _ (.inl rfl)
    have fv := read _ (.inr (.inl rfl))
    have gv := read _ (.inr (.inr (.inl rfl)))
    rw [split.le,split.re] at ev
    rw [split.lf,split.rf] at fv
    rw [split.lg,split.rg] at gv
    refine ⟨?_,w ∘ Sum.inl,?_,gap⟩
    · rw [← ev,← fv,← gv,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    intro i hi
    have val := read i (.inr (.inr (.inr hi)))
    rw [split.right i hi] at val
    simp only [Pi.add_apply,comp_apply]
    by_cases eq : i = j
    · subst i
      rw [split.lj] at val
      rw [Pi.single_eq_same,Pi.single_eq_of_ne ne,add_zero,pos.first,← val,← fv,
        add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
    rw [Pi.single_eq_of_ne eq,add_zero]
    by_cases same : i = k
    · subst i
      rw [split.lk] at val
      rw [Pi.single_eq_same,pos.second,← val,← gv,
        add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
    rw [Pi.single_eq_of_ne same,add_zero]
    rwa [split.left i hi eq same] at val
  rintro ⟨eq,w,read,gap⟩
  let z : Bits (F ⊕ Bool) := Sum.elim w (fun b ↦ (if b then v g else v f) + w u)
  have fst : z (alpha F) = v f + w u := rfl
  have snd : z (beta F) = v g + w u := rfl
  have old (i) : z (.inl i) = w i := rfl
  refine ⟨z,?_,gap⟩
  rintro i (rfl|rfl|rfl|hi)
  · rw [split.le,split.re,fst,snd,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,eq]
  · rw [split.lf,split.rf,fst,old,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · rw [split.lg,split.rg,snd,old,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [split.right i hi,old]
  have val := read i hi
  simp only [Pi.add_apply] at val
  by_cases ij : i = j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_of_ne ne,add_zero,pos.first] at val
    rw [split.lj,fst,add_assoc,val,add_comm (v j),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [Pi.single_eq_of_ne ij,add_zero] at val
  by_cases ik : i = k
  · subst i
    rw [Pi.single_eq_same,pos.second] at val
    rw [split.lk,snd,add_assoc,val,add_comm (v k),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [Pi.single_eq_of_ne ik,add_zero] at val
  rw [split.left i hi ij ik,old,val]

theorem splitAround (h : Fresh a b H p o) (l : Arm a b o x e)
    (r : Arm a b o y f) (t : Arm a b o z g) (xy : Edge a b H x y j)
    (xz : Edge a b H x z k) (pos : Corner a b H x j k c d q u)
    (split : Split H e f g j k c d u L R) (old : adjacent a b H p c d q) :
    adjacent a b (insert e (insert f (insert g H))) p L R (Sum.inl ∘ q) := by
  intro v w flat
  have we (hit : v = o ∨ v = x) : w (alpha F) = w (beta F) := by
    rw [← split.le,← split.re]
    exact flat e (.inl rfl) ((l.inc _).mpr hit)
  have wf (hit : v = o ∨ v = y) : w (alpha F) = w (.inl u) := by
    rw [← split.lf,← split.rf]
    exact flat f (.inr (.inl rfl)) ((r.inc _).mpr hit)
  have wg (hit : v = o ∨ v = z) : w (beta F) = w (.inl u) := by
    rw [← split.lg,← split.rg]
    exact flat g (.inr (.inr (.inl rfl))) ((t.inc _).mpr hit)
  by_cases center : v = o
  · subst v
    refine ⟨w (Sum.inl u),?_,fun _ hi ↦ (hi.elim (h.rim _) (h.rim _)).elim⟩
    rintro i (rfl|rfl|rfl|hi) inc
    · rw [split.le,split.re,wf (.inl rfl),wg (.inl rfl)]; exact ⟨rfl,rfl⟩
    · rw [split.lf,split.rf,wf (.inl rfl)]; exact ⟨rfl,rfl⟩
    · rw [split.lg,split.rg,wg (.inl rfl)]; exact ⟨rfl,rfl⟩
    exact (h.ends _ hi inc).elim
  let b' (d : F) := if v = x ∧ d = u then w (alpha F) else w (.inl d)
  have around (i) (hi : i ∈ H) (inc : incident a b v i) :
      w (L i) = b' (c i) ∧ w (R i) = b' (d i) := by
    rw [split.right i hi]
    have out : ¬ (v = x ∧ d i = u) :=
      fun h ↦ (pos.isolated i hi (h.1 ▸ inc)).1 h.2
    refine ⟨?_,(ite_eq_right out).symm⟩
    by_cases ij : i = j
    · subst i
      rw [split.lj,pos.first]
      rcases (xy.inc _).mp inc with left|right
      · simp [b',left]
      simp [b',right,xy.diff.symm,wf (.inr right)]
    by_cases ik : i = k
    · subst i
      rw [split.lk,pos.second]
      rcases (xz.inc _).mp inc with left|right
      · simpa [b',left] using (we (.inr left)).symm
      simp [b',right,xz.diff.symm,wg (.inr right)]
    rw [split.left i hi ij ik]
    exact (ite_eq_right (show ¬ (v = x ∧ c i = u) from
      fun h ↦ (pos.isolated _ hi (h.1 ▸ inc)).2 ij ik h.2)).symm
  have back (i) (hi : i ∈ H) (inc : incident a b v i) : b' (c i) = b' (d i) := by
    rw [← (around i hi inc).1,← (around i hi inc).2]
    exact flat i (.inr (.inr (.inr hi))) inc
  obtain ⟨value,same,gaps⟩ := old v b' back
  refine ⟨value,?_,?_⟩
  · rintro i (rfl|rfl|rfl|hi) inc
    · have vx := ((l.inc _).mp inc).resolve_left center
      have touch := (xy.inc _).mpr (.inl vx)
      have eq := (around _ xy.mem touch).1.trans (same _ xy.mem touch).1
      rw [split.lj] at eq
      rw [split.le,split.re]
      exact ⟨eq,(we (.inr vx)).symm.trans eq⟩
    · have vy := ((r.inc _).mp inc).resolve_left center
      have touch := (xy.inc _).mpr (.inr vy)
      have eq := (around _ xy.mem touch).1.trans (same _ xy.mem touch).1
      rw [split.lj] at eq
      rw [split.lf,split.rf]
      exact ⟨eq,(wf (.inr vy)).symm.trans eq⟩
    · have vz := ((t.inc _).mp inc).resolve_left center
      have touch := (xz.inc _).mpr (.inr vz)
      have eq := (around _ xz.mem touch).1.trans (same _ xz.mem touch).1
      rw [split.lk] at eq
      rw [split.lg,split.rg]
      exact ⟨eq,(wg (.inr vz)).symm.trans eq⟩
    rw [(around _ hi inc).1,(around _ hi inc).2]
    exact same i hi inc
  intro n hn
  simpa [b',pos.internal n] using gaps n hn

theorem threeDisk [Fintype E] [Fintype F] (h : Fresh a b H p o)
    (l : Arm a b o x e) (r : Arm a b o y f) (t : Arm a b o z g) (xy : Edge a b H x y j)
    (xz : Edge a b H x z k) (yz : y ≠ z) (old : Witness a b H p c d q)
    (pos : Corner a b H x j k c d q u) :
    Faces.Disk a b (insert e (insert f (insert g H))) p := by
  obtain ⟨L,R,sp⟩ := splitDisk h l r t xy xz yz c d u
  refine ⟨F ⊕ Bool,inferInstance,inferInstance,L,R,Sum.inl ∘ q,?_,
    splitAround h l r t xy xz pos sp old.around⟩
  intro v s
  rw [splitSides pos sp (xy.split xz yz),threeCycle h l r t xy xz yz,old.law]

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
