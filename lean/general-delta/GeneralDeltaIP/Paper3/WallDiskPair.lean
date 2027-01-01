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

/-! ## Stars with one or two rays -/

variable [Fintype E]

theorem oneDisk (h : Fresh a b H p o) (l : Arm a b o x e)
    (disk : Faces.Disk a b H p) : Faces.Disk a b (insert e H) p := by
  obtain ⟨F,_,_,c,d,q,old⟩ := disk
  obtain ⟨u,anch⟩ := Faces.Addition.anchor old.around x
  let L (i : E) := if i = e then u else c i
  let R (i : E) := if i = e then u else d i
  have eq (i : E) (hi : i ∈ H) : L i = c i ∧ R i = d i := by
    have ne : i ≠ e := fun t ↦ h.out l (t ▸ hi)
    simp [L,R,ne]
  have le : L e = u := by simp [L]
  have re : R e = u := by simp [R]
  refine ⟨F,inferInstance,inferInstance,L,R,q,?_,?_⟩
  · intro v s
    constructor
    · intro cyc
      have silent := cyc (Pi.single o 1)
      obtain ⟨zero,rim⟩ := centerSilent h v s
      rw [wordArm (h.out l) l,zero,rim] at silent
      have ve : v e = 0 := by simpa [Pi.single_eq_of_ne,l.distinct] using silent
      have orig : Faces.cycle a b H p v s := by
        intro w
        have one := cyc w
        rwa [wordArm (h.out l) l,ve,mul_zero,zero_add] at one
      obtain ⟨z,same,gap⟩ := (old.law v s).mp orig
      refine ⟨z,?_,gap⟩
      rintro i (rfl|hi)
      · rw [le,re,CharTwo.add_self_eq_zero,ve]
      rw [(eq i hi).1,(eq i hi).2,same i hi]
    rintro ⟨z,same,gap⟩ w
    have ve := same e (.inl rfl)
    rw [le,re,CharTwo.add_self_eq_zero] at ve
    rw [wordArm (h.out l) l,← ve,mul_zero,zero_add]
    apply (old.law v s).mpr _ w
    exact ⟨z,fun i hi ↦ by rw [← (eq i hi).1,← (eq i hi).2]; exact same i (.inr hi),gap⟩
  intro y z flat
  have back (i : E) (hi : i ∈ H) (hy : incident a b y i) : z (c i) = z (d i) := by
    rw [← (eq i hi).1,← (eq i hi).2]
    exact flat i (.inr hi) hy
  have result : ∃ w, (incident a b y e → z u = w) ∧
      (∀ i ∈ H, incident a b y i → z (c i) = w ∧ z (d i) = w) ∧
      ∀ k, p k = y ∨ p (finRotate 4 k) = y → z (q k) = w := by
    by_cases inc : incident a b y e
    · rcases (l.inc y).mp inc with rfl|rfl
      · exact ⟨z u,fun _ ↦ rfl,fun i hi touch ↦ (h.ends i hi touch).elim,
          fun i hit ↦ (hit.elim (h.rim _) (h.rim _)).elim⟩
      exact ⟨z u,fun _ ↦ rfl,anch z back⟩
    obtain ⟨w,ok⟩ := old.around y z back
    exact ⟨w,fun h ↦ (inc h).elim,ok⟩
  obtain ⟨w,base,edges,gaps⟩ := result
  refine ⟨w,?_,gaps⟩
  rintro i (rfl|hi) inc
  · rw [le,re]; exact ⟨base inc,base inc⟩
  rw [(eq i hi).1,(eq i hi).2]
  exact edges i hi inc

theorem twoDisk (h : Fresh a b H p o) (l : Arm a b o x e) (r : Arm a b o y f)
    (edge : Edge a b H x y j) (disk : Faces.Disk a b H p) :
    Faces.Disk a b (insert e (insert f H)) p := by
  obtain ⟨F,_,_,c,d,q,old⟩ := disk
  let L (i : E) := if i = e ∨ i = f ∨ i = j then none else some (c i)
  let R (i : E) := if i = e ∨ i = f then some (c j) else some (d i)
  have le : L e = none := by simp [L]
  have re : R e = some (c j) := by simp [R]
  have lf : L f = none := by simp [L]
  have rf : R f = some (c j) := by simp [R]
  have lj : L j = none := by simp [L]
  have distinct (i : E) (hi : i ∈ H) : i ≠ e ∧ i ≠ f :=
    ⟨fun t ↦ h.out l (t ▸ hi),fun t ↦ h.out r (t ▸ hi)⟩
  have right (i) (hi : i ∈ H) : R i = some (d i) := by
    simp [R,(distinct i hi).1,(distinct i hi).2]
  have left (i) (hi : i ∈ H) (ne : i ≠ j) : L i = some (c i) := by
    simp [L,(distinct i hi).1,(distinct i hi).2,ne]
  refine ⟨Option F,inferInstance,inferInstance,L,R,some ∘ q,?_,?_⟩
  · intro v s
    rw [twoCycle h l r edge,old.law]
    constructor
    · rintro ⟨same,z,read,gap⟩
      let w : Bits (Option F) := fun t ↦ t.elim (v f + z (c j)) z
      have val : w none + w (some (c j)) = v f := by
        change v f + z (c j) + z (c j) = _
        rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      refine ⟨w,?_,gap⟩
      rintro i (rfl|rfl|hi)
      · rw [le,re,val,same]
      · rw [lf,rf,val]
      rw [right i hi]
      have get := read i hi
      by_cases eq : i = j
      · subst i
        rw [lj]
        rw [Pi.add_apply,Pi.single_eq_same] at get
        change v f + z (c j) + z (d j) = _
        rw [add_assoc,get,add_comm (v j),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      rw [left i hi eq]
      rw [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero] at get
      exact get
    rintro ⟨z,read,gap⟩
    have ev := read e (.inl rfl)
    have fv := read f (.inr (.inl rfl))
    rw [le,re] at ev
    rw [lf,rf] at fv
    refine ⟨ev.symm.trans fv,z ∘ some,?_,gap⟩
    intro i hi
    have val := read i (.inr (.inr hi))
    rw [right i hi] at val
    by_cases eq : i = j
    · subst i
      rw [lj] at val
      rw [Pi.add_apply,Pi.single_eq_same,← val,← fv,
        add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
      rfl
    rw [left i hi eq] at val
    rw [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero]
    exact val
  intro v z flat
  have root (touch : v = o ∨ v = x ∨ v = y) : z none = z (some (c j)) := by
    rcases touch with h|h|h
    · simpa only [le,re] using flat e (.inl rfl) ((l.inc _).mpr (.inl h))
    · simpa only [le,re] using flat e (.inl rfl) ((l.inc _).mpr (.inr h))
    simpa only [lf,rf] using flat f (.inr (.inl rfl)) ((r.inc _).mpr (.inr h))
  have restore (i) (hi : i ∈ H) (inc : incident a b v i) : z (L i) = z (some (c i)) := by
    by_cases eq : i = j
    · subst i
      rw [lj]
      exact root (.inr ((edge.inc _).mp inc))
    rw [left i hi eq]
  have back (i) (hi : i ∈ H) (inc : incident a b v i) :
      (z ∘ some) (c i) = (z ∘ some) (d i) := by
    have eq := flat i (.inr (.inr hi)) inc
    rw [restore i hi inc,right i hi] at eq
    exact eq
  by_cases center : v = o
  · subst v
    refine ⟨z none,?_,fun k hk ↦ (hk.elim (h.rim _) (h.rim _)).elim⟩
    rintro i (rfl|rfl|hi) inc
    · rw [le,re]; exact ⟨rfl,(root (.inl rfl)).symm⟩
    · rw [lf,rf]; exact ⟨rfl,(root (.inl rfl)).symm⟩
    exact (h.ends _ hi inc).elim
  obtain ⟨w,same,gap⟩ := old.around v (z ∘ some) back
  have both (hit : v = x ∨ v = y) : z none = w ∧ z (some (c j)) = w := by
    have eq := (same j edge.mem ((edge.inc _).mpr hit)).1
    exact ⟨(root (.inr hit)).trans eq,eq⟩
  refine ⟨w,?_,gap⟩
  rintro i (rfl|rfl|hi) inc
  · rw [le,re]
    exact both (.inl (((l.inc _).mp inc).resolve_left center))
  · rw [lf,rf]
    exact both (.inr (((r.inc _).mp inc).resolve_left center))
  rw [restore _ hi inc,right _ hi]
  exact same i hi inc

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
