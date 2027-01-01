import GeneralDeltaIP.Paper3.WallDiskTriple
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
## Finding an empty face

Use the binary word of a triangle. Away from its vertices, equality
of the incident face colors propagates from the rim. Hence an empty
triangle has color zero along every edge outside the triangle. A
singleton face test then identifies its two sectors at a given corner.
-/

/-- Every edge off the proposed triangle has an endpoint reachable from
the rim without touching the three vertices. Stated by closure. -/
def Drains (a b : E → V) (H : Set E) (p : Fin 4 → V) (S : Set V) :=
  ∀ U : Set V, (∀ n, p n ∉ S → p n ∈ U) →
    (∀ x ∉ S, x ∈ U → ∀ y ∉ S, Adj a b H x y → y ∈ U) →
    ∀ i ∈ H, (a i ∉ S → a i ∈ U) ∧ (b i ∉ S → b i ∈ U)

theorem drain [Fintype E] {S : Set V} (old : Witness a b H p c d q)
    (empty : Drains a b H p S) (w : Bits F)
    (gap : ∀ n, w (q n) = 0)
    (flat : ∀ i ∈ H, (a i ∉ S ∨ b i ∉ S) → w (c i) = w (d i)) :
    ∀ i ∈ H, (a i ∉ S ∨ b i ∉ S) → w (c i) = 0 ∧ w (d i) = 0 := by
  let U := {v | ∀ i ∈ H, incident a b v i → w (c i) = 0 ∧ w (d i) = 0}
  have localEq (v) (out : v ∉ S) : ∃ z,
      (∀ i ∈ H, incident a b v i → w (c i) = z ∧ w (d i) = z) ∧
      ∀ n, p n = v ∨ p (finRotate 4 n) = v → w (q n) = z := by
    apply old.around v w
    rintro i hi (rfl|rfl)
    · exact flat _ hi (.inl out)
    exact flat _ hi (.inr out)
  have rim (n) (out : p n ∉ S) : p n ∈ U := by
    obtain ⟨t,eq,side⟩ := localEq _ out
    have zero := (side n (.inl rfl)).symm.trans (gap n)
    rw [zero] at eq
    exact eq
  have step (v) (_ : v ∉ S) (hv : v ∈ U) (u) (out : u ∉ S) (edge : Adj a b H v u) :
      u ∈ U := by
    obtain ⟨t,eq,_⟩ := localEq _ out
    obtain ⟨i,hi,ends⟩ := edge
    have zero := (eq _ hi (ends.symm.imp And.left And.right)).1.symm.trans
      (hv i hi (ends.imp And.left And.right)).1
    rw [zero] at eq
    exact eq
  intro i hi outside
  have res := empty U rim step i hi
  rcases outside with l|r
  · exact res.1 l _ hi (.inl rfl)
  exact res.2 r _ hi (.inr rfl)

theorem swapSides [Fintype E] (old : Witness a b H p c d q) (P : E → Prop) [DecidablePred P] :
    Witness a b H p (fun i ↦ if P i then d i else c i)
      (fun i ↦ if P i then c i else d i) q := by
  constructor
  · intro v s
    rw [old.law]
    refine exists_congr fun w ↦ and_congr_left' (forall_congr' fun i ↦
      forall_congr' fun _ ↦ ?_)
    dsimp only
    split <;> simp only [add_comm]
  intro x w flat
  obtain ⟨t,same,gap⟩ := old.around x w (by
    intro i hi inc
    have eq := flat i hi inc
    dsimp only at eq
    split at eq
    · exact eq.symm
    exact eq)
  refine ⟨t,?_,gap⟩
  intro i hi inc
  dsimp only
  split
  · exact (same i hi inc).symm
  exact same i hi inc

theorem triangleCorner [Fintype E] (old : Witness a b H p c d q)
    (xy : Edge a b H x y j) (xz : Edge a b H x z k) (yz : Edge a b H y z i)
    (unique : ∀ t ∈ H, a t ∈ ({x,y,z} : Set V) → b t ∈ ({x,y,z} : Set V) →
      t = j ∨ t = k ∨ t = i)
    (empty : Drains a b H p {x,y,z}) :
    ∃ (l r : E → F) (u : F), Witness a b H p l r q ∧ Corner a b H x j k l r q u := by
  have jk := xy.split xz yz.diff
  have ji : j ≠ i := by
    rintro rfl
    exact ((yz.inc _).mp ((xy.inc _).mpr (.inl rfl))).elim xy.diff xz.diff
  have ki : k ≠ i := by
    rintro rfl
    exact ((yz.inc _).mp ((xz.inc _).mpr (.inl rfl))).elim xy.diff xz.diff
  let T : Set V := {x,y,z}
  let v : Bits E := Pi.single j 1 + Pi.single k 1 + Pi.single i 1
  have cycle : Faces.cycle a b H p v 0 := by
    intro w
    rw [show Faces.rim p w 0 = 0 by simp [Faces.rim],add_zero]
    unfold v
    rw [dotProduct_add,dotProduct_add,dotProduct_single,dotProduct_single,dotProduct_single,
      wordEdge xy,wordEdge xz,wordEdge yz,mul_one,mul_one,mul_one,add_add_add_comm (w x),
      CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]
  obtain ⟨w,read,gap⟩ := (old.law v 0).mp cycle
  have gapZero (n) : w (q n) = 0 := congrFun gap n
  have halo (t) (ht : t ∈ H) (off : t ≠ j) (off' : t ≠ k) (off'' : t ≠ i) :
      w (c t) = 0 ∧ w (d t) = 0 := by
    apply drain old empty w gapZero _ t ht
    · by_contra! both
      exact (unique t ht both.1 both.2).elim off fun h ↦ h.elim off' off''
    intro l hl outside
    have avoid {a' b' : V} (edge : Edge a b H a' b' l) (ha : a' ∈ T) (hb : b' ∈ T) :
        False := by
      rcases edge.ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact outside.elim (fun n ↦ n ha) (fun n ↦ n hb)
      exact outside.elim (fun n ↦ n hb) (fun n ↦ n ha)
    have a' : l ≠ j := by rintro rfl; exact avoid xy (.inl rfl) (.inr (.inl rfl))
    have b' : l ≠ k := by rintro rfl; exact avoid xz (.inl rfl) (.inr (.inr rfl))
    have c' : l ≠ i := by rintro rfl; exact avoid yz (.inr (.inl rfl)) (.inr (.inr rfl))
    apply (sumZero _ _).mp
    rw [read l hl]
    simp [v,a',b',c']
  let l (t) := if w (c t) = 0 then d t else c t
  let r (t) := if w (c t) = 0 then c t else d t
  have disk : Witness a b H p l r q := swapSides old (fun t ↦ w (c t) = 0)
  have hot (t) (ht : t ∈ H) (one : v t = 1) : w (l t) = 1 ∧ w (r t) = 0 := by
    have eq := (read t ht).trans one
    unfold l r
    rw [apply_ite w,apply_ite w]
    exact (by decide : ∀ u v : ZMod 2, u + v = 1 →
      (if u = 0 then v else u) = 1 ∧ (if u = 0 then u else v) = 0) _ _ eq
  have left := hot j xy.mem (by simp [v,jk,ji])
  have right := hot k xz.mem (by simp [v,jk.symm,ki])
  have cold (t) (ht : t ∈ H) (tj : t ≠ j) (tk : t ≠ k) (ti : t ≠ i) :
      w (l t) = 0 ∧ w (r t) = 0 := by
    have zero := halo t ht tj tk ti
    simp [l,r,zero]
  have diff (f) (hf : w f = 0) : f ≠ l j := by
    rintro rfl
    exact zero_ne_one (hf.symm.trans left.1)
  have common : l k = l j := by
    by_contra ne
    let t : Bits F := Pi.single (l j) 1
    let m := t (l i) + t (r i)
    have test : sides l r H q (Pi.single j 1 + Pi.single i m) (0 : Bits (Fin 4)) := by
      refine ⟨t,?_,funext fun n ↦ Pi.single_eq_of_ne (diff _ (gapZero n)) _⟩
      intro e he
      by_cases ej : e = j
      · subst e
        simp [t,diff _ left.2,ji]
      by_cases ei : e = i
      · subst e
        simp [ej,m]
      by_cases ek : e = k
      · subst e
        simp [t,ne,diff _ right.2,ej,ei]
      have out := cold e he ej ek ei
      simp [t,diff _ out.1,diff _ out.2,ej,ei]
    have impossible := (disk.law _ _).mpr test (Pi.single x 1)
    rw [dotProduct_add,dotProduct_single,dotProduct_single,wordEdge xy,wordEdge yz] at impossible
    simp [Faces.rim,xy.diff.symm,xz.diff.symm] at impossible
  refine ⟨l,r,l j,disk,rfl,common,?_,fun n ↦ diff _ (gapZero n)⟩
  intro e he inc
  by_cases ej : e = j
  · subst e; exact ⟨diff _ left.2,fun h ↦ (h rfl).elim⟩
  by_cases ek : e = k
  · subst e; exact ⟨diff _ right.2,fun _ h ↦ (h rfl).elim⟩
  have ei : e ≠ i := by
    rintro rfl
    exact ((yz.inc _).mp inc).elim xy.diff xz.diff
  have out := cold e he ej ek ei
  exact ⟨diff _ out.2,fun _ _ ↦ diff _ out.1⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
