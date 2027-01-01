import GeneralDeltaIP.Paper3.WallDiskBase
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

/-! ## Elementary changes of a combinatorial disk -/

structure Fresh (a b : E → V) (H : Set E) (p : Fin 4 → V) (o : V) : Prop where
  ends : ∀ i ∈ H, ¬ incident a b o i
  rim : ∀ i, p i ≠ o

structure Arm (a b : E → V) (o x : V) (e : E) : Prop where
  center : a e = o
  leaf : b e = x
  distinct : x ≠ o

structure Edge (a b : E → V) (H : Set E) (x y : V) (i : E) : Prop where
  mem : i ∈ H
  ends : Interior.join a b i x y
  diff : x ≠ y

theorem Arm.inc (h : Arm a b o x e) (v : V) : incident a b v e ↔ v = o ∨ v = x := by
  simp only [incident,h.center,h.leaf,eq_comm]

theorem Fresh.out (h : Fresh a b H p o) (r : Arm a b o x e) : e ∉ H :=
  fun he ↦ h.ends e he (.inl r.center)

theorem Arm.diff (l : Arm a b o x e) (r : Arm a b o y f) (ne : x ≠ y) : e ≠ f :=
  fun eq ↦ ne (l.leaf.symm.trans ((congrArg b eq).trans r.leaf))

theorem Edge.inc (h : Edge a b H x y i) (v : V) : incident a b v i ↔ v = x ∨ v = y := by
  rcases h.ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [incident,l,r,eq_comm,or_comm]

theorem Edge.split (l : Edge a b H x y i) (r : Edge a b H x z j) (ne : y ≠ z) : i ≠ j := by
  rintro rfl
  exact ((r.inc y).mp ((l.inc y).mpr (.inr rfl))).elim l.diff.symm ne

theorem wordEdge (h : Edge a b H x y i) (w : Bits V) :
    Surface.word a b H w i = w x + w y := by
  change H.indicator (Clique.cuts a b w) i = _
  rw [Set.indicator_of_mem h.mem]
  change w (a i) + w (b i) = _
  rcases h.ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [l,r,add_comm]

theorem centerSilent [Fintype E] (h : Fresh a b H p o) (v : Bits E) (s : Bits (Fin 4)) :
    Surface.word a b H (Pi.single o 1) ⬝ᵥ v = 0 ∧
      Faces.rim p (Pi.single o 1) s = 0 := by
  constructor
  · rw [sum_word]
    apply Finset.sum_eq_zero
    intro t ht
    have absent := h.ends t (Set.mem_toFinset.mp ht)
    unfold incident at absent
    simp only [Pi.single_eq_of_ne (not_or.mp absent).1,Pi.single_eq_of_ne (not_or.mp absent).2,
      add_zero,zero_mul]
  unfold Faces.rim
  exact Finset.sum_eq_zero fun t _ ↦ by simp [Pi.single_eq_of_ne,h.rim]

theorem wordArm [Fintype E] (new : e ∉ H) (r : Arm a b o x e) (w : Bits V) (v : Bits E) :
    Surface.word a b (insert e H) w ⬝ᵥ v =
      (w o + w x)*v e + Surface.word a b H w ⬝ᵥ v := by
  have eq : Surface.word a b (insert e H) w =
      Surface.word a b H w + Pi.single e (Clique.cuts a b w e) := by
    funext i
    change (insert e H).indicator (Clique.cuts a b w) i =
      H.indicator (Clique.cuts a b w) i + (Pi.single e (Clique.cuts a b w e) : Bits E) i
    by_cases h : i = e
    · subst i
      simp [new]
    by_cases hi : i ∈ H <;> simp [h,hi]
  rw [eq,add_dotProduct,single_dotProduct,add_comm]
  change (w (a e) + w (b e)) * _ + _ = _
  rw [r.center,r.leaf]

theorem sumZero (u v : ZMod 2) : u + v = 0 ↔ u = v := by
  constructor
  · intro eq
    exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero v).symm)
  rintro rfl
  exact CharTwo.add_self_eq_zero _

theorem sumPair (u v s t : ZMod 2) : (u+s)*t + (u+v)*t = (s+v)*t := by
  rw [← add_mul,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

theorem twoCycle [Fintype E] (h : Fresh a b H p o) (l : Arm a b o x e)
    (r : Arm a b o y f) (jxy : Edge a b H x y j) (v : Bits E) (s : Bits (Fin 4)) :
    Faces.cycle a b (insert e (insert f H)) p v s ↔
      v e = v f ∧ Faces.cycle a b H p (v + Pi.single j (v f)) s := by
  have step (w : Bits V) := wordArm (H := insert f H)
    (by simp [l.diff r jxy.diff,h.out l]) l w v
  have same (eq : v e = v f) (w : Bits V) : Surface.word a b (insert e (insert f H)) w ⬝ᵥ v =
      Surface.word a b H w ⬝ᵥ (v + Pi.single j (v f)) := by
    rw [step,wordArm (h.out r) r,eq,← add_assoc,sumPair,dotProduct_add,
      dotProduct_single,wordEdge jxy,add_comm]
  constructor
  · intro cyc
    have zero := cyc (Pi.single o 1)
    obtain ⟨old,gap⟩ := centerSilent h v s
    rw [step,wordArm (h.out r) r,old,gap] at zero
    have eq : v e = v f := (sumZero _ _).mp
      (by simpa [Pi.single_eq_of_ne,l.distinct,r.distinct] using zero)
    exact ⟨eq,fun w ↦ by rw [← same eq]; exact cyc w⟩
  exact fun ⟨eq,cyc⟩ w ↦ by rw [same eq]; exact cyc w

theorem threeCycle [Fintype E] (h : Fresh a b H p o) (l : Arm a b o x e)
    (r : Arm a b o y f) (t : Arm a b o z g) (jxy : Edge a b H x y j)
    (kxz : Edge a b H x z k) (yz : y ≠ z) (v : Bits E) (s : Bits (Fin 4)) :
    Faces.cycle a b (insert e (insert f (insert g H))) p v s ↔
      v e = v f + v g ∧ Faces.cycle a b H p (v + Pi.single j (v f) + Pi.single k (v g)) s := by
  have step (w : Bits V) := wordArm (H := insert f (insert g H))
    (by simp [l.diff r jxy.diff,l.diff t kxz.diff,h.out l]) l w v
  have step' (w : Bits V) := wordArm (H := insert g H) (by simp [r.diff t yz,h.out r]) r w v
  have same (eq : v e = v f + v g) (w : Bits V) :
      Surface.word a b (insert e (insert f (insert g H))) w ⬝ᵥ v =
      Surface.word a b H w ⬝ᵥ (v + Pi.single j (v f) + Pi.single k (v g)) := by
    rw [step,step',wordArm (h.out t) t,eq,mul_add,dotProduct_add,dotProduct_add,
      dotProduct_single,dotProduct_single,wordEdge jxy,wordEdge kxz,
      ← sumPair (w o) (w y) (w x) (v f),← sumPair (w o) (w z) (w x) (v g)]
    abel
  constructor
  · intro cyc
    have zero := cyc (Pi.single o 1)
    obtain ⟨old,gap⟩ := centerSilent h v s
    rw [step,step',wordArm (h.out t) t,old,gap] at zero
    have eq : v e = v f + v g := (sumZero _ _).mp
      (by simpa [Pi.single_eq_of_ne,l.distinct,r.distinct,t.distinct] using zero)
    exact ⟨eq,fun w ↦ by rw [← same eq]; exact cyc w⟩
  exact fun ⟨eq,cyc⟩ w ↦ by rw [same eq]; exact cyc w

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
