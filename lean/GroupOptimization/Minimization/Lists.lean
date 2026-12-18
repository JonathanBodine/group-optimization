import GroupOptimization.Minimization.Masks

/-!
# Explicit lists represented by vectors
-/

namespace GroupOptimization.GroupSFM.Machine

namespace Value

def list {α : Type*} (enc : α → Value) (xs : List α) : Value :=
  .vec xs.length fun i ↦ enc (xs.get i)

theorem vec_eq {n m : ℕ} {x : Fin n → Value} {y : Fin m → Value}
    (h : n = m) (he : ∀ i j, i.val = j.val → x i = y j) : vec n x = vec m y := by
  subst m
  rw [show x = y from funext fun i ↦ he i i rfl]

variable {α β : Type*} {enc : α → Value} {xs : List α}

theorem list_map (e : β → Value) (f : α → β) (l : List α) :
    list e (l.map f) = list (fun a ↦ e (f a)) l := by
  refine vec_eq (List.length_map f) fun i j h ↦ ?_
  simp only [List.get_eq_getElem, List.getElem_map, h]

theorem list_mem {a : α} (h : a ∈ xs) :
    (enc a).words ≤ (list enc xs).words ∧ (enc a).width ≤ (list enc xs).width := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  refine ⟨?_, Finset.le_sup (f := fun j ↦ (enc (xs.get j)).width) (Finset.mem_univ i)⟩
  have hs := Finset.single_le_sum (f := fun j ↦ (enc (xs.get j)).words)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simp only [list, words]
  omega

theorem list_words {w : ℕ} (h : ∀ a ∈ xs, (enc a).words ≤ w) :
    (list enc xs).words ≤ xs.length * w + xs.length + 1 := by
  simp only [list, words]
  gcongr
  calc
    _ ≤ ∑ _i : Fin xs.length, w := Finset.sum_le_sum fun i _ ↦ h _ (xs.get_mem i)
    _ = _ := by simp

theorem list_width {b : ℕ} (h : ∀ a ∈ xs, (enc a).width ≤ b) :
    (list enc xs).width ≤ b :=
  Finset.sup_le fun i _ ↦ h _ (xs.get_mem i)

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {P Q : Ω → ℕ → Prop}
variable {A B : Ω → Type*} {x y : ∀ u, List (A u)} {e : ∀ u, A u → Value}
variable {f : ∀ u, A u → B u} {d : ∀ u, B u → Value}

theorem nil (E : Env Ω) (e : ∀ u, A u → Value) :
    SP E (fun u ↦ .list (e u) []) := by
  refine (zero E).vec fun D _ _ ↦ (arg D).congr fun i ↦ ?_
  exact Fin.elim0 i.2

theorem singleton {a : ∀ u, A u} (h : Run E (fun u ↦ e u (a u)) P) :
    SP E (fun u ↦ .list (e u) [a u]) := by
  refine (one E).vec fun D l _ ↦ (h.pull l).forget.congr fun i ↦ ?_
  have he : i.2 = 0 := Fin.eq_zero i.2
  rw [he]
  rfl

theorem finRange {n : Ω → ℕ} (h : Run E (fun u ↦ .idx (n u)) P) :
    SP E (fun u ↦ .list (fun i : Fin (n u) ↦ .idx i.val) (List.finRange (n u))) := by
  refine (h.vec (x := fun _ i ↦ .idx i.val) fun _ _ hi ↦ hi).congr fun u ↦ ?_
  exact Value.vec_eq (List.length_finRange).symm fun i j he ↦ by simp [he]

theorem listGet (h : Run E (fun u ↦ .list (e u) (x u)) P)
    {i : ∀ u, Fin (x u).length} (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ e u ((x u).get (i u))) :=
  h.get (i := i) hi

theorem listMap (h : Run E (fun u ↦ .list (e u) (x u)) P)
    (body : ∀ D : Env (Steps fun u ↦ (x u).length), Lift D E Sigma.fst →
      SP D (fun i ↦ e i.1 ((x i.1).get i.2)) →
      SP D (fun i ↦ d i.1 (f i.1 ((x i.1).get i.2)))) :
    SP E (fun u ↦ .list (d u) ((x u).map (f u))) := by
  refine (h.len.vec (x := fun u i ↦ d u (f u ((x u).get i))) ?_).congr ?_
  · intro D l hi
    exact body D l ((h.pull l).listGet (i := fun i ↦ i.2) hi)
  · intro u; rw [Value.list_map]; rfl

theorem append (h : Run E (fun u ↦ .list (e u) (x u)) P)
    (k : Run E (fun u ↦ .list (e u) (y u)) Q) :
    SP E (fun u ↦ .list (e u) (x u ++ y u)) := by
  let n := fun u ↦ (x u ++ y u).length
  have hn : SP E (fun u ↦ .idx (n u)) :=
    (h.len.add k.len).congr fun u ↦ by simp [n]
  refine hn.vec fun D l hi ↦ ?_
  let C := fun i : Steps n ↦ i.2.val < (x i.1).length
  have hc : SP D (fun i ↦ .bit (decide (C i))) := hi.lt (h.len.pull l)
  apply hc.branch
  · have r := D.on_lift C
    let j := fun i : {i // C i} ↦ (⟨i.1.2.val, i.2⟩ : Fin (x i.1.1).length)
    exact ((h.pull (r.trans l)).listGet (i := j) (hi.pull r)).congr fun i ↦ by
      simp only [List.get_eq_getElem, List.getElem_append_left i.2, j]
  · have r := D.on_lift fun i ↦ ¬ C i
    let j := fun i : {i // ¬ C i} ↦
      (⟨i.1.2.val - (x i.1.1).length, by
        have ht := i.1.2.isLt
        simp only [n, List.length_append] at ht
        have : ¬ i.1.2.val < (x i.1.1).length := i.2
        omega⟩ : Fin (y i.1.1).length)
    have hj := (hi.pull r).sub (h.len.pull (r.trans l))
    exact ((k.pull (r.trans l)).listGet (i := j) hj).congr fun i ↦ by
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_gt i.2), j]

end Run

end GroupOptimization.GroupSFM.Machine
