import GroupOptimization.CongruencySubmodular.BoundedLists
import GroupOptimization.CongruencySubmodular.RequestLeast
import GroupOptimization.CongruencySubmodular.Offers.Batch

namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM GroupSFM.Machine

namespace Limited
variable {N n h : ℕ} {p q : Code} {x : Value}

theorem maskEmpty (hs : n+1 ≤ N) (hp : Limited N p x (.idx n)) :
    Limited N (empty p) x (.mask (∅ : Finset (Fin n))) := by
  apply hp.tab (by omega)
  intro i
  exact snd.op₂ snd (by simp [Prim.eval])

theorem includeAtRun {s : Finset (Fin n)} {i : Fin n}
    (hs : n+1 ≤ N) (hp : Limited N p x (.mask s)) (hq : Limited N q x (.idx i.val)) :
    Limited N (includeAt p q) x (.mask (insert i s)) := by
  apply hp.len.tab (by omega)
  intro j
  refine Limited.op₂ (w := .bit (decide (j ∈ insert i s)))
    (snd.op₂ (fst.comp hq) (w := .bit (decide (j.val = i.val))) rfl)
    ((fst.comp hp).get snd j.isLt) ?_
  simp [Prim.eval,Fin.ext_iff]

theorem countRun {s : Finset (Fin n)} (hs : n+1 ≤ N) (hp : Limited N p x (.mask s)) (hn : 0 < n) :
    Limited N (count p) x (.idx s.card) := by
  let F (i : ℕ) := s.filter fun j ↦ j.val < i
  have eq : F n = s := by ext j; simp [F]
  suffices Limited N (count p) x (.idx (F n).card) by rwa [eq] at this
  apply loop (v := fun i ↦ .idx (F i).card) hp.len (by omega)
  · simpa [F] using hp.len.zero
  · intro i _
    have : (F i).card ≤ n := by simpa using (F i).card_le_univ
    exact Nat.succ_le_succ this |>.trans hs
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  have get (y : Value) : Limited N (op .get (.comp left p) (.comp right left))
      (.pair x (.pair (.idx i) y)) (.bit (decide (j ∈ s))) :=
    (fst.comp hp).get (snd.comp fst) hi
  by_cases hj : j ∈ s
  · have ins : F (i+1) = insert j (F i) := by
      ext a
      simp only [F, Finset.mem_filter,Finset.mem_insert,Fin.ext_iff]
      by_cases he : a = j
      · subst a; simp [j,hj] at *
      · have : a.val ≠ i := fun e ↦ he (Fin.ext e)
        grind
    rw [ins, Finset.card_insert_of_notMem (by simp [F,j])]
    have test := get (.idx (F i).card)
    rw [decide_eq_true hj] at test
    exact (snd.comp snd).op₂ (test.yes (fst.comp (hp.len.one hn hs))) rfl
  · have same : F (i+1) = F i := by
      ext a
      simp only [F,Finset.mem_filter]
      have : a ∈ s → a.val ≠ i := fun h he ↦ hj ((show a = j from Fin.ext he) ▸ h)
      by_cases ha : a ∈ s
      · have hne := this ha
        simp only [ha,true_and]
        omega
      · simp [ha]
    rw [same]
    have test := get (.idx (F i).card)
    rw [decide_eq_false hj] at test
    exact (snd.comp snd).op₂ (test.no (fst.comp hp.len.zero)) rfl

private theorem select {α β : Type} (xs : List α) (f : α → β) (P : α → Bool) :
    xs.flatMap (fun a ↦ if P a then [f a] else []) = (xs.filter P).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : P a <;> simp [List.filter,e,ih]

def lengthBound (n h : ℕ) := (n+1)^(2*h)
def space (n h : ℕ) := lengthBound n h * (4*n+6) + lengthBound n h + 1

theorem length_le {i : ℕ} (hi : i ≤ n) :
    (bounded n h i).length ≤ (n+1)^h := by
  have sub : bounded n h i ⊆ choices (List.finRange n) h :=
    fun _ ha ↦ mem_choices (by simp) ((members hi).mp ha).1
  simpa [choices_length] using (unique hi).length_le_of_subset sub

theorem length_le' {i : ℕ} (hi : i ≤ n) :
    (bounded n h i).length ≤ lengthBound n h :=
  (length_le hi).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem fits {α : Type} {e : α → Value} {xs : List α}
    (l : xs.length ≤ lengthBound n h) (w : ∀ a ∈ xs, (e a).words ≤ 4*n+6) :
    (Value.ofList e xs).words ≤ space n h :=
  (Value.list_words w).trans (Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_right _ l) l))

theorem generateRun (hn : 0 < n) (hs : n+1 ≤ N) (sz : space n h ≤ N) :
    Limited N generate (.pair (.idx n) (.idx h)) (.ofList .mask (bounded n h n)) := by
  have cap : lengthBound n h ≤ N := by unfold space at sz; omega
  apply loop (v := fun i ↦ .ofList .mask (bounded n h i)) fst (by omega)
  · exact (fst.one hn hs).single (maskEmpty hs fst) (by omega)
  · exact fun _ hi ↦ (fits (length_le' hi.le) (fun _ _ ↦ by simp; omega)).trans sz
  intro i hi
  let xs := bounded n h i
  let v : Fin n := ⟨i,hi⟩
  let test := fun s : Finset (Fin n) ↦ decide (s.card < h)
  let f := fun s ↦ if test s then [insert v s] else []
  have eq : bounded n h (i+1) = xs ++ xs.flatMap f := by
    rw [bounded,dite_eq_left hi,← select]
  have l := length_le' (h := h) (i := i+1) hi
  rw [eq] at l ⊢
  apply cat (snd.comp snd) _ (l.trans cap)
  rw [List.length_append] at l
  refine collect (snd.comp snd) ((Nat.le_add_right ..).trans (l.trans cap))
    ((fits ((Nat.le_add_left ..).trans l) (fun _ _ ↦ by simp; omega)).trans sz) ?_
  intro a _
  have mask : Limited N right
      (.pair (.pair (.pair (.idx n) (.idx h)) (.pair (.idx i) (.ofList .mask xs))) (.mask a))
      (.mask a) := snd
  have hc := (countRun hs mask hn).op₂ (fst.comp (fst.comp snd)) (o := .lt) (w := .bit (test a)) rfl
  dsimp only [f]
  split
  next he =>
    rw [he] at hc
    exact hc.yes ((mask.len.one hn hs).single
      (includeAtRun hs mask (fst.comp (snd.comp fst))) (by omega))
  next he =>
    rw [Bool.eq_false_iff.mpr he] at hc
    exact hc.no (mask.len.nil _)

end Limited
end GroupOptimization.CongruencySubmodular.Requests
