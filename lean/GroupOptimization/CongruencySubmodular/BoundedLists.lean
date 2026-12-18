import GroupOptimization.CongruencySubmodular.BoundedRun

namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM.Machine

namespace Limited
variable {α β : Type} {N n k : ℕ} {p q r : Code} {x y z : Value}

def discrete : Prim → Bool
  | .addQ | .subQ | .mulQ | .divQ | .mul => false
  | _ => true

theorem simple {a : Prim} (ok : discrete a) (h : a.eval x = some y) :
    Limited N (.prim a) x y := by
  suffices y.words ≤ x.words + 2 ∧ y.width ≤ x.width from
    prim h (this.1.trans (Nat.le_self_pow (by decide) _)) this.2
  fun_cases Prim.eval a x <;> simp [discrete,Prim.eval] at h ok
  all_goals try subst y
  all_goals try simp only [Value.words,Value.width]
  all_goals try omega
  all_goals rename_i n f i hi
  all_goals simp [hi] at h
  all_goals
    have hw := Finset.single_le_sum (f := fun j ↦ (f j).words)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin n))
    have hb := Finset.le_sup (f := fun j ↦ (f j).width)
      (Finset.mem_univ (⟨i, hi⟩ : Fin n))
    subst y
    try simp only [Value.words, Value.width]
    constructor <;> omega

theorem op₂ {o : Prim} {w : Value} (hp : Limited N p x y) (hq : Limited N q x z)
    (e : o.eval (.pair y z) = some w) (ok : discrete o := by decide) :
    Limited N (op o p q) x w := (hp.pair hq).comp (simple ok e)

theorem zero (hp : Limited N p x (.idx n)) : Limited N (zero p) x (.idx 0) :=
  hp.op₂ hp (by simp [Prim.eval])

theorem truth (hp : Limited N p x (.idx n)) : Limited N (truth p) x (.bit true) :=
  hp.op₂ hp (by simp [Prim.eval])

theorem len {v : Fin n → Value} (hp : Limited N p x (.vec n v)) :
    Limited N (len p) x (.idx n) := hp.comp (simple rfl rfl)

theorem get {v : Fin n → Value} (hp : Limited N p x (.vec n v))
    (hq : Limited N q x (.idx k)) (h : k < n) :
    Limited N (op .get p q) x (v ⟨k,h⟩) :=
  hp.op₂ hq (by simp [Prim.eval,h])

theorem one (hp : Limited N p x (.idx n)) (hn : 0 < n) (hs : n+1 ≤ N) :
    Limited N (one p) x (.idx 1) := by
  let y : ℕ → Value | 0 => .idx n | i+1 => .idx i
  refine hp.op₂ (loop (v := y) hp (by omega) hp ?_ (fun _ _ ↦ snd.comp fst)) ?_
  · intro i hi
    cases i <;> simp [y,Value.words] <;> omega
  cases n with
  | zero => omega
  | succ n => simp [y,Prim.eval]

theorem nil (hp : Limited N p x (.idx n)) (e : α → Value) :
    Limited N (nil p) x (.ofList e []) :=
  hp.zero.tab (Nat.zero_le _) fun i ↦ i.elim0

theorem single {e : α → Value} {a : α} (hp : Limited N p x (.idx 1))
    (hq : Limited N q x (e a)) (hn : 1 ≤ N) : Limited N (single p q) x (.ofList e [a]) := by
  apply hp.tab hn
  intro i
  have : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact fst.comp hq

theorem cat {e : α → Value} {xs ys : List α}
    (hp : Limited N p x (.ofList e xs)) (hq : Limited N q x (.ofList e ys))
    (hn : (xs ++ ys).length ≤ N) :
    Limited N (cat p q) x (.ofList e (xs ++ ys)) := by
  apply (hp.pair hq).comp
  have hl : Limited N left (.pair (.ofList e xs) (.ofList e ys)) (.ofList e xs) := fst
  have hr : Limited N right (.pair (.ofList e xs) (.ofList e ys)) (.ofList e ys) := snd
  apply tab (hl.len.op₂ hr.len (by simp [Prim.eval])) hn
  intro i
  change Limited N _ _ (e ((xs ++ ys)[i.val]))
  by_cases h : i.val < xs.length
  · rw [List.getElem_append_left h]
    exact (snd.op₂ (fst.comp hl.len) (by simp [Prim.eval,h])).yes ((fst.comp hl).get snd h)
  · rw [List.getElem_append_right (le_of_not_gt h)]
    refine (snd.op₂ (fst.comp hl.len) (by simp [Prim.eval,h])).no
      ((fst.comp hr).get (snd.op₂ (fst.comp hl.len) rfl) ?_)
    have hi := i.isLt
    simp only [List.length_append] at hi
    omega

theorem transform {e : α → Value} {d : β → Value} {xs : List α} {f : α → β}
    (hp : Limited N p x (.ofList e xs)) (hn : xs.length ≤ N)
    (body : ∀ a ∈ xs, Limited N q (.pair x (e a)) (d (f a))) :
    Limited N (transform p q) x (.ofList d (xs.map f)) := by
  apply tab (show Limited N (Requests.len p) x (.idx (xs.map f).length) by
    rw [List.length_map]; exact hp.len) (by simpa using hn)
  intro i
  have hi : i.val < xs.length := by simpa using i.isLt
  simp only [List.get_eq_getElem,List.getElem_map]
  exact (fst.pair ((fst.comp hp).get snd hi)).comp (body _ (List.getElem_mem hi))

theorem collect {e : α → Value} {d : β → Value} {xs : List α} {f : α → List β}
    (hp : Limited N p x (.ofList e xs)) (hn : xs.length ≤ N)
    (hw : (Value.ofList d (xs.flatMap f)).words ≤ N)
    (body : ∀ a ∈ xs, Limited N q (.pair x (e a)) (.ofList d (f a))) :
    Limited N (collect p q) x (.ofList d (xs.flatMap f)) := by
  let y (i : ℕ) := Value.ofList d ((xs.take i).flatMap f)
  have bound (i : ℕ) : (y i).words ≤ N := by
    unfold y
    have h := (List.take_sublist i xs).flatMap f
    have le := List.Sublist.sum_le_sum (h.map fun a ↦ (d a).words) (fun _ _ ↦ Nat.zero_le _)
    have size (l : List β) : (Value.ofList d l).words = (l.map fun a ↦ (d a).words).sum + l.length + 1 := by
      simp only [Value.ofList,Value.words,← List.sum_ofFn]
      rw [List.ofFn_comp' l.get (fun a ↦ (d a).words),List.ofFn_get]
    rw [size] at hw ⊢
    exact (Nat.succ_le_succ (Nat.add_le_add le h.length_le)).trans hw
  suffices Limited N (Requests.collect p q) x (y xs.length) by simpa [y] using this
  apply loop (v := y) hp.len hn _ (fun i _ ↦ bound i)
  · intro i hi
    have hh := bound (i+1)
    simp only [y,List.take_succ_eq_append_getElem hi,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil] at hh ⊢
    refine (snd.comp snd).cat ((fst.pair ((fst.comp hp).get (snd.comp fst) hi)).comp
      (body _ (List.getElem_mem hi))) ?_
    simp only [Value.ofList,Value.words] at hh
    omega
  · simpa [y] using hp.len.nil d

end Limited
end GroupOptimization.CongruencySubmodular.Requests
