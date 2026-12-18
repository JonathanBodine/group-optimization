import GroupOptimization.Minimization.Lists

/-!
# Right-to-left scans and products of explicit lists
-/

namespace GroupOptimization.GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {P Q : Ω → ℕ → Prop}
variable {A B : Ω → Type*} {x : ∀ u, List (A u)} {e : ∀ u, A u → Value}
variable {y : ∀ u, List (B u)} {d : ∀ u, B u → Value}
variable {g : ∀ u, List (A u) → Value}

abbrev Scan (x : ∀ u, List (A u)) := Steps fun u ↦ (x u).length

/-- A proof obligation for one iteration of a right-to-left scan. No list suffix is
provided to the code. Only the running accumulator and current entry are available. -/
def ScanStep (E : Env Ω) (x : ∀ u, List (A u)) (e : ∀ u, A u → Value)
    (g : ∀ u, List (A u) → Value) : Prop :=
  ∀ D : Env (Scan x), Lift D E Sigma.fst →
    ∀ (a : ∀ i : Scan x, A i.1) (xs : ∀ i : Scan x, List (A i.1)),
    SP D (fun i ↦ e i.1 (a i)) → SP D (fun i ↦ g i.1 (xs i)) →
    SP D (fun i ↦ g i.1 (a i :: xs i))

theorem Run.scan (h : Run E (fun u ↦ .list (e u) (x u)) P)
    (init : SP E (fun u ↦ g u []))
    (store : Storage E (fun u ↦ (x u).length)
      (fun u j ↦ g u ((x u).drop ((x u).length - j))) (fun _ _ _ ↦ True))
    (step : ScanStep E x e g) : SP E (fun u ↦ g u (x u)) := by
  refine (h.len.fold ?_ store ?_).congr fun u ↦ by simp
  · exact init.congr fun _ ↦ by simp
  · intro D l hi hs
    let j := fun i : Scan x ↦
      (⟨(x i.1).length - (i.2.val + 1), by
        have : i.2.val < (x i.1).length := i.2.isLt
        omega⟩ : Fin (x i.1).length)
    have hj := (h.len.pull l).sub (hi.add (.one D))
    have ha := (h.pull l).listGet (i := j) hj
    refine (step D l _ _ ha hs).congr fun i ↦ ?_
    have ht := List.drop_eq_getElem_cons (l := x i.1) (j i).isLt
    rw [show (j i).val + 1 = (x i.1).length - i.2.val from by dsimp [j]; omega] at ht
    exact congrArg (g i.1) ht.symm

/-- A selection fold can keep the old result or select an entry bounded in size
by the current input. -/
def Selects {α : Type*} (e : α → Value) (g : List α → Value) : Prop :=
  ∀ a xs, g (a :: xs) = g xs ∨
    ((g (a :: xs)).words ≤ (e a).words ∧ (g (a :: xs)).width ≤ (e a).width)

private theorem Selects.bound {α : Type*} {e : α → Value} {g : List α → Value}
    (h : Selects e g) {xs ys : List α} (sub : ys ⊆ xs) :
    (g ys).words ≤ (Value.pair (.list e xs) (g [])).words ∧
    (g ys).width ≤ (Value.pair (.list e xs) (g [])).width := by
  simp only [Value.words, Value.width]
  induction ys with
  | nil => omega
  | cons a ys ih =>
    rcases h a ys with he | hb
    · rw [he]
      exact ih (fun _ m ↦ sub (List.mem_cons_of_mem _ m))
    · have hm := Value.list_mem (enc := e) (sub List.mem_cons_self)
      omega

theorem Run.select (h : Run E (fun u ↦ .list (e u) (x u)) P)
    (init : SP E (fun u ↦ g u [])) (hs : ∀ u, Selects (e u) (g u))
    (step : ScanStep E x e g) : SP E (fun u ↦ g u (x u)) := by
  refine (h.both init).share fun D l hp hw ↦ ?_
  have bound := fun i : Scan x ↦ (hs i.1).bound
    ((List.drop_sublist ((x i.1).length - i.2.val) (x i.1)).subset)
  refine hp.fst.scan hp.snd ⟨?_, ?_⟩ ?_
  · exact (hp.words.pull Sigma.fst).mono fun i ↦ (bound i).1
  · exact ((hw.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦ (bound i).2
  · exact fun F r ↦ step F (r.trans l)

private theorem product_bound {α β : Type*} {e : α → Value} {d : β → Value}
    {x z : List α} {y : List β} (h : z.Sublist x) :
    let p := Value.pair (.list e x) (.list d y)
    let q := Value.list (fun a : α × β ↦ .pair (e a.1) (d a.2)) (z ×ˢ y)
    q.words ≤ x.length * y.length * p.words + x.length * y.length + 1 ∧ q.width ≤ p.width := by
  dsimp only
  have he : ∀ a ∈ z ×ˢ y,
      (Value.pair (e a.1) (d a.2)).words ≤ (Value.pair (.list e x) (.list d y)).words ∧
      (Value.pair (e a.1) (d a.2)).width ≤ (Value.pair (.list e x) (.list d y)).width := by
    rintro ⟨a, b⟩ ha
    obtain ⟨ha, hb⟩ := List.mem_product.mp ha
    have := Value.list_mem (enc := e) (h.subset ha)
    have := Value.list_mem (enc := d) hb
    simp only [Value.words, Value.width]
    omega
  refine ⟨(Value.list_words (xs := z ×ˢ y) (enc := fun a ↦ .pair (e a.1) (d a.2))
    fun a ha ↦ (he a ha).1).trans ?_, Value.list_width fun a ha ↦ (he a ha).2⟩
  rw [List.length_product]
  have := h.length_le
  gcongr

theorem Run.product (hx : Run E (fun u ↦ .list (e u) (x u)) P)
    (hy : Run E (fun u ↦ .list (d u) (y u)) Q) :
    SP E (fun u ↦ .list (fun a ↦ .pair (e u a.1) (d u a.2)) (x u ×ˢ y u)) := by
  refine (hx.both hy).share fun D _ hp hw ↦ ?_
  let g := fun u (xs : List (A u)) ↦
    Value.list (fun a ↦ .pair (e u a.1) (d u a.2)) (xs ×ˢ y u)
  have bound := fun i : Scan x ↦ product_bound (e := e i.1) (d := d i.1) (y := y i.1)
    (List.drop_sublist ((x i.1).length - i.2.val) (x i.1))
  refine hp.fst.scan (g := g) ?_ ⟨?_, ?_⟩ ?_
  · exact (Run.nil D (A := fun u ↦ A u × B u)
      (fun u a ↦ .pair (e u a.1) (d u a.2))).congr fun _ ↦ by simp [g]
  · have hn := hp.fst.len.idx_time.mul hp.snd.len.idx_time
    exact ((((hn.mul hp.words).add hn).add (.const 1)).pull Sigma.fst).mono
      fun i ↦ (bound i).1
  · exact ((hw.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ (bound i).2
  · intro F l a xs ha hs
    have hrow := (hp.snd.pull l).listMap
      (B := fun i ↦ A i.1 × B i.1) (f := fun i b ↦ (a i, b))
      (d := fun i p ↦ .pair (e i.1 p.1) (d i.1 p.2))
      fun _ k hb ↦ (ha.pull k).both hb
    exact (hrow.append hs).congr fun _ ↦ by simp [g, List.product_cons]

end GroupOptimization.GroupSFM.Machine
