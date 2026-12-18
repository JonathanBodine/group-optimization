import GroupOptimization.Minimization.Seed.Tuples

namespace GroupOptimization.GroupSFM.Machine.Seed

namespace Euclidean

private theorem sq_le (k : ℕ) : k ≤ k^2 := by
  cases k with
  | zero => decide
  | succ k => exact Nat.le_self_pow (by decide) _


theorem rational_sized {o p x a y} (h : Exec o p x a y) :
    a.calls ≤ a.time ∧ x.words ≤ a.time ∧ x.width ≤ a.bits ∧
      y.words ≤ a.time ∧ y.width ≤ a.bits := by
  induction h with
  | @prim _ x y h =>
    have := sq_le (x.words + y.words + 1)
    simp only [Cost.step]
    omega
  | @ask _ x _ _ =>
    have := sq_le (x.words + 1 + 1)
    simp only [Cost.query, Cost.answer, Cost.step, Value.words, Value.width]
    omega
  | pair _ _ ih jh =>
    simp only [Cost.pair, Cost.join, Value.words, Value.width]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ n b y _ _ ih jh =>
    have h1 := Cost.many_calls (a := b) fun i ↦ (jh i).1
    have h2 : (Value.vec n y).words ≤ (Cost.many b).time := by
      have hs : ∑ i, (y i).words ≤ ∑ i, (b i).time :=
        Finset.sum_le_sum fun i _ ↦ (jh i).2.2.2.1
      have := sq_le (n + 1)
      simp only [Value.words, Cost.many]
      omega
    have h3 : (Value.vec n y).width ≤ (Cost.many b).bits :=
      Finset.sup_le fun i _ ↦ (jh i).2.2.2.2.trans (Cost.many_le (a := b) i).2.2
    simp only [Cost.join]
    omega
  | @loop _ _ _ _ _ b n c y _ _ _ ih jh kh =>
    have h1 := Cost.many_calls (a := c) fun i ↦ (kh i).1
    have h2 : (y n).words ≤ (b.join (.many c)).time ∧
        (y n).width ≤ (b.join (.many c)).bits := by
      cases n with
      | zero => simp only [Cost.join]; omega
      | succ n =>
        have ht := kh ⟨n, Nat.lt_succ_self n⟩
        have hm := Cost.many_le (a := c) ⟨n, Nat.lt_succ_self n⟩
        simp only [Cost.join] at *
        omega
    simp only [Cost.join] at *
    omega

theorem integer_sized {p x a y} (h : IExec p x a y) :
    a.calls ≤ a.time ∧ x.words ≤ a.time ∧ x.width ≤ a.bits ∧
      y.words ≤ a.time ∧ y.width ≤ a.bits := by
  induction h with
  | rational he => exact rational_sized he
  | @divide _ _ x y _ _ _ =>
    have := sq_le (x.words + y.words + 1)
    simp only [Cost.step]
    omega
  | pair _ _ ih jh =>
    simp only [Cost.pair, Cost.join, Value.words, Value.width]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ n b y _ _ ih jh =>
    have h1 := Cost.many_calls (a := b) fun i ↦ (jh i).1
    have h2 : (Value.vec n y).words ≤ (Cost.many b).time := by
      have hs : ∑ i, (y i).words ≤ ∑ i, (b i).time :=
        Finset.sum_le_sum fun i _ ↦ (jh i).2.2.2.1
      have := sq_le (n + 1)
      simp only [Value.words, Cost.many]
      omega
    have h3 : (Value.vec n y).width ≤ (Cost.many b).bits :=
      Finset.sup_le fun i _ ↦ (jh i).2.2.2.2.trans (Cost.many_le (a := b) i).2.2
    simp only [Cost.join]
    omega
  | @loop _ _ _ _ _ b n c y _ _ _ ih jh kh =>
    have h1 := Cost.many_calls (a := c) fun i ↦ (kh i).1
    have h2 : (y n).words ≤ (b.join (.many c)).time ∧
        (y n).width ≤ (b.join (.many c)).bits := by
      cases n with
      | zero => simp only [Cost.join]; omega
      | succ n =>
        have ht := kh ⟨n, Nat.lt_succ_self n⟩
        have hm := Cost.many_le (a := c) ⟨n, Nat.lt_succ_self n⟩
        simp only [Cost.join] at *
        omega
    simp only [Cost.join] at *
    omega

theorem division_width {a b : ℤ} (hb : 0 < b) :
    (Value.integerPair (a / b) (a % b)).width ≤ (Value.integerPair a b).width := by
  have hr : (a % b).natAbs ≤ b.natAbs := by
    have := Int.emod_lt_of_pos a hb
    have := Int.emod_nonneg a hb.ne'
    omega
  simp only [Value.integerPair, Value.width, RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast]
  exact max_le_max (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)) _) _)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size hr) _) _)

variable {Ω : Type} {N : Ω → ℕ} {P : Ω → ℕ → Prop} {src a b : Ω → Value}
  {p q : ICode} {n : Ω → ℕ} {f : ∀ u, Fin (n u) → Value}

def Fits (N : Ω → ℕ) (P : Ω → ℕ → Prop) (x : Ω → Value) : Prop :=
  Time N (fun u ↦ (x u).words) ∧ Small N P (fun u ↦ (x u).width)

def Runs (N : Ω → ℕ) (P : Ω → ℕ → Prop) (x : Ω → Value) (p : ICode)
    (y : Ω → Value) : Prop :=
  ∃ t : Ω → Cost, (∀ u, IExec p (x u) (t u) (y u)) ∧
    Time N (fun u ↦ (t u).time) ∧ Small N P (fun u ↦ (t u).bits)

theorem Runs.out (h : Runs N P src p a) : Fits N P a := by
  obtain ⟨_, he, ht, hw⟩ := h
  exact ⟨ht.mono fun u ↦ (integer_sized (he u)).2.2.2.1, hw.mono fun u ↦ (integer_sized (he u)).2.2.2.2⟩

theorem Runs.comp (h : Runs N P src p a) (k : Runs N P a q b) :
    Runs N P src (.comp p q) b := by
  obtain ⟨s, he, ht, hw⟩ := h
  obtain ⟨t, he', ht', hw'⟩ := k
  exact ⟨fun u ↦ (s u).join (t u), fun u ↦ .comp (he u) (he' u),
    (ht.add ht').add (.const 1), hw.max hw'⟩

theorem Runs.pair (h : Runs N P src p a) (k : Runs N P src q b) :
    Runs N P src (.pair p q) (fun u ↦ .pair (a u) (b u)) := by
  have xy := ((h.out.1.add k.out.1).add (.const 1))
  have op := ((((Small.const 1).add h.out.1).add k.out.1).add xy).pow 2
  have bits := h.out.2.max k.out.2
  obtain ⟨s, he, ht, hw⟩ := h
  obtain ⟨t, he', ht', hw'⟩ := k
  exact ⟨fun u ↦ .pair (s u) (t u) (a u) (b u), fun u ↦ .pair (he u) (he' u),
    (((ht.add ht').add (.const 1)).add op), (hw.max hw').max bits⟩

theorem Fits.step (h : Fits N P a) (k : Fits N P b)
    (he : ∀ u, IExec p (a u) (.step (a u) (b u)) (b u)) : Runs N P a p b :=
  ⟨_, he, ((h.1.add k.1).add (.const 1)).pow 2, h.2.max k.2⟩

theorem Fits.prim (h : Fits N P a) (op : Prim) (aux : WithLiterals.Prim)
    (e : ∀ u, aux.eval (a u) = some (b u))
    (he : ∀ u, op.eval (a u) = some (b u)) : Runs N P a (.rational (.prim op)) b :=
  h.step ⟨((h.1.add (.const 2)).pow 2).mono fun u ↦ (WithLiterals.Prim.bound (e u)).1,
    ((Small.const 4).mul (h.2.add (.const 1))).mono fun u ↦ (WithLiterals.Prim.bound (e u)).2⟩
    fun u ↦ .rational (.prim (he u))

theorem Fits.first (h : Fits N P (fun u ↦ .pair (a u) (b u))) :
    Runs N P (fun u ↦ .pair (a u) (b u)) (.rational (.prim .fst)) a :=
  h.prim .fst .fst (fun _ ↦ rfl) fun _ ↦ rfl

theorem Fits.second (h : Fits N P (fun u ↦ .pair (a u) (b u))) :
    Runs N P (fun u ↦ .pair (a u) (b u)) (.rational (.prim .snd)) b :=
  h.prim .snd .snd (fun _ ↦ rfl) fun _ ↦ rfl

theorem Runs.length (h : Runs N P src p (fun u ↦ .vec (n u) (f u))) :
    Runs N P src (.comp p (.rational (.prim .len))) (fun u ↦ .idx (n u)) :=
  h.comp (h.out.prim .len .len (fun _ ↦ rfl) fun _ ↦ rfl)

theorem Runs.get (h : Runs N P src p (fun u ↦ .vec (n u) (f u)))
    {i : ∀ u, Fin (n u)} (hi : Runs N P src q (fun u ↦ .idx (i u).val)) :
    Runs N P src (.comp (.pair p q) (.rational (.prim .get))) (fun u ↦ f u (i u)) :=
  (h.pair hi).comp ((h.pair hi).out.prim .get .get
    (fun u ↦ by simp only [WithLiterals.Prim.eval, dite_eq_left (i u).isLt]) fun u ↦ by
    simp only [Prim.eval, dite_eq_left (i u).isLt])

theorem iterations {t : Steps n → Cost} (hn : Time N n)
    (ht : Time (fun i : Steps n ↦ N i.1) (fun i ↦ (t i).time))
    (hw : Small (fun i : Steps n ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ (t i).bits)) :
    Time N (fun u ↦ (Cost.many fun i ↦ t ⟨u, i⟩).time) ∧
    Small N P (fun u ↦ (Cost.many fun i ↦ t ⟨u, i⟩).bits) :=
  ⟨(Small.sum (f := fun u i ↦ (t ⟨u, i⟩).time) ht hn).add ((hn.add (.const 1)).pow 2),
    Small.sup (f := fun u i ↦ (t ⟨u, i⟩).bits) hw⟩

theorem Runs.tab (count : Runs N P src p (fun u ↦ .idx (n u)))
    (h : Fits N P src)
    (body : let x := fun i : Steps n ↦ Value.pair (src i.1) (.idx i.2.val)
            Fits (fun i ↦ N i.1) (fun i ↦ P i.1) x →
            Runs (fun i ↦ N i.1) (fun i ↦ P i.1) x q (fun i ↦ f i.1 i.2)) :
    Runs N P src (.tab p q) (fun u ↦ .vec (n u) (f u)) := by
  have hn : Time N n := count.out.1.mono fun _ ↦ Nat.le_succ _
  have hi : Time (fun i : Steps n ↦ N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  obtain ⟨t, he, ht, hw⟩ := body
    ⟨((h.1.pull Sigma.fst).add hi).add (.const 1), (h.2.pull Sigma.fst).max (.const 0)⟩
  obtain ⟨s, hs, st, sw⟩ := count
  obtain ⟨mt, mw⟩ := iterations (P := P) (t := t) hn ht hw
  exact ⟨fun u ↦ (s u).join (.many fun i ↦ t ⟨u, i⟩),
    fun u ↦ .tab (hs u) fun i ↦ he ⟨u, i⟩, (st.add mt).add (.const 1), sw.max mw⟩


end Euclidean

end GroupOptimization.GroupSFM.Machine.Seed
