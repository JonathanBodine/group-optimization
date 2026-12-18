import GroupOptimization.Minimization.Programs
import GroupOptimization.Computation.RationalSize
import Batteries.Tactic.OpenPrivate

/-!
# Primitive operations on arithmetic registers and finite arrays
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape

open private height height_add from GroupOptimization.Computation.RationalSize

theorem ratSize_add (a b : ℚ) : ratSize (a+b) ≤ 2 * (ratSize a + ratSize b + 1) := by
  have h := height_add a b
  unfold height at h
  unfold ratSize
  omega

theorem ratSize_neg (a : ℚ) : ratSize (-a) = ratSize a := by
  simp [ratSize]

theorem ratSize_sub (a b : ℚ) : ratSize (a-b) ≤ 2 * (ratSize a + ratSize b + 1) := by
  simpa [sub_eq_add_neg, ratSize_neg] using ratSize_add a (-b)

theorem WithLiterals.Prim.bound {p : WithLiterals.Prim} {x y : Value} (h : p.eval x = some y) :
    y.words ≤ (x.words + 2)^2 ∧ y.width ≤ 4 * (x.width + 1) := by
  fun_cases WithLiterals.Prim.eval p x <;> simp only [WithLiterals.Prim.eval, Option.some.injEq] at h
  all_goals try cases h
  all_goals try simp only [Value.words, Value.width, ratSize_zero, ratSize_one]
  case case5 =>
    rename_i n f i hi
    rw [dite_eq_left hi] at h
    cases Option.some.inj h
    have hw := Finset.single_le_sum (f := fun j ↦ (f j).words)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin n))
    have hb := Finset.le_sup (f := fun j ↦ (f j).width)
      (Finset.mem_univ (⟨i, hi⟩ : Fin n))
    exact ⟨le_trans (by omega) (Nat.le_self_pow (by decide) _), by omega⟩
  case case6 =>
    rename_i hi
    rw [dite_eq_right hi] at h
    cases h
  case case16.refl =>
    rename_i i j
    rw [sq]
    exact ⟨le_trans (by rw [Nat.add_mul, Nat.mul_add]; omega)
      (Nat.mul_le_mul (show i + 1 ≤ _ by omega) (show j + 1 ≤ _ by omega)), by omega⟩
  case case21.refl =>
    rename_i p q
    have := ratSize_add p q
    omega
  case case22.refl =>
    rename_i p q
    have := ratSize_sub p q
    omega
  case case23.refl =>
    rename_i p q
    have := ratSize_mul p q
    omega
  case case25 =>
    rename_i p q hn
    rw [ite_eq_right hn] at h
    cases Option.some.inj h
    have := ratSize_div p q hn
    simp only [Value.words, Value.width]
    omega
  all_goals exact ⟨le_trans (by omega) (Nat.le_self_pow (by decide) _), by omega⟩

namespace Run

variable {Ω : Type*} {E : Env Ω} {P Q : Ω → ℕ → Prop} {x y : Ω → Value}

theorem inst (h : Run E x P) (p : WithLiterals.Prim) (he : ∀ u, p.eval (x u) = some (y u)) :
    Run E y P := by
  have wx := h.words
  have wy := ((wx.add (.const 2)).pow 2).mono (x := fun u ↦ (y u).words)
    fun u ↦ (WithLiterals.Prim.bound (he u)).1
  obtain ⟨q, a, hf, ha, hp⟩ := h
  have bx := ha.bits.mono (x := fun u ↦ (x u).width) fun u ↦ (hf u).sized.2.2.2.2
  have by' := ((Small.const 4).mul (bx.add (.const 1))).mono (x := fun u ↦ (y u).width)
    fun u ↦ (WithLiterals.Prim.bound (he u)).2
  refine ⟨.comp q (.prim p), fun u ↦ (a u).join (.step (x u) (y u)),
    fun u ↦ .comp (hf u) (.prim (he u)),
    ⟨(ha.time.add (((wx.add wy).add (.const 1)).pow 2)).add (.const 1), ?_⟩, ?_⟩
  · exact (ha.bits.max (bx.max by')).restrict fun _ _ t ↦ ⟨t.1, (le_max_left _ _).trans t.2⟩
  · exact fun u B t ↦ hp u B ⟨t.1, (le_max_left _ _).trans t.2⟩

theorem fst (h : Run E (fun u ↦ .pair (x u) (y u)) P) : Run E x P :=
  h.inst .fst fun _ ↦ rfl

theorem snd (h : Run E (fun u ↦ .pair (x u) (y u)) P) : Run E y P :=
  h.inst .snd fun _ ↦ rfl

variable {n m : Ω → ℕ} {f : ∀ u, Fin (n u) → Value}

theorem len (h : Run E (fun u ↦ .vec (n u) (f u)) P) :
    Run E (fun u ↦ .idx (n u)) P :=
  h.inst .len fun _ ↦ rfl

theorem get (h : Run E (fun u ↦ .vec (n u) (f u)) P) {i : ∀ u, Fin (n u)}
    (hi : Run E (fun u ↦ .idx (i u).val) Q) : SP E (fun u ↦ f u (i u)) :=
  (h.both hi).inst .get fun u ↦ by simp only [WithLiterals.Prim.eval, dite_eq_left (i u).isLt]

theorem idx_time (h : Run E (fun u ↦ .idx (n u)) P) : Time E.N n :=
  h.words.mono fun u ↦ by simp only [Value.words]; omega

theorem zero (E : Env Ω) : SP E (fun _ ↦ .idx 0) := (arg E).inst .zero fun _ ↦ rfl

theorem one (E : Env Ω) : SP E (fun _ ↦ .idx 1) := (arg E).inst .one fun _ ↦ rfl

theorem add (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .idx (n u + m u)) :=
  (h.both k).inst .add fun _ ↦ rfl

theorem sub (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .idx (n u - m u)) :=
  (h.both k).inst .sub fun _ ↦ rfl

theorem mul (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .idx (n u * m u)) :=
  (h.both k).inst .mul fun _ ↦ rfl

theorem lt (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .bit (decide (n u < m u))) :=
  (h.both k).inst .lt fun _ ↦ rfl

theorem eq (h : Run E (fun u ↦ .idx (n u)) P) (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .bit (decide (n u = m u))) :=
  (h.both k).inst .eq fun _ ↦ rfl

theorem const (E : Env Ω) (k : ℕ) : SP E (fun _ ↦ .idx k) := by
  induction k with
  | zero => exact zero E
  | succ k ih => exact ih.add (one E)

variable {a b : Ω → Bool}

theorem yes (E : Env Ω) : SP E (fun _ ↦ .bit true) := (arg E).inst .yes fun _ ↦ rfl

theorem no (E : Env Ω) : SP E (fun _ ↦ .bit false) := (arg E).inst .no fun _ ↦ rfl

theorem not (h : Run E (fun u ↦ .bit (a u)) P) : Run E (fun u ↦ .bit (!a u)) P :=
  h.inst .not fun _ ↦ rfl

theorem and (h : Run E (fun u ↦ .bit (a u)) P) (k : Run E (fun u ↦ .bit (b u)) Q) :
    SP E (fun u ↦ .bit (a u && b u)) :=
  (h.both k).inst .and fun _ ↦ rfl

theorem or (h : Run E (fun u ↦ .bit (a u)) P) (k : Run E (fun u ↦ .bit (b u)) Q) :
    SP E (fun u ↦ .bit (a u || b u)) :=
  (h.both k).inst .or fun _ ↦ rfl

variable {r s : Ω → ℚ}

theorem zeroQ (E : Env Ω) : SP E (fun _ ↦ .rat 0) := (arg E).inst .zeroQ fun _ ↦ rfl

theorem oneQ (E : Env Ω) : SP E (fun _ ↦ .rat 1) := (arg E).inst .oneQ fun _ ↦ rfl

theorem addQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .rat (r u + s u)) :=
  (h.both k).inst .addQ fun _ ↦ rfl

theorem subQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .rat (r u - s u)) :=
  (h.both k).inst .subQ fun _ ↦ rfl

theorem mulQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .rat (r u * s u)) :=
  (h.both k).inst .mulQ fun _ ↦ rfl

theorem divQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q)
    (hn : ∀ u, s u ≠ 0) : SP E (fun u ↦ .rat (r u / s u)) :=
  (h.both k).inst .divQ fun u ↦ by simp only [WithLiterals.Prim.eval, ite_eq_right (hn u)]

theorem leQ (h : Run E (fun u ↦ .rat (r u)) P) (k : Run E (fun u ↦ .rat (s u)) Q) :
    SP E (fun u ↦ .bit (decide (r u ≤ s u))) :=
  (h.both k).inst .leQ fun _ ↦ rfl

/-- The sole way for a program to acquire new numerical input. Legality is proved
for every instance, even when the branch deciding legality is data dependent. -/
theorem ask {A : ∀ u, Finset (Fin (n u))} (h : Run E (fun u ↦ .mask (A u)) P)
    {d : ∀ u, Finset (Fin (n u)) → Prop} {f : ∀ u, Finset (Fin (n u)) → ℚ}
    (ho : ∀ u, E.oracle u = ⟨n u, d u, f u⟩) (hd : ∀ u, d u (A u)) :
    Run E (fun u ↦ .rat (f u (A u))) (fun u B ↦ ratSize (f u (A u)) ≤ B) := by
  have ht := (h.words.add (.const 2)).pow 2
  obtain ⟨p, a, he, ha, _⟩ := h
  have hw := ha.bits.mono (x := fun u ↦ (Value.mask (A u)).width)
    fun u ↦ (he u).sized.2.2.2.2
  refine ⟨.comp p .ask, fun u ↦ (a u).join (.query (.mask (A u)) (f u (A u))),
    fun u ↦ .comp (he u) ?_, ⟨(ha.time.add ht).add (.const 1), ?_⟩,
    fun _ _ t ↦ (le_max_right _ _).trans t.2⟩
  · rw [ho]
    exact WithLiterals.Exec.ask (o := ⟨n u, d u, f u⟩) (A := A u) (hd u) rfl
  · exact Small.max ((ha.bits.max hw).restrict fun _ _ t ↦
        ⟨t.1, (le_max_left _ _).trans t.2⟩)
      (Small.budget fun _ _ t ↦ (le_max_right _ _).trans t.2) |>.mono
        fun _ ↦ by simp only [Cost.join, Cost.query, Cost.answer, Cost.step, Value.width, max_assoc]; exact le_rfl

end Run

end GroupOptimization.GroupSFM.Machine
