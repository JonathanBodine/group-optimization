import GroupOptimization.DeltaModularIP.Shared.OddChart.Foundations
import GroupOptimization.Elementary.Ramsey

/-! # Rational minors in a homogeneous two-star chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def stepMatrix (n : ℕ) (d f : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if i ≤ j then d else f

abbrev Axis (n : ℕ) := Unit ⊕ Fin n

/-- The distinguished row and column meet at s. -/
def borderMatrix (n : ℕ) (s u v w d : ℚ) : Matrix (Axis n) (Axis n) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s) (Matrix.of fun _ _ ↦ u)
    (Matrix.of fun _ _ ↦ v) (Matrix.of fun i j ↦ if i = j then w else d)

def digit (x : ℚ) (y : ZMod 2) : Prop :=
  ∃ a b : ℤ, (b : ZMod 2) = 1 ∧ (a : ZMod 2) = y ∧ (a : ℚ) = (b : ℚ) * x

def palette (D : ℕ) : Finset ℚ :=
  (Finset.Icc (-(D : ℤ)) D ×ˢ Finset.Icc 1 D).image (fun z ↦ (z.1 : ℚ) / z.2)

def InPalette {α β : Type} (P : Finset ℚ) (M : Matrix α β ℚ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (i : γ → α) (j : γ → β),
    (M.submatrix i j).det ∈ P

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The two-star obstruction in arbitrary saturated binary minors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {α β ι : Type}

/-- Row a is the center, x is the long column. The leaf rows r and
the paired columns q are indexed together. -/
def OddStar {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
    (r : Fin m → α) (q : Fin m → β) : Prop :=
  (∃ t, digit (A a x) t) ∧
  (∀ i, digit (A a (q i)) 1 ∧ digit (A (r i) x) 1) ∧
  (∀ i j, digit (A (r i) (q j)) (if i = j then 1 else 0))

/-- A binary column configuration, phrased in terms of the values of
all row words. The indicated unit coordinates vary independently and
the last column is their leaf sum, possibly plus the center. -/
def StarChart {m : ℕ} (U : Submodule (ZMod 2) (ι → ZMod 2))
    (a x : ι) (r q : Fin m → ι) : Prop :=
  (∀ u : ZMod 2, ∀ v : Fin m → ZMod 2, ∃ z ∈ U, z a = u ∧ ∀ i, z (r i) = v i) ∧
  (∀ z ∈ U, ∀ i, z (q i) = z a + z (r i)) ∧
  (∃ t : ZMod 2, ∀ z ∈ U, z x = t * z a + ∑ i, z (r i))

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Repairing all columns of a spanning clique by merging vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {M ι : Type} [DecidableEq M]

def Shows [Fintype M] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Matrix M ι (ZMod 2)) : Prop :=
  ∀ z, z ∈ U ↔ ∃ u : M → ZMod 2, ∀ j, z j = u ⬝ᵥ A.col j

structure Complete (A : Matrix M ι (ZMod 2)) : Prop where
  units : ∀ i, ∃ e, A.col e = Pi.single i 1
  pairs : ∀ i j, i ≠ j → ∃ e, A.col e = Pi.single i 1 + Pi.single j 1

def labelsOn (A : Matrix M ι (ZMod 2)) (S : Set M) := {j | support (A.col j) ⊆ S}

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Repeated translates of independent points in a complete difference list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {M T ι : Type} [DecidableEq M] [DecidableEq T]

structure Points (A : Matrix M ι (ZMod 2)) (p : T → M → ZMod 2) : Prop where
  inj : Injective p
  origin : ∃ i, p i = 0
  units : ∀ j, ∃ i, p i = Pi.single j 1
  all : ∀ i k, i ≠ k → ∃ e, A.col e = p i + p k

def Active [Fintype M] (p : T → M → ZMod 2) : Set T :=
  {t | ¬ ∃ (u : M → ZMod 2) (a : ZMod 2), ∀ i, u ⬝ᵥ p i + a = if i = t then 1 else 0}

def StarLimit (U : Submodule (ZMod 2) (ι → ZMod 2)) (h : ℕ) : Prop :=
  ∀ {m : ℕ} (a x : ι) (r q : Fin m → ι), StarChart U a x r q → m ≤ h

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The vertices involved in affine dependencies of a complete list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {T : Type}

abbrev Arc (T : Type) := {e : T × T // e.1 ≠ e.2}

def pairValues (T : Type) : (T → ZMod 2) →ₗ[ZMod 2] (Arc T → ZMod 2) where
  toFun x e := x e.val.1 + x e.val.2
  map_add' x y := by ext i; simp; abel
  map_smul' a x := by ext i; simp [mul_add]

def Separates (V : Submodule (ZMod 2) (T → ZMod 2)) :=
  ∀ i j : T, i ≠ j → ∃ x ∈ V, x i ≠ x j

def involved [DecidableEq T] (V : Submodule (ZMod 2) (T → ZMod 2)) :=
  {i : T | Pi.single i 1 ∉ V}

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The forbidden signed lift of the Fano block

Adapted from the private proof of `no_fano` in GroupOptimization.Matroid.R10R12.
That file predates the Lean module system, so `import all` cannot expose the proof.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix

private def ternary (k : ℤ) : Prop := k = 0 ∨ k = 1 ∨ k = -1

/-- The last column forces equal signs in the two nonzero terms of the
determinant on the first three columns. The absolute determinant is then two. -/
theorem no_fano_lift (A : Matrix (Fin 3) (Fin 4) ℤ) (hA : A.IsTotallyUnimodular)
    (hpat : A.map (fun z ↦ (z : ZMod 2)) = !![1,0,1,1; 1,1,0,1; 0,1,1,1]) : False := by
  let p : Fin 4 := 0
  let q : Fin 4 := 1
  let s : Fin 4 := 2
  let t : Fin 4 := 3
  have hc (j : Fin 4) := congrArg (fun B : Matrix (Fin 3) (Fin 4) (ZMod 2) ↦ B.col j) hpat
  have hp := hc p
  have hq := hc q
  have hs := hc s
  have ht := hc t
  have bit (i j) : ((A i j : ℤ) : (ZMod 2)) = 0 ↔ A i j = 0 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk]; cases k <;> decide
  have sign (i j) (hh : ((A i j : ℤ) : (ZMod 2)) = 1) : A i j = 1 ∨ A i j = -1 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk] at hh ⊢; cases k <;> first | decide | exact (zero_ne_one hh).elim
  have zeroP : A 2 p = 0 := (bit ..).mp (congrFun hp 2)
  have zeroQ : A 0 q = 0 := (bit ..).mp (congrFun hq 0)
  have zeroS : A 1 s = 0 := (bit ..).mp (congrFun hs 1)
  have minor2 (i k : Fin 3) (j l : Fin 4) : ternary (A i j * A k l - A i l * A k j) := by
    obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 2 ![i,k] ![j,l]
    rw [det_fin_two] at hd; change (d : ℤ) = A i j * A k l - A i l * A k j at hd
    rw [← hd]; unfold ternary; cases d <;> decide
  have compat (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
      (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hm : ternary (a*d-c*b)) : a*d = c*b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      rcases hd with rfl|rfl <;> norm_num [ternary] at *
  have st (i : Fin 3) : A i t = 1 ∨ A i t = -1 := sign i t (by fin_cases i <;> exact congrFun ht _)
  have sp := sign 0 p (congrFun hp 0)
  have sq := sign 1 q (congrFun hq 1)
  have ss := sign 2 s (congrFun hs 2)
  have h1 := compat _ _ _ _ sp (sign 1 p (congrFun hp 1)) (st 0) (st 1) (minor2 0 1 p t)
  have h2 := compat _ _ _ _ sq (sign 2 q (congrFun hq 2)) (st 1) (st 2) (minor2 1 2 q t)
  have h3 := compat _ _ _ _ ss (sign 0 s (congrFun hs 0)) (st 2) (st 0) (minor2 2 0 s t)
  have nz (a : ℤ) (ha : a = 1 ∨ a = -1) : a ≠ 0 := by omega
  have heq : A 0 p * A 1 q * A 2 s = A 0 s * A 1 p * A 2 q := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ (st 1)) (nz _ (st 2))) (nz _ (st 0)))
    calc _ = (A 0 p * A 1 t) * (A 1 q * A 2 t) * (A 2 s * A 0 t) := by ring
         _ = _ := by rw [h1,h2,h3]; ring
  obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 3 id ![p,q,s]
  rw [det_fin_three] at hd
  simp only [submatrix_apply,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    zeroP,zeroQ,mul_zero,zero_mul,add_zero,sub_zero] at hd
  change (d : ℤ) = A 0 p * A 1 q * A 2 s - A 0 p * A 1 s * A 2 q + A 0 s * A 1 p * A 2 q at hd
  rw [zeroS,mul_zero,zero_mul,sub_zero,← heq] at hd
  have := mul_ne_zero (mul_ne_zero (nz _ sp) (nz _ sq)) (nz _ ss)
  cases d <;> simp at hd <;> omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Reduction at two of rationals with odd denominators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {x y : ℚ} {a b : ZMod 2}

theorem digit.zero : digit 0 0 := ⟨0,1,by simp,by simp,by simp⟩

theorem digit.one : digit 1 1 := ⟨1,1,by simp,by simp,by simp⟩

theorem digit.unique (u : digit x a) (v : digit x b) : a = b := by
  obtain ⟨n,d,hd,hn,eq⟩ := u
  obtain ⟨m,e,he,hm,eq'⟩ := v
  have h : (n : ℚ) * e = m * (d : ℚ) := by rw [eq,eq']; ring
  have h' : n * e = m * d := by exact_mod_cast h
  have h₂ := congrArg (Int.castRingHom (ZMod 2)) h'
  simpa [hn,he,hm,hd] using h₂

theorem digit.mul (u : digit x a) (v : digit y b) : digit (x*y) (a*b) := by
  obtain ⟨n,d,hd,hn,eq⟩ := u
  obtain ⟨m,e,he,hm,eq'⟩ := v
  exact ⟨n*m,d*e,by simp [hd,he],by simp [hn,hm],by push_cast; rw [eq,eq']; ring⟩

theorem digit.sub (u : digit x a) (v : digit y b) : digit (x-y) (a-b) := by
  obtain ⟨n,d,hd,hn,eq⟩ := u
  obtain ⟨m,e,he,hm,eq'⟩ := v
  exact ⟨n*e-m*d,d*e,by simp [hd,he],by simp [hn,he,hm,hd],
    by push_cast; rw [eq,eq']; ring⟩

theorem digit.unequal (u : digit x 1) (v : digit y 0) : x ≠ y := by
  rintro rfl
  exact one_ne_zero (u.unique v)

theorem digit.nonunit (u : digit x 0) : |x| ≠ 1 := by
  intro eq
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp eq with rfl|rfl
  · exact digit.one.unequal u rfl
  have v : digit (-1) 1 := by
    simpa only [zero_sub,show -(1 : ZMod 2) = 1 by decide] using digit.zero.sub digit.one
  exact v.unequal u rfl

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Two finite obstructions to an arbitrarily long homogeneous chart

Consecutive bordered determinants determine their order. This replaces
the asymptotic distinction between growing and decaying powers.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Limit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {P : Finset ℚ} {x y : ℚ}

theorem unequal (det : (
    ∀ (n : ℕ) (d f : ℚ), (stepMatrix (n+1) d f).det = d * (d-f)^n)) (hx : digit x 0) (hy : digit y 0)
    (ne : x ≠ y) (nz : x ≠ 0)
    (small : ∀ n ≤ P.card, (stepMatrix (n+1) x y).det ∈ P) : False := by
  have u : digit (x-y) 0 := by simpa using hx.sub hy
  have inj : Injective (fun n : ℕ ↦ x * (x-y)^n) := by
    intro i j eq
    have a := congrArg abs (mul_left_cancel₀ nz eq)
    rw [abs_pow,abs_pow] at a
    exact pow_right_injective₀ (abs_pos.mpr (sub_ne_zero.mpr ne)) u.nonunit a
  have lim := Finset.card_le_card_of_injOn (s := range (P.card+1)) (t := P)
    (fun n ↦ x * (x-y)^n)
    (by intro i hi; change x * (x-y)^i ∈ P; rw [← det]; exact small _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    inj.injOn
  rw [card_range] at lim
  omega

def expr (x y z : ℚ) (n : ℕ) := x^n * (y + (n+1 : ℚ) * z)

theorem successive (x y z : ℚ) (n : ℕ) :
    expr x y z (n+1) - x * expr x y z n = x ^ n * (x*z) := by
  unfold expr
  rw [pow_succ,Nat.cast_succ]
  ring

theorem inject (x y z : ℚ) (hx : x ≠ 0) (hz : z ≠ 0) :
    Injective fun n : ℕ ↦ (expr x y z n,expr x y z (n+1)) := by
  intro i j h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have p : x^i = x^j := by
    apply mul_right_cancel₀ (mul_ne_zero hx hz)
    rw [← successive,← successive,e,f]
  unfold expr at e
  rw [p] at e
  have c := mul_left_cancel₀ (pow_ne_zero j hx) e
  exact Nat.cast_injective (R := ℚ) (add_right_cancel (mul_right_cancel₀ hz
    (add_left_cancel c)))

theorem equal (det : (
    ∀ (n : ℕ) (s u v w d : ℚ), v ≠ 0 → w ≠ d →
      (borderMatrix (n+1) s u v w d).det =
        (w-d)^n * (s * (w-d) + (n+1 : ℚ) * (s*d-u*v)))) {s u v w d : ℚ} {t : ZMod 2} (hs : digit s t)
    (hu : digit u 1) (hv : digit v 1) (hw : digit w 1) (hd : digit d 0)
    (small : ∀ n ≤ P.card * P.card + 1, (borderMatrix (n+1) s u v w d).det ∈ P) :
    False := by
  have vw := hv.unequal digit.zero
  have wd := hw.unequal hd
  have slope : s*d-u*v ≠ 0 := by
    have e : digit (s*d-u*v) 1 := by
      simpa [show -(1 : ZMod 2) = 1 by decide] using (hs.mul hd).sub (hu.mul hv)
    exact e.unequal digit.zero
  have mem (n) (le : n ≤ P.card * P.card + 1) :
      expr (w-d) (s*(w-d)) (s*d-u*v) n ∈ P := by
    have h := small n le
    rw [det n _ _ _ _ _ vw wd] at h
    exact h
  have lim := Finset.card_le_card_of_injOn (s := range (P.card * P.card + 1))
    (t := P ×ˢ P) _ (by
      intro i hi
      have hi' := mem_range.mp hi
      exact mem_product.mpr ⟨mem i hi'.le,mem (i+1) hi'⟩)
    (inject _ (s*(w-d)) _ (sub_ne_zero.mpr wd) slope).injOn
  rw [card_range,card_product] at lim
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique.Limit

end

/-! # The common rational parameters of an ordered subchart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def pattern (n : ℕ) (s u v w d f : ℚ) : Matrix (Axis n) (Axis n) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s) (Matrix.of fun _ _ ↦ u)
    (Matrix.of fun _ _ ↦ v) (Matrix.of fun i j ↦ if i = j then w else if i < j then d else f)

def Uniform (P : Finset ℚ) (n : ℕ) : Prop :=
  ∃ s u v w d f : ℚ, (∃ t, digit s t) ∧ digit u 1 ∧ digit v 1 ∧ digit w 1 ∧
    digit d 0 ∧ digit f 0 ∧ InPalette P (pattern n s u v w d f)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A constant rational pattern inside a sufficiently large odd star

The color of an increasing pair records the first leaf's three entries
and both off-diagonal entries. We reserve the last selected leaf so
that every retained leaf occurs first in a selected pair.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix

namespace Extraction

variable {m n : ℕ} {P : Finset ℚ} {α β : Type} {A : Matrix α β ℚ}

theorem entry (h : InPalette P A) (a : α) (x : β) : A a x ∈ P := by
  simpa [det_fin_one] using h (fun _ : Fin 1 ↦ a) (fun _ ↦ x)

theorem select {C : Type} [Fintype C] [Nonempty C] (color : Fin m → Fin m → C)
    (size : Elementary.pairs (Fintype.card C) (n+1) ≤ m) :
    ∃ (e : Fin (n+1) ↪o Fin m) (c : C), ∀ i j, i < j → color (e i) (e j) = c := by
  let f := Fintype.equivFin C
  obtain ⟨S,card,k,same⟩ := Elementary.pair _ _ Fintype.card_pos m size
    (fun i j _ ↦ f (color i j))
  let e := S.orderEmbOfFin card
  refine ⟨e,f.symm k,fun i j lt ↦ f.eq_symm_apply.mpr ?_⟩
  exact same _ (S.orderEmbOfFin_mem card i) _ (S.orderEmbOfFin_mem card j) (e.strictMono lt)

theorem uniform {a : α} {x : β} {r : Fin m → α} {q : Fin m → β}
    (pal : InPalette P A) (star : OddStar A a x r q)
    (e : Fin (n+1) ↪o Fin m) (u v w d f : ℚ)
    (eq : ∀ i j, i < j → A a (q (e i)) = u ∧ A (r (e i)) x = v ∧
      A (r (e i)) (q (e i)) = w ∧ A (r (e i)) (q (e j)) = d ∧
      A (r (e j)) (q (e i)) = f)
    (hn : 2 ≤ n) : Uniform P n := by
  let z : Fin (n+1) := ⟨0,by omega⟩
  let t := Fin.last n
  have lt : z < t := show 0 < n by omega
  have ne := (e.strictMono lt).ne
  obtain ⟨hu,hv,hw,hd,hf⟩ := eq z t lt
  refine ⟨A a x,u,v,w,d,f,star.1,hu ▸ (star.2.1 _).1,hv ▸ (star.2.1 _).2,?_,?_,?_,?_⟩
  · rw [← hw]
    simpa using star.2.2 (e z) (e z)
  · rw [← hd]
    simpa [ne] using star.2.2 (e z) (e t)
  · rw [← hf]
    simpa [ne.symm] using star.2.2 (e t) (e z)
  let row : Axis n → α := Sum.elim (fun _ ↦ a) (fun i ↦ r (e i.castSucc))
  let col : Axis n → β := Sum.elim (fun _ ↦ x) (fun i ↦ q (e i.castSucc))
  have leaf (i : Fin n) := eq i.castSucc t (Fin.castSucc_lt_last i)
  have sub : A.submatrix row col = pattern n (A a x) u v w d f := by
    ext (i|i) (j|j)
    · rfl
    · exact (leaf j).1
    · exact (leaf i).2.1
    change A (r (e i.castSucc)) (q (e j.castSucc)) =
      if i = j then w else if i < j then d else f
    rcases lt_trichotomy i j with h|rfl|h
    · rw [ite_eq_right h.ne,ite_eq_left h]
      exact (eq _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)).2.2.2.1
    · rw [ite_eq_left rfl]
      exact (leaf i).2.2.1
    rw [ite_eq_right h.ne',ite_eq_right h.not_gt]
    exact (eq _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)).2.2.2.2
  rw [← sub]
  intro γ _ _ i j
  exact pal (row ∘ i) (col ∘ j)

end Extraction

theorem extract :
    open Finset Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ (P : Finset ℚ) (n : ℕ), 2 ≤ n → ∃ h : ℕ,
      ∀ {α β : Type} {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
        (r : Fin m → α) (q : Fin m → β), InPalette P A → OddStar A a x r q →
        h < m → Uniform P n := by
  intro P n hn
  let C := ↥P × ↥P × ↥P × ↥P × ↥P
  refine ⟨Elementary.pairs (Fintype.card C) (n+1),?_⟩
  intro α β m A a x r q pal star large
  let val (i : α) (j : β) : P := ⟨A i j,Extraction.entry pal i j⟩
  let color (i j : Fin m) : C :=
    (val a (q i),val (r i) x,val (r i) (q i),val (r i) (q j),val (r j) (q i))
  have : Nonempty ↥P := ⟨val a x⟩
  obtain ⟨e,⟨u,v,w,d,f⟩,same⟩ := Extraction.select color large.le
  refine Extraction.uniform pal star e u v w d f ?_ hn
  intro i j lt
  have h := same i j lt
  exact ⟨congrArg (fun c ↦ c.1.val) h,congrArg (fun c ↦ c.2.1.val) h,
    congrArg (fun c ↦ c.2.2.1.val) h,congrArg (fun c ↦ c.2.2.2.1.val) h,
    congrArg (fun c ↦ c.2.2.2.2.val) h⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Determinants of the staircase and bordered chart patterns -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix

theorem stepDet :
    open Finset Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ (n : ℕ) (d f : ℚ), (stepMatrix (n+1) d f).det = d * (d-f)^n := by
  intro n d f
  induction n with
  | zero => simp [stepMatrix]
  | succ n ih =>
    let A := stepMatrix (n + 2) d f
    let B := A.updateRow 0 (A 0 + (-1 : ℚ) • A (Fin.succ 0))
    have detB : B.det = A.det := A.det_updateRow_add_smul_self (by simp) _
    have tail : B.submatrix Fin.succ Fin.succ = stepMatrix (n + 1) d f := by
      ext i j
      simp [B, updateRow_apply, A, stepMatrix]
    change A.det = _
    rw [← detB, det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [Fin.succAbove_zero, tail, ih]
      have first : B 0 0 = d - f := by
        simp [B, updateRow_apply, A, stepMatrix, sub_eq_add_neg]
      rw [first, Fin.val_zero, pow_zero, pow_succ (d - f)]
      ring
    · intro j _ hj
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      have hj' : (1 : Fin (n + 2)) ≤ j.succ := by
        change (1 : ℕ) ≤ j.val + 1
        exact Nat.succ_pos _
      simp [B, updateRow_apply, A, stepMatrix, hj']
    · simp

theorem borderDet :
    open Finset Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ (n : ℕ) (s u v w d : ℚ), v ≠ 0 → w ≠ d →
      (borderMatrix (n+1) s u v w d).det =
        (w-d)^n * (s * (w-d) + (n+1 : ℚ) * (s*d-u*v)) := by
  intro n s u v w d hv hw
  let S : Matrix Unit Unit ℚ := of fun _ _ ↦ s
  let U : Matrix Unit (Fin (n + 1)) ℚ := of fun _ _ ↦ u
  let V : Matrix (Fin (n + 1)) Unit ℚ := of fun _ _ ↦ v
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := of fun i j ↦ if i = j then w else d
  -- Subtract d/v times the first column from every remaining column.
  let R : Matrix Unit (Fin (n + 1)) ℚ := of fun _ _ ↦ -(d / v)
  -- Scale the first row by w-d and clear its remaining entries.
  let L : Matrix Unit (Fin (n + 1)) ℚ := of fun _ _ ↦ s * (d / v) - u
  let T : Matrix Unit Unit ℚ := of fun _ _ ↦ w - d
  have diag : V * R + W = (w - d) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := by
    ext i j
    by_cases h : i = j <;> simp [V, R, W, Matrix.mul_apply, h] <;>
      field_simp <;> ring
  have clear :
      T * (S * R + U) + L * ((w - d) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp [T, S, U, R, L, Matrix.mul_apply]
    ring
  have entry : (T * S + L * V).det = s * (w - d) + (n + 1 : ℚ) * (s * d - u * v) := by
    rw [det_unique]
    simp [T, S, L, V, Matrix.mul_apply]
    field_simp
  have elim := det_mul (fromBlocks T L 0 1) (fromBlocks S U V W * fromBlocks 1 R 0 1)
  rw [det_mul (fromBlocks S U V W), det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
      det_one, det_one, det_unique T, fromBlocks_multiply S, fromBlocks_multiply] at elim
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, mul_one, diag, clear, det_fromBlocks_zero₁₂, entry, det_smul,
    Fintype.card_fin, det_one] at elim
  change _ = (w - d) * (fromBlocks S U V W).det at elim
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
  change (w - d) * (fromBlocks S U V W).det = _
  rw [← elim, pow_succ]
  ring

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Unit projections and active coordinates outside the repair set -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Counting

open Finset Matrix Function
open scoped Classical

variable {M T ι : Type} [Fintype M] [DecidableEq M] {A : Matrix M ι (ZMod 2)}
    {p : T → M → ZMod 2} {S : Set M}

theorem sparse (pts : Points A p) (small : ∀ e, (support (A.col e) \ S).ncard ≤ 2)
    (many : 2 < Sᶜ.ncard) (t : T) : (support (p t) \ S).Subsingleton := by
  obtain ⟨o,ho⟩ := pts.origin
  have le : (support (p t) \ S).ncard ≤ 2 := by
    by_cases h : t = o
    · simp [h,ho]
    obtain ⟨e,he⟩ := pts.all t o h
    rw [ho,add_zero] at he
    simpa only [he] using small e
  have miss : ¬ Sᶜ ⊆ support (p t) \ S :=
    fun h ↦ many.not_ge ((Set.ncard_le_ncard h).trans le)
  obtain ⟨j,out,bad⟩ := Set.not_subset.mp miss
  have zero : p t j = 0 := by_contra fun ne ↦ bad ⟨ne,out⟩
  obtain ⟨u,hu⟩ := pts.units j
  have ne : t ≠ u := by
    rintro rfl
    simp [hu] at zero
  obtain ⟨e,he⟩ := pts.all t u ne
  rw [hu] at he
  have strict : support (p t) \ S ⊂ support (A.col e) \ S := by
    constructor
    · rintro i ⟨hi,away⟩
      have diff : i ≠ j := fun h ↦ hi (h.symm ▸ zero)
      exact ⟨by simpa [he,Pi.single_eq_of_ne diff] using (show p t i ≠ 0 from hi),away⟩
    intro back
    exact bad (back ⟨by simp [he,zero],out⟩)
  exact Set.ncard_le_one_iff_subsingleton.mp (by
    have := Set.ncard_lt_ncard strict
    have := small e
    omega)

def shifted (p : T → M → ZMod 2) (z : M → ZMod 2) : Set M :=
  {j | z j = 0 ∧ ∃ i, p i = Pi.single j 1 + z}

theorem extra (pts : Points A p) (small : ∀ e, (support (A.col e) \ S).ncard ≤ 2)
    (many : 2 < Sᶜ.ncard) {t : T} {j : M} (hit : p t j ≠ 0) (out : j ∉ S) :
    p t = Pi.single j 1 + S.indicator (p t) := by
  funext k
  by_cases same : k = j
  · subst k
    simp [out, (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hit]
  by_cases hk : k ∈ S
  · simp [hk,Pi.single_eq_of_ne same]
  have zero : p t k = 0 := by_contra fun ne ↦ same
    (sparse pts small many t (show k ∈ support (p t) \ S from ⟨ne,hk⟩) ⟨hit,out⟩)
  simp [hk,zero,Pi.single_eq_of_ne same]

theorem repeated [DecidableEq T] (pts : Points A p)
    (small : ∀ e, (support (A.col e) \ S).ncard ≤ 2) (many : 2 < Sᶜ.ncard)
    {t : T} (act : t ∈ Active p) {j : M} (hit : p t j ≠ 0) (out : j ∉ S) :
    ∃ z : M → ZMod 2, support z ⊆ S ∧ z ≠ 0 ∧ j ∈ shifted p z := by
  by_contra fail
  have unit (i : T) (ne : p i j ≠ 0) : p i = Pi.single j 1 := by
    have eq := extra pts small many ne out
    have zero : S.indicator (p i) = 0 := by
      by_contra nz
      exact fail ⟨_,Set.support_indicator_subset ..,nz,Set.indicator_of_notMem out _,i,eq⟩
    rwa [zero,add_zero] at eq
  apply act
  refine ⟨Pi.single j 1,0,fun i ↦ ?_⟩
  rw [single_dotProduct,one_mul,add_zero]
  split
  · subst i
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hit
  next h => exact by_contra fun ne ↦ h (pts.inj ((unit i ne).trans (unit t hit).symm))

end GroupOptimization.DeltaModularIP.Shared.Clique.Counting

/-! # Counting the active points of a complete difference list

For each nonzero shift supported on S at most h+1 unit projections
have this shift. The active points project to these units or zero.
The two-coordinate exceptional case uses the ambient dimension directly.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Function
open scoped Classical

namespace Counting

variable {M T : Type} [Fintype M] [DecidableEq M] {a h : ℕ}

omit [DecidableEq M] in
theorem shifts {S : Set M} (small : S.ncard ≤ a) :
    {z : M → ZMod 2 | support z ⊆ S}.ncard ≤ 2 ^ a := by
  let X := {z : M → ZMod 2 | support z ⊆ S}
  let read := fun z : ↥X ↦ fun j : S ↦ z.val j
  have one : Injective read := by
    intro z w eq
    apply Subtype.ext
    funext j
    by_cases hit : j ∈ S
    · exact congrFun eq ⟨j,hit⟩
    have hz : z.val j = 0 := by_contra fun ne ↦ hit (z.property ne)
    have hw : w.val j = 0 := by_contra fun ne ↦ hit (w.property ne)
    rw [hz,hw]
  have le := Nat.card_le_card_of_injective read one
  rw [Nat.card_coe_set_eq,Nat.card_fun,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,ZMod.card] at le
  exact le.trans (Nat.pow_le_pow_right (by decide) small)

theorem union (p : T → M → ZMod 2) (X : Set (M → ZMod 2))
    (each : ∀ z ∈ X, (shifted p z).ncard ≤ h + 1) :
    (⋃ z ∈ X, shifted p z).ncard ≤ X.ncard * (h+1) := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => simp
  | @insert z X hz _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hz,Nat.succ_mul,add_comm (X.ncard * _)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (each z (Set.mem_insert _ _))
      (ih fun _ h ↦ each _ (Set.mem_insert_of_mem _ h)))

end Counting

open Counting

theorem countPoints :
    open Matrix Module Binary Cap Saturation in
    ∀ a h : ℕ, ∃ b : ℕ, ∀ {M T ι : Type}
      [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T] [Fintype ι]
      (A : Matrix M ι (ZMod 2)) (p : T → M → ZMod 2) (S : Set M),
      Points A p → S.ncard ≤ a → (∀ e, (support (A.col e) \ S).ncard ≤ 2) →
      (∀ z : M → ZMod 2, z ≠ 0 →
        {j | z j = 0 ∧ ∃ i, p i = Pi.single j 1 + z}.ncard ≤ h + 1) →
        (Active p).ncard ≤ b := by
  intro a h
  refine ⟨2^a * max 4 (1 + 2^a * (h+1)),?_⟩
  intro M T ι _ _ _ _ _ A p S pts sc sparseS limit
  by_cases few : Sᶜ.ncard ≤ 2
  · have dim : Nat.card M ≤ a + 2 := by
      rw [← Set.ncard_univ]
      have le := Set.ncard_union_le S Sᶜ
      rw [Set.union_compl_self] at le
      omega
    have le := Nat.card_le_card_of_injective p pts.inj
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card] at le
    have upper := le.trans (Nat.pow_le_pow_right (by decide) dim)
    rw [pow_add] at upper
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le_max_left ..))
    exact (Set.ncard_le_ncard (Set.subset_univ (Active p))).trans (by simpa using upper)
  let X := {z : M → ZMod 2 | support z ⊆ S}
  let Y := ⋃ z ∈ X \ {0}, shifted p z
  let F := insert (0 : M → ZMod 2) ((fun j ↦ Pi.single j (1 : ZMod 2)) '' Y)
  have xs : X.ncard ≤ 2^a := shifts sc
  have ys : Y.ncard ≤ 2^a * (h+1) :=
    (Counting.union p (X \ {0}) (h := h) (fun z hz ↦ limit z hz.2)).trans
      (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard Set.sdiff_subset).trans xs))
  have fs : F.ncard ≤ 1 + 2^a * (h+1) := by
    rw [add_comm]
    exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right (le_trans Set.ncard_image_le ys) _)
  have sub : p '' (Active p) ⊆ (fun z : (M → ZMod 2) × (M → ZMod 2) ↦ z.2 + z.1) '' (X ×ˢ F) := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases inside : support (p t) ⊆ S
    · exact ⟨(p t,0),⟨inside,Set.mem_insert ..⟩,zero_add _⟩
    obtain ⟨j,hit,out⟩ := Set.not_subset.mp inside
    obtain ⟨z,sz,ne,mem⟩ := repeated pts sparseS (lt_of_not_ge few) ht hit out
    have jY : j ∈ Y := Set.mem_iUnion₂.mpr ⟨z,⟨sz,ne⟩,mem⟩
    exact ⟨(S.indicator (p t),Pi.single j 1),⟨Set.support_indicator_subset ..,
      .inr ⟨j,jY,rfl⟩⟩,(extra pts sparseS (lt_of_not_ge few) hit out).symm⟩
  have le := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [Set.ncard_image_of_injective _ pts.inj,Set.ncard_prod] at le
  exact le.trans (Nat.mul_le_mul xs (fs.trans (le_max_right ..)))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Independent readings on a path and an extra disjoint direction -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Translates

open Finset Matrix Function

variable {m : ℕ}

theorem prefixes (v : Fin m → ZMod 2) :
    ∃ f : Fin (m+1) → ZMod 2, ∀ i : Fin m, f i.castSucc + f i.succ = v i := by
  let g : ℕ → ZMod 2 := extend Fin.val v 0
  refine ⟨fun j ↦ ∑ k ∈ range j.val, g k,fun i ↦ ?_⟩
  have h : g i.val = v i := Fin.val_injective.extend_apply _ _ _
  simp only [Fin.val_castSucc,Fin.val_succ,sum_range_succ,h,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]

theorem telescope (u : Fin (m+1) → ZMod 2) :
    u 0 + u (Fin.last m) = ∑ i : Fin m, (u i.castSucc + u i.succ) := by
  have h := (Fin.sum_univ_castSucc u).symm.trans (Fin.sum_univ_succ u)
  rw [sum_add_distrib]
  generalize (∑ i : Fin m, u i.castSucc) = a at h ⊢
  generalize (∑ i : Fin m, u i.succ) = b at h ⊢
  exact (by decide : ∀ a b c d : ZMod 2, a + d = c + b → c + d = a + b)
    _ _ _ _ h

variable {M ι : Type} [Fintype M] [DecidableEq M]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {A : Matrix M ι (ZMod 2)}
    {z : M → ZMod 2} {p : Fin (m+1) → M}

theorem assign (inj : Injective p) (zero : ∀ i, z (p i) = 0) (nz : z ≠ 0)
    (u : ZMod 2) (v : Fin m → ZMod 2) :
    ∃ w : M → ZMod 2, w ⬝ᵥ z = u ∧ ∀ i : Fin m,
      w (p i.castSucc) + w (p i.succ) = v i := by
  obtain ⟨f,hf⟩ := prefixes v
  obtain ⟨c,hc⟩ := Function.ne_iff.mp nz
  change z c ≠ 0 at hc
  let y := extend p f 0
  let w := y + Pi.single c ((u - y ⬝ᵥ z) / z c)
  have val (i) : w (p i) = f i := by
    have ne : p i ≠ c := fun h ↦ hc (h ▸ zero i)
    simpa [w,ne] using (show y (p i) = f i from inj.extend_apply f 0 i)
  refine ⟨w,?_,fun i ↦ by rw [val,val,hf]⟩
  unfold w
  rw [add_dotProduct,single_dotProduct,div_mul_cancel₀ _ hc]
  abel

def unitAt (i : M) : M → ZMod 2 := Pi.single i 1

theorem chart (showing : Shows U A) (inj : Injective p) (zero : ∀ i, z (p i) = 0)
    (nz : z ≠ 0) {a x : ι} {r q : Fin m → ι}
    (ha : A.col a = z) (hx : A.col x = unitAt (p 0) + unitAt (p (Fin.last m)))
    (hr : ∀ i, A.col (r i) = unitAt (p i.castSucc) + unitAt (p i.succ))
    (hq : ∀ i, A.col (q i) = A.col (r i) + z) :
    StarChart U a x r q := by
  refine ⟨?_,?_,0,?_⟩
  · intro u v
    obtain ⟨w,hu,hv⟩ := assign inj zero nz u v
    refine ⟨fun j ↦ w ⬝ᵥ A.col j,(showing _).mpr ⟨w,fun _ ↦ rfl⟩,?_,?_⟩
    · simpa only [ha] using hu
    simpa only [hr,unitAt,dotProduct_add,dotProduct_single,mul_one] using hv
  · intro y hy i
    obtain ⟨w,hw⟩ := (showing y).mp hy
    rw [hw,hw,hw,hq,ha,dotProduct_add,add_comm]
  intro y hy
  obtain ⟨w,hw⟩ := (showing y).mp hy
  simp only [hw,hx,hr,unitAt,dotProduct_add,dotProduct_single,mul_one,zero_mul,zero_add]
  exact telescope (w ∘ p)

end GroupOptimization.DeltaModularIP.Shared.Clique.Translates

/-! # Repeated translates force a two-star chart

Order the translated indices along a path. Each edge has an unshifted
and a shifted label. The endpoints supply the sum of all path edges.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Function
open scoped Classical

namespace Translates

variable {M T ι : Type} [DecidableEq M] {A : Matrix M ι (ZMod 2)}
    {p : T → M → ZMod 2} {z : M → ZMod 2}

theorem differenceLabel (points : Points A p) {v w : M → ZMod 2}
    (hv : ∃ i, p i = v) (hw : ∃ i, p i = w) (ne : v ≠ w) :
    ∃ e, A.col e = v + w := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,rfl⟩ := hw
  exact points.all i j (fun eq ↦ ne (congrArg p eq))

theorem pairLabel (points : Points A p) {i j : M} (ne : i ≠ j) :
    ∃ e, A.col e = unitAt i + unitAt j := by
  refine differenceLabel points (points.units i) (points.units j) ?_
  intro eq
  have h := congrFun eq i
  simp [unitAt,ne] at h

theorem shifted (points : Points A p) {i j : M} (ne : i ≠ j) (hi : z i = 0)
    (hj : ∃ t, p t = unitAt j + z) :
    ∃ e, A.col e = unitAt i + unitAt j + z := by
  rw [add_assoc]
  refine differenceLabel points (points.units i) hj ?_
  intro eq
  have h := congrFun eq i
  simp [unitAt,ne,hi] at h

theorem centerLabel (points : Points A p) {i : M} (nz : z ≠ 0)
    (hi : ∃ t, p t = unitAt i + z) : ∃ e, A.col e = z := by
  have ne : unitAt i ≠ unitAt i + z := fun eq ↦ nz (add_left_cancel
    (eq.symm.trans (add_zero _).symm))
  obtain ⟨a,ha⟩ := differenceLabel points (v := unitAt i) (points.units i) hi ne
  refine ⟨a,?_⟩
  rw [ha,← add_assoc,show unitAt i + unitAt i = 0 from
    funext fun j ↦ CharTwo.add_self_eq_zero (unitAt i j),zero_add]

end Translates

open Translates

theorem repeated :
    open Finset Module Binary Cap Saturation in
    ∀ {M T ι : Type} [Fintype M] [DecidableEq M] [Fintype T] [Fintype ι]
      (U : Submodule (ZMod 2) (ι → ZMod 2)) (A : Matrix M ι (ZMod 2))
      (p : T → M → ZMod 2) (h : ℕ), Shows U A → Points A p → StarLimit U h →
      ∀ z : M → ZMod 2, z ≠ 0 →
        {j | z j = 0 ∧ ∃ i, p i = Pi.single j 1 + z}.ncard ≤ h + 1 := by
  classical
  intro M T ι _ _ _ _ U A p h showing points limit z nz
  let S := {j | z j = 0 ∧ ∃ i, p i = unitAt j + z}
  change S.ncard ≤ h + 1
  by_contra! large
  obtain ⟨m,card⟩ := Nat.exists_eq_succ_of_ne_zero (show S.ncard ≠ 0 by omega)
  let e : Fin (m+1) ≃ S := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = m+1 by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card])).symm
  let t := fun i ↦ (e i).val
  have inj : Injective t := Subtype.val_injective.comp e.injective
  have zero (i) : z (t i) = 0 := (e i).property.1
  have shift (i) : ∃ j, p j = unitAt (t i) + z := (e i).property.2
  have step (i : Fin m) : t i.castSucc ≠ t i.succ :=
    inj.ne (show i.castSucc < i.succ from Nat.lt_succ_self i.val).ne
  have ends : t 0 ≠ t (Fin.last m) := inj.ne (show 0 < Fin.last m from
    (show 0 < m by omega)).ne
  obtain ⟨a,ha⟩ := centerLabel points nz (shift 0)
  obtain ⟨x,hx⟩ := pairLabel points ends
  choose r hr using fun i ↦ pairLabel points (step i)
  choose q hq using fun i ↦ shifted points (step i) (zero i.castSucc) (shift i.succ)
  have star : StarChart U a x r q := chart showing inj zero nz ha hx hr
    (fun i ↦ by rw [hr,hq])
  have := limit a x r q star
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Alternating indices and consecutive bordered minors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Limit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {P : Finset ℚ} {n : ℕ} {s u v w d f : ℚ}

theorem steps (h : InPalette P (pattern n s u v w d f)) {k : ℕ} (size : 2*k ≤ n) :
    (stepMatrix k d f).det ∈ P ∧ (stepMatrix k f d).det ∈ P := by
  let a : Fin k → Axis n := fun i ↦ .inr ⟨2*i.val,by omega⟩
  let b : Fin k → Axis n := fun i ↦ .inr ⟨2*i.val+1,by omega⟩
  have eq : (pattern n s u v w d f).submatrix a b = stepMatrix k d f := by
    ext i j
    simp only [pattern,stepMatrix,submatrix_apply,a,b,fromBlocks_apply₂₂,of_apply,
      Fin.ext_iff,Fin.lt_def,Fin.le_def]
    split_ifs <;> first | rfl | omega
  have eq' : (pattern n s u v w d f).submatrix b a = (stepMatrix k f d)ᵀ := by
    ext i j
    simp only [pattern,stepMatrix,submatrix_apply,a,b,fromBlocks_apply₂₂,of_apply,
      transpose_apply,Fin.ext_iff,Fin.lt_def,Fin.le_def]
    split_ifs <;> first | rfl | omega
  exact ⟨by rw [← eq]; exact h a b,by rw [← det_transpose,← eq']; exact h b a⟩

theorem border (h : InPalette P (pattern n s u v w d d)) {k : ℕ} (size : k ≤ n) :
    (borderMatrix k s u v w d).det ∈ P := by
  let a : Axis k → Axis n := Sum.map id (Fin.castLE size)
  have eq : (pattern n s u v w d d).submatrix a a = borderMatrix k s u v w d := by
    ext (i|i) (j|j) <;> simp [pattern,borderMatrix,a,Fin.ext_iff]
  rw [← eq]
  exact h a a

end GroupOptimization.DeltaModularIP.Shared.Clique.Limit

end
