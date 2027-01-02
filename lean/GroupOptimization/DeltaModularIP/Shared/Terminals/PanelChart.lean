import GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide
import GroupOptimization.DeltaModularIP.Shared.Shore.Dual

/-! # Computable signed terminals on the three rows of a block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

variable {n t q f : ℕ}

abbrev Trio (t : ℕ) := Matrix (Fin 3) (Fin t) ℤ

def Legal (B : Trio t) := (∀ i, Simple (B i)) ∧ B 2 = B 0 + B 1

def active (B : Trio t) := univ.filter fun i ↦ ∃ j, B j i ≠ 0

def negative (B : Trio t) (v : Fin t) :=
  ∃ a ∈ active B, (∀ b ∈ active B, a ≤ b) ∧ a ≠ v ∧ ∃ j, B j a ≠ 0 ∧ B j a = B j v

def orientation (B : Trio t) (v : Fin t) : ℤ := if negative B v then -1 else 1

def delta (η : Fin t → ℤ) (v w : Fin t) : Fin t → ℤ :=
  fun i ↦ (if i = v then η v else 0) - (if i = w then η w else 0)

def rows (A : Matrix (Fin (n*3)) (Fin t) ℤ) (i : Fin n) : Trio t :=
  A.submatrix (fun j ↦ (Shore.ports n).symm (.inl (i,j))) id

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def list (B : Trio t) : Value :=
  .pair (.mask (active B)) (.mask (univ.filter (negative B)))

def lists (A : Matrix (Fin (n*3)) (Fin t) ℤ) : Value :=
  .vec n fun i ↦ list (rows A i)

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # The exports and all terminal pairs on a physical block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open Circuits
variable {n t q f : ℕ}

def unopposed (B : Fin n → Trio t) (V : Finset (Fin t)) :=
  ∃ η, Signs η ∧ ∀ i, ∀ v ∈ V, ∀ w ∈ V, v ∈ active (B i) → w ∈ active (B i) →
    η v * orientation (B i) v = η w * orientation (B i) w

def bounded (B : Fin n → Trio t) (q : ℕ) :=
  ∀ {m : ℕ} (V : Fin m → Finset (Fin t)), Pairwise (fun i j ↦ Disjoint (V i) (V j)) →
    (∀ i, ¬ unopposed B (V i)) → m ≤ q

def carried (z : Fin t → ℤ) (B : Trio t) :=
  PortMinor.permits (Set.range fun j i ↦ (B j i : ℚ)) (fun i ↦ (z i : ℚ))

def localRank (P : Matrix (Fin t) (Fin n) ℤ) (X : Finset (Fin n)) :=
  finrank ℚ (Submodule.span ℚ ((overQ P).col '' (↑X : Set (Fin n))))

def Layout (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t) :=
  M.IsTotallyUnimodular ∧ (∀ r, ∃ i, ∀ j ∉ S i, M r j = 0) ∧
  (∀ i, Legal (B i) ∧ localRank P (S i) ≤ 2) ∧
  ∀ i z, Circuit (null M) z → (∀ j ∉ S i, z j = 0) → carried (P *ᵥ z) (B i)

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # A signed stack with explicit terminal signs and a packing certificate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n t q f : ℕ}

structure Frame (n : ℕ) where
  f : ℕ
  t : ℕ
  M : Matrix (Fin f) (Fin n) ℤ
  P : Matrix (Fin t) (Fin n) ℤ
  S : Shore.Family n
  sites : Fin n → Finset (Fin t)
  neg : Fin n → Finset (Fin t)

namespace Frame

variable (F : Frame n)

def signs (i : Fin n) (v : Fin F.t) : ℤ := if v ∈ F.neg i then -1 else 1

def site (i : Fin n) (v : Fin F.t) (j : Fin F.t) : ℤ := if j = v then F.signs i v else 0

def terminals (i : Fin n) : Set (Fin F.t → ℤ) := insert 0 (F.site i '' (F.sites i : Set (Fin F.t)))

def balanced (V : Finset (Fin F.t)) :=
  ∃ η, Signs η ∧ ∀ i, ∀ v ∈ V, ∀ w ∈ V, v ∈ F.sites i → w ∈ F.sites i →
    η v * F.signs i v = η w * F.signs i w

def packing (q : ℕ) :=
  ∀ {m : ℕ} (V : Fin m → Finset (Fin F.t)), Pairwise (fun i j ↦ Disjoint (V i) (V j)) →
    (∀ i, ¬ F.balanced (V i)) → m ≤ q

def space := Cap.rowSpace F.M ⊔ Cap.rowSpace F.P

def encode := Value.pair (Shore.masks F.S)
  (.pair (.vec n fun i ↦ .pair (.mask (F.sites i)) (.mask (F.neg i)))
    (.pair (.integerMatrix F.M) (.integerMatrix F.P)))

structure Valid (q : ℕ) : Prop where
  partition : Partition F.S
  privateRows : ∀ r, ∃ i, ∀ j ∉ F.S i, F.M r j = 0
  tu : F.M.IsTotallyUnimodular
  independent : LinearIndependent ℚ ((overQ F.P).fromRows (overQ F.M)).row
  arity : ∀ i, (F.sites i).card ≤ 3
  height : ∀ i, localRank F.P (F.S i) ≤ 2
  exports : ∀ i z, Circuits.Circuit (null F.M) z → (∀ j ∉ F.S i, z j = 0) →
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, F.P *ᵥ z = x - y
  bound : F.packing q

end Frame

def make (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t) : Frame n :=
  ⟨f,t,M,P,S,fun i ↦ active (B i),fun i ↦ univ.filter (negative (B i))⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Ordered signed endpoints of three terminal rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

abbrev Path (t : ℕ) := Fin 3 → Option (Literal (Fin t))

def pin : Option (Literal (Fin t)) → Fin t → ℤ
  | none => 0
  | some l => unit l

def pathMatrix (p : Path t) : Trio t := Matrix.of fun i ↦ pin (p i)

structure Placed (B : Trio t) (p : Path t) : Prop where
  first : pin (p 0) - pin (p 1) = B 0
  second : pin (p 1) - pin (p 2) = B 1
  third : pin (p 0) - pin (p 2) = B 2
  same : ∀ {i j v a b}, p i = some (v,a) → p j = some (v,b) → a = b
  used : ∀ v, v ∈ active B ↔ ∃ i a, p i = some (v,a)
  edge : ∀ i j, i ≠ j → ∃ k, pin (p i) - pin (p j) = B k ∨ pin (p i) - pin (p j) = -B k

open GroupSFM GroupSFM.Machine

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {t : Ω → ℕ} {B : ∀ i, Trio (t i)}

private theorem activeCode (data : SP E (fun i ↦ .integerMatrix (B i)ᵀ)) :
    SP E (fun i ↦ .mask (active (B i))) := by
  have src : SP E (fun i ↦ .mat (overQ (B i)ᵀ)) := data
  refine src.len.mask fun F l v ↦ ?_
  have a := (src.pull l).line v
  refine (a.len.any (R := fun i j ↦ B i.1 j i.2 ≠ 0) ?_).iff fun _ ↦ by simp [active]
  intro G p j
  exact (((a.pull p).entry j).eqQ (Run.zeroQ G)).neg.iff fun _ ↦ by simp [overQ]

private theorem negativeCode (data : SP E (fun i ↦ .integerMatrix (B i)ᵀ))
    {v : ∀ i, Fin (t i)} (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (negative (B i) (v i)))) := by
  have src : SP E (fun i ↦ .mat (overQ (B i)ᵀ)) := data
  have mask := activeCode (B := B) data
  refine (mask.len.any (R := fun i a ↦ a ∈ active (B i) ∧
    (∀ b ∈ active (B i), a ≤ b) ∧ a ≠ v i ∧ ∃ j, B i j a ≠ 0 ∧ B i j a = B i j (v i)) ?_).iff
    fun _ ↦ Iff.rfl
  intro F l a
  have first := (mask.len.pull l).all (R := fun (i : Steps t) b ↦
    b ∈ active (B i.1) → i.2 ≤ b) fun _ p b ↦
      (((mask.pull (p.trans l)).mem b).imp ((a.pull p).le b)).iff fun _ ↦ Iff.rfl
  refine ((mask.pull l).mem a).conj (first.conj ((a.eqFin (key.pull l)).neg.conj
    (Q := fun _ _ ↦ True) ?_))
  have x := (src.pull l).line a
  have y := (src.line key).pull l
  refine x.len.any (R := fun i j ↦ B i.1 j i.2 ≠ 0 ∧ B i.1 j i.2 = B i.1 j (v i.1)) ?_
  intro G p j
  have z := (x.pull p).entry j
  exact ((z.eqQ (Run.zeroQ G)).neg.conj (z.eqQ ((y.pull p).entry j))).iff
    fun _ ↦ by simp [overQ]

theorem listsCode :
    open Finset Module Function in
    open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks Shore in
    ∀ {Ω : Type} {E : Env Ω} {n t : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (n i * 3)) (Fin (t i)) ℤ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (A i)ᵀ) →
      SP E (fun i ↦ lists (A i)) := by
  intro Ω E n t A size data
  have src : SP E (fun i ↦ .mat (overQ (A i)ᵀ)) := data
  refine size.vec fun F l i ↦ ?_
  let B (w : Steps n) := rows (A w.1) w.2
  have trio : SP F (fun w ↦ .integerMatrix (B w)ᵀ) := by
    change SP F (fun w ↦ .mat (overQ (B w)ᵀ))
    refine (src.len.pull l).vec fun _ p v ↦ ?_
    have x := (src.pull (p.trans l)).line v
    refine (Run.const _ 3).vector fun G r j ↦ ?_
    exact (x.pull r).entry ((Run.const G 3).packIndex (i.pull (r.trans p)) j)
  have mask := activeCode (B := B) trio
  refine mask.both (mask.len.mask fun _ p v ↦ ?_)
  exact (negativeCode (B := fun w ↦ B w.1) (trio.pull p) v).iff fun _ ↦ by simp [B]

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # Every pair on the supplied list is already a physical edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open Stable.Box (act)
open Stable.Clause (Literal)

variable {n t q f : ℕ}

private theorem flag (x : ℤ) (h : |x| = 1) : ∃ a : Bool, x = sgn a := by
  have := abs_eq_abs.mp (show |x| = |(1 : ℤ)| by simpa using h)
  exact this.elim (fun e ↦ ⟨true,e⟩) (fun e ↦ ⟨false,e⟩)

private theorem ban {A : Matrix (Fin (n*3)) (Fin t) ℤ}
    {i : Fin n} {v w : Fin t} (diff : v ≠ w)
    {a b : Bool} (left : orientation (rows A i) v = sgn a)
    (right : orientation (rows A i) w = sgn b)
    (hit : ∃ j, rows A i j = delta (orientation (rows A i)) v w ∨
      rows A i j = -delta (orientation (rows A i)) v w) :
    (Gain.Reading.physical A).ban (v,a) (w,!b) := by
  have split : delta (orientation (rows A i)) v w =
      unit (v,a) + unit (w,!b) := by
    funext j
    rw [delta,left,right]
    cases a <;> cases b <;> simp [unit,act,sgn,sub_eq_add_neg] <;> split_ifs <;> norm_num
  obtain ⟨j,h|h⟩ := hit
  · exact ⟨diff,((Shore.ports n).symm (.inl (i,j)),true),h.trans split⟩
  refine ⟨diff,((Shore.ports n).symm (.inl (i,j)),false),?_⟩
  change -rows A i j = _
  rw [h,neg_neg,split]

theorem pairBoundOf (choice : (
    ∀ {t : ℕ} {B : Trio t}, Legal B → (active B).card ≤ 3 ∧ Signs (orientation B) ∧
      ∀ j, place (active B) (orientation B) (B j))) (full : (
    ∀ {t : ℕ} {B : Trio t}, Legal B → ∀ v ∈ active B, ∀ w ∈ active B, v ≠ w →
      ∃ j, B j = delta (orientation B) v w ∨ B j = -delta (orientation B) v w)) :
    open Circuits in
    ∀ {n t q : ℕ} (A : Matrix (Fin (n*3)) (Fin t) ℤ),
      Stable.Clause.Packing (Gain.Reading.physical A) q → (∀ i, Legal (rows A i)) → bounded (rows A) q := by
  intro n t q A packing ok m sets dis bad
  refine packing sets dis fun k good ↦ bad k ?_
  obtain ⟨c,valid⟩ := good
  refine ⟨fun j ↦ sgn (c j),fun j ↦ (by decide : ∀ b, |sgn b| = 1) (c j),?_⟩
  intro i v hv w hw av aw
  by_cases same : v = w
  · rw [same]
  have sign := (choice (ok i)).2.1
  obtain ⟨a,ha⟩ := flag _ (sign v)
  obtain ⟨b,hb⟩ := flag _ (sign w)
  have ne : (c v == a) ≠ (c w == !b) :=
    valid _ _ hv hw (ban same ha hb (full (ok i) v av w aw same))
  rw [ha,hb]
  exact (by decide : ∀ x y i j : Bool, (x == i) ≠ (y == !j) →
    sgn x * sgn i = sgn y * sgn j) _ _ _ _ ne

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Shortening arbitrary generators before a comparison search -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def Strong (D a : ℕ) (P : Gain.Encoding) :=
  ∃ (q : ICode) (d e : ℕ), ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
    Cap.rho (Cap.rowSpace H) ≤ D → d₂ (Cap.rowSpace H) ≤ a →
    Runs q d e (r+n) (RecoverRegular.capSource H) (P n (Cap.rowSpace H))

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # A direct sum of explicitly presented signed stacks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n t q f : ℕ}

def reported (q : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ (p : Bool) (F : Frame n) (z : Value), F.Valid q ∧ polar p L = F.space ∧
    Shore.supplied q n F.space z ∧ y = .pair (.bit p) (.pair F.encode z)

/-- Each summand has its own site set. The two child budgets add, since
a negative cycle stays in one summand. The last payload is auxiliary. -/
inductive Witness : ℕ → ∀ n, Rational n → Value → Prop
  | empty {n q : ℕ} {L : Rational n} (zero : n = 0) : Witness q n L noResult
  | single {n q : ℕ} (p : Bool) (F : Frame n) (z : Value) (ok : F.Valid q) :
      Witness q n (polar p F.space) (.pair (.bit false) (.pair (.bit p) (.pair F.encode z)))
  | join {n q r : ℕ} (X : Finset (Fin n)) {U : Rational X.card} {V : Rational Xᶜ.card}
      {u v : Value} (left : Witness q _ U u) (right : Witness r _ V v) :
      Witness (q+r) n (DisplayTree.assemble X U V) (combine X u v)

def specification (K : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, distance L R ≤ K ∧ Cap.rho R ≤ 2^K ∧ ThreeRead.dyadic R ∧
    ∃ k ≤ K, Witness k n R y

def limit (t h : ℕ) := max (total t h) (2^h * qBound t)

def found (t h : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, products (reported (qBound t)) h n R y ∧ codimSum L R ≤ total t h ∧
    Cap.rho R ≤ 2^(2^h * qBound t) ∧ ThreeRead.dyadic R

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Packing budgets of reported products

At height h a leaf may use any budget up to 2^h times the original
bound. At a join the two child budgets add to this exact amount.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Binary DisplayTree Shore

private theorem leafBudget {q n : ℕ} (h : ℕ) {L : Rational n} {y}
    (data : leaf (reported q) n L y) : Witness (2^h*q) n L y := by
  rcases data with ⟨zero,rfl⟩ | ⟨_,⟨p,F,z,ok,eq,_,rfl⟩,rfl⟩
  · exact .empty zero
  have bound : q ≤ 2^h*q := Nat.le_mul_of_pos_left _ (by positivity)
  have larger : F.Valid (2^h*q) :=
    { ok with bound := fun V disj bad ↦ (ok.bound V disj bad).trans bound }
  have rev : polar p F.space = L := by
    rw [← eq]
    cases p <;> simp [polar]
  rw [← rev]
  exact .single p F z larger

theorem totalBudget :
    open Finset Matrix Module Function in
    open PortMinor PortMap Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ q h n L y, products (reported q) h n L y → Witness (2^h*q) n L y := by
  intro q h
  induction h with
  | zero => exact fun _ _ _ data ↦ leafBudget 0 data
  | succ h ih =>
    intro n L y data
    rcases data with l | ⟨X,U,V,u,v,rfl,left,right,rfl⟩
    · exact leafBudget (h+1) l
    rw [pow_succ,mul_two,add_mul]
    exact .join X (ih _ U u left) (ih _ V v right)

theorem finish :
    open Finset Matrix Module Function in
    open PortMinor PortMap Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ t h n L y, found t h n L y → specification (limit t h) n L y := by
  rintro t h n L y ⟨R,data,dist,cap,powers⟩
  have size : 2^h * qBound t ≤ limit t h := le_max_right _ _
  exact ⟨R,(distance_le_codimSum L R).trans (dist.trans (le_max_left _ _)),
    cap.trans (Nat.pow_le_pow_right (by decide) size),powers,
    _,size,totalBudget _ _ _ _ _ data⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # Recovering integral generators from a product encoding -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open DisplayTree GroupSFM.Machine

def Readable (E : Gain.Encoding) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : ∀ i, Rational (n i)} {z : Ω → Value},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .idx (n i)) → BitData src z → (∀ i, E (n i) (X i) (z i)) →
    ∃ (r : Ω → ℕ) (A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      BitData src (fun i ↦ .integerMatrix (A i)) ∧ ∀ i, Cap.rowSpace (A i) = X i

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # Pricing by a readable comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def around (E : Gain.Encoding) (C k : ℕ) : Gain.Encoding := fun n X z ↦
  ∃ R, E n R z ∧ Cap.rho R ≤ C ∧ distance X R ≤ k

def priced (E : Gain.Encoding) : Prop :=
  ∀ C : ℕ, 0 < C → Gain.BasePricing E C

def divisible (E : Gain.Encoding) : Prop :=
  ∀ k d : ℕ, 0 < d → Gain.ClassSplitting (fun n X ↦ ∃ z, E n X z) k d

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Integral height coordinates for a supplied panel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Matrix PortMap Shore Replication GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n f t : ℕ}

def OrientedPanel (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  (∃ (S : Shore.Family n) (p : Fin n → ℕ) (D : Boards (Domain S) p) (e : Fin n ≃ Cells S),
    (∀ i, (D i).Valid) ∧ panelMatches D (ports n) e F ∧
    allowed ℚ D (copies (Actual.readings ℚ A) (ports n).symm)) ∧
  (∀ j, Gain.Reading.Simple (A j)) ∧ Gain.Reading.grounded A ∧ Stack F A

def panelChart (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ)
    (R : Matrix (Fin (t+f)) (Fin n) ℤ) : Gain.Reading.Chart n :=
  ⟨t+f, (Gain.stack (F.back A) F.M)ᵀ, R⟩

def heightLimit (n : ℕ) : ℕ := n * 3 * (n * (n * 2))

structure PanelInverse (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ)
    (R : Matrix (Fin (t+f)) (Fin n) ℤ) : Prop where
  left : R * (Gain.stack (F.back A) F.M)ᵀ = 1
  small : ∀ i : Fin t, ∀ j, |R (i.castAdd f) j| ≤ (heightLimit n : ℤ)
  space : Cap.rowSpace (panelChart F A R).proj = Binary.dual (F.space A)

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open PortMinor PortChart.ReadersProof
open private masked masked_tu from GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport
open private padding from GroupOptimization.DeltaModularIP.Shared.PortChart.PortNormalize

variable {S : Shore.Family n} {p : Fin n → ℕ}

private def big (D : Boards (Domain S) p) : Parts (Domain S) (fun i ↦ p i + 3) 0 :=
  fun i ↦ ⟨Matrix.of (Fin.cons 0 (Fin.cons (D i).a (Fin.cons (D i).b (D i).T))),
    0,0,0,0⟩

private theorem bigTU {D : Boards (Domain S) p} (ok : ∀ i, (D i).Valid) :
    (privateMat (big D) Empty).IsTotallyUnimodular := by
  have eq : privateMat (big D) Empty = masked (big D) Empty Finset.univ := by
    ext i j
    simp [masked]
  rw [eq]
  apply masked_tu
  intro i
  let T : PortChart.Table (Domain S i) (p i) ℤ := ⟨(D i).T,(D i).a,(D i).b⟩
  have h : T.proper := ⟨(ok i).model 0 0 (fun _ ↦ rfl) (fun _ ↦ rfl),(ok i).linked⟩
  apply padding (tu h)
  intro k
  cases k using Fin.cases with
  | zero => exact .inl rfl
  | succ j => exact .inr ⟨j,rfl⟩

private def pick (p : Fin n → ℕ) (z : Fin n × Fin 3) : Rows (fun i ↦ p i + 3) :=
  ⟨z.1, ![Fin.succ 0, Fin.succ (Fin.succ 0), 0] z.2⟩

private theorem receiveRow (D : Boards (Domain S) p) (z : Fin n × Fin 3) (j : Cells S) :
    receive D (.inl z) j = privateMat (big D) Empty (pick p z) j := by
  rcases z with ⟨i,k⟩
  rcases j with ⟨l,j⟩ | j
  · by_cases h : i = l
    · subst l
      fin_cases k <;> simp only [receive,privateMat,pick,big,Matrix.of_apply,
        fromCols_apply_inl,eq_self,ite_true,dite_true] <;> rfl
    simp [receive,privateMat,pick,h]
  exact j.elim

private theorem privateRow (D : Boards (Domain S) p) (r : Rows p) (j : Cells S) :
    privateMat (base D) Empty r j =
      privateMat (big D) Empty ⟨r.1,r.2.succ.succ.succ⟩ j := by
  rcases r with ⟨i,k⟩
  rcases j with ⟨l,j⟩ | j
  · by_cases h : i = l
    · subst l
      simp [privateMat,base,big]
      rfl
    simp [privateMat,h]
  exact j.elim

theorem stack_left {m r : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (M : Matrix (Fin r) (Fin n) ℤ)
    (i : Fin m) : Gain.stack P M (i.castAdd r) = P i := Fin.append_left P M i

theorem stack_right {m r : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (M : Matrix (Fin r) (Fin n) ℤ)
    (i : Fin r) : Gain.stack P M (i.natAdd m) = M i := Fin.append_right P M i

theorem stackTU (h : OrientedPanel F A) :
    (Gain.stack F.Y F.M).IsTotallyUnimodular := by
  obtain ⟨S,p,D,e,ok,matchF,_⟩ := h.1
  obtain ⟨ρ,hρ⟩ := matchF.1
  have y : F.Y = (receive D).submatrix (Shore.ports n) e := by
    ext i j
    have eq := (matchF.2.2 (Pi.single i 1)).trans
      ((numbered (D := D) (Shore.ports n) e ρ).2.2 _).symm
    simpa [overQ,panel,vecMul,dotProduct,Pi.single_apply] using congrFun eq j
  let u := fun i : Fin (n*3) ↦ pick p (finProdFinEquiv.symm i)
  let v : Fin f → Rows (fun i ↦ p i + 3) := fun i ↦
    ⟨(ρ i).1,(ρ i).2.succ.succ.succ⟩
  have eq : Gain.stack F.Y F.M =
      (privateMat (big D) Empty).submatrix (Fin.append u v) e := by
    rw [hρ,y]
    ext i j
    cases i using Fin.addCases with
    | left i =>
      rw [stack_left,submatrix_apply,submatrix_apply,Fin.append_left]
      exact receiveRow D (finProdFinEquiv.symm i) (e j)
    | right i =>
      rw [stack_right,submatrix_apply,submatrix_apply,Fin.append_right]
      exact privateRow D (ρ i) (e j)
  rw [eq]
  exact (bigTU ok).submatrix _ _

end GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open private readDot from GroupOptimization.DeltaModularIP.Shared.PortMap.PortReader
open private private_space row_mul from GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanel

private theorem cancel {U V : Type} (e : U ≃ V) (z : V → ℚ) :
    read ℚ e.symm (read ℚ e z) = z := by ext i; simp

theorem killed (h : OrientedPanel F A) : F.M * F.X = 0 := by
  obtain ⟨S,p,D,e,ok,matchF,_⟩ := h.1
  obtain ⟨ρ,hρ⟩ := matchF.1
  ext i j
  have mem : (overQ F.M).row i ∈ copies (core ℚ D) e := by
    rw [← private_space D e ρ, ← hρ]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨z,hz,eq⟩ := mem_copies.mp mem
  have vanish : pull ℚ D z = 0 := by
    ext (⟨l,s⟩ | y)
    · obtain ⟨x,y⟩ := private_zero (ok l) (hz.2 l)
      fin_cases s <;> simp [pull,x,y]
    exact y.elim
  apply Int.cast_injective (α := ℚ)
  change ((F.M * F.X).map (Int.castRingHom ℚ)).row i j = ((0 : ℤ) : ℚ)
  rw [row_mul, matchF.2.1, ← show read ℚ e z = ((F.M.map (Int.castRingHom ℚ)).row i) from eq,
    cancel, vanish, map_zero, Pi.zero_apply,Int.cast_zero]

theorem public_read (h : OrientedPanel F A) : F.back A * F.X = Aᵀ := by
  obtain ⟨S,p,D,e,ok,matchF,allowed⟩ := h.1
  ext i j
  let z := (Aᵀ.map (Int.castRingHom ℚ)).row i
  have mem : z ∈ Actual.readings ℚ A := Submodule.subset_span ⟨i,rfl⟩
  have adm := allowed _ (mem_copies.mpr ⟨z,mem,rfl⟩)
  apply Int.cast_injective (α := ℚ)
  change ((F.back A * F.X).map (Int.castRingHom ℚ)).row i j = z j
  rw [PortMap.Panel.back,row_mul,matchF.2.1,row_mul,matchF.2.2,cancel]
  rw [restore ok adm]
  simp [z]

private theorem bounded {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Domain S) p} (ok : ∀ l, (D l).Valid)
    (w : Ports (Fin n) Empty → ℚ) (b : ∀ j, |w j| ≤ 1) (j : Ports (Fin n) Empty) :
    |pull ℚ D (install ℚ D w) j| ≤ 2 := by
  rcases j with ⟨l,s⟩ | j
  · have x : |blockWord ℚ (install ℚ D w) l ⬝ᵥ (fun k ↦ ((D l).x k : ℚ))| ≤ 1 := by
      rw [readDot,(ok l).apart.1]
      rcases (ok l).left with ⟨zero,_⟩ | one
      · simp [zero]
      simpa [one] using b (.inl (l,0))
    have y : |blockWord ℚ (install ℚ D w) l ⬝ᵥ (fun k ↦ ((D l).y k : ℚ))| ≤ 1 := by
      rw [readDot,(ok l).apart.2]
      rcases (ok l).right with ⟨zero,_⟩ | one
      · simp [zero]
      simpa [one] using b (.inl (l,1))
    fin_cases s <;> simp [pull]
    · exact x.trans (by norm_num)
    · exact y.trans (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add x y).trans (by norm_num))
  exact j.elim

private theorem pairSmall (h : OrientedPanel F A) (i j : Fin (n*3)) :
    |(F.Y * F.X) i j| ≤ 2 := by
  obtain ⟨S,p,D,e,ok,matchF,_⟩ := h.1
  let z : Fin (n*3) → ℚ := Pi.single i (1 : ℚ)
  have eq : z ᵥ* overQ (F.Y * F.X) =
      read ℚ (ports n) (pull ℚ D (install ℚ D (read ℚ (ports n).symm z))) := by
    rw [show overQ (F.Y * F.X) = overQ F.Y * overQ F.X from Matrix.map_mul,
      ← vecMul_vecMul,matchF.2.2,matchF.2.1,cancel]
  have b : ∀ l, |read ℚ (ports n).symm z l| ≤ 1 := by
    intro l
    simp [z,Pi.single_apply]
    split <;> simp
  have bound : |(z ᵥ* overQ (F.Y * F.X)) j| ≤ 2 := by
    rw [eq]
    exact bounded ok _ b (ports n j)
  have : |((F.Y * F.X) i j : ℚ)| ≤ 2 := by
    simpa [z,overQ,vecMul,dotProduct,Pi.single_apply] using bound
  exact_mod_cast this

theorem stackSmall (h : OrientedPanel F A) (i : Fin (n*3+f)) (j : Fin (n*3)) :
    |(Gain.stack F.Y F.M * F.X) i j| ≤ 2 := by
  cases i using Fin.addCases with
  | left i =>
    rw [Matrix.mul_apply,stack_left]
    exact pairSmall h i j
  | right i =>
    rw [Matrix.mul_apply,stack_right]
    change |(F.M * F.X) i j| ≤ 2
    simp [killed h]

end GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.Product

open Finset Matrix GroupConstrainedIP Gain Gain.RaiseSheet
open scoped Classical

variable {n : ℕ} {J : Base} {X : Finset (Fin J.n)} {I : Box J.n}

abbrev restrictBase (J : Base) (X : Finset (Fin J.n)) : Base where
  n := X.card
  h := J.h
  T := restrictCols X J.T
  f := J.f
  L := ⟨J.L.m,J.L.G,J.L.add,J.L.e,J.L.γ ∘ X.orderEmbOfFin rfl,J.L.r⟩
  extra := J.extra

def restrictBox (X : Finset (Fin n)) (I : Box n) : Box X.card where
  lower := I.lower ∘ X.orderEmbOfFin rfl
  upper := I.upper ∘ X.orderEmbOfFin rfl
  bounds _ := I.bounds _

private theorem keep_sum {G : Type} [AddCommMonoid G] (X : Finset (Fin n)) (f : Fin n → G)
    (zero : ∀ i ∉ X, f i = 0) :
    (∑ i, f (X.orderEmbOfFin rfl i)) = ∑ i, f i := by
  rw [← sum_subset (subset_univ X) (show ∀ i ∈ univ, i ∉ X → f i = 0 from fun i _ ↦ zero i)]
  refine sum_bij (fun i _ ↦ X.orderEmbOfFin rfl i) (fun i _ ↦ X.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ h ↦ (X.orderEmbOfFin rfl).injective h) ?_ (fun _ _ ↦ rfl)
  intro i hi
  obtain ⟨j,rfl⟩ := (X.range_orderEmbOfFin rfl).ge hi
  exact ⟨j,mem_univ _,rfl⟩

def pins (I : Box n) (X : Finset (Fin n)) := On X I.lower ∧ On X I.upper

private theorem supported (p : pins I X) {x : Fin J.n → ℤ} (hx : J.feasible I x) : On X x := by
  intro i hi
  have b := hx.1 i
  rw [p.1 i hi,p.2 i hi] at b
  exact le_antisymm b.2 b.1

private theorem feasibility (p : pins I X) {x : Fin J.n → ℤ} (h : On X x) :
    (restrictBase J X).feasible (restrictBox X I) (x ∘ X.orderEmbOfFin rfl) ↔ J.feasible I x := by
  have eq : label (J.L.γ ∘ X.orderEmbOfFin rfl) (x ∘ X.orderEmbOfFin rfl) = label J.L.γ x :=
    keep_sum X (fun i ↦ x i • J.L.γ i) fun i hi ↦ by simp [h i hi]
  unfold Base.feasible
  refine and_congr ?_ (and_congr (congrArg (· = J.f) (restrict_int J.T h)).to_iff
    (congrArg (· = J.L.r) eq).to_iff)
  constructor
  · intro box i
    by_cases hi : i ∈ X
    · obtain ⟨j,rfl⟩ := (X.range_orderEmbOfFin rfl).ge hi
      exact box j
    rw [h i hi,p.1 i hi,p.2 i hi]
    exact ⟨le_rfl,le_rfl⟩
  exact fun box _ ↦ box _

theorem no_solution (p : pins I X)
    (none : ¬∃ y, (restrictBase J X).feasible (restrictBox X I) y) :
    ¬∃ x, J.feasible I x :=
  fun ⟨_,hx⟩ ↦ none ⟨_,(feasibility p (supported p hx)).mpr hx⟩

theorem optimal_pad (p : pins I X) {c : Fin J.n → ℤ} {y : Fin X.card → ℤ}
    (win : Duo.Wins (restrictBase J X) (restrictBox X I) (c ∘ X.orderEmbOfFin rfl) y) :
    Duo.Wins J I c (pad X y) := by
  have retr : pad X y ∘ X.orderEmbOfFin rfl = y := funext (at_col y)
  have cost (x : Fin J.n → ℤ) (h : On X x) :
      (c ∘ X.orderEmbOfFin rfl) ⬝ᵥ (x ∘ X.orderEmbOfFin rfl) = c ⬝ᵥ x :=
    keep_sum X (fun i ↦ c i * x i) fun i hi ↦ by simp [h i hi]
  refine ⟨(feasibility p (off y)).mp (by rw [retr]; exact win.1),?_⟩
  intro x hx
  have hz := supported p hx
  rw [← cost _ (off y),retr,← cost _ hz]
  exact win.2 _ ((feasibility p hz).mpr hx)

end GroupOptimization.DeltaModularIP.Shared.Terminals.Product

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.Product

open Finset Matrix GroupConstrainedIP Gain Gain.RaiseSheet Cap
open GroupSFM GroupSFM.Machine Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
  {J : Ω → Base} {X : ∀ i, Finset (Fin (J i).n)}
  {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}

private theorem restrictCode (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    Binary src (fun i ↦ (restrictBase (J i) (X i)).input
      (restrictBox (X i) (I i)) (c i ∘ (X i).orderEmbOfFin rfl)) := by
  refine Binary.map arg.fst (arg.pair mask) fun E data ↦ ?_
  have a := data.fst
  have sel := data.snd
  have ids := sel.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  have mat : SP E (fun i ↦ .mat (overQ (J i).T)) := a.snd.fst.fst
  have pick {v : ∀ i, Fin (J i).n → Value} (vec : SP E (fun i ↦ .vec (J i).n (v i))) :
      SP E (fun i ↦ .vec (X i).card (v i ∘ (X i).orderEmbOfFin rfl)) := by
    refine sel.card.vec fun _ l j ↦ ?_
    have key := (ids.pull l).get (i := fun i ↦ i.2) j
    exact (vec.pull l).get (i := fun i ↦ (X i.1).orderEmbOfFin rfl i.2) key
  have lab := a.snd.snd.snd.fst
  have box := a.snd.snd.snd.snd
  have labels := lab.fst.both ((pick lab.snd.fst).both lab.snd.snd)
  have prices := ((pick box.fst.fst).both (pick box.fst.snd)).both (pick box.snd)
  exact a.fst.both (((mat.pickColumns ids).both a.snd.fst.snd).both
    (a.snd.snd.fst.both (labels.both prices)))

private theorem padSum {N : ℕ} (S : Finset (Fin N)) (y : Fin S.card → ℤ) (j : Fin N) :
    ((pad S y j : ℤ) : ℚ) = ∑ k, if S.orderEmbOfFin rfl k = j then (y k : ℚ) else 0 := by
  by_cases hj : j ∈ S
  · obtain ⟨a,rfl⟩ := (S.range_orderEmbOfFin rfl).ge hj
    simp [at_col]
  have away (k) : S.orderEmbOfFin rfl k ≠ j := fun e ↦ hj (e ▸ S.orderEmbOfFin_mem rfl k)
  simp [off y j hj,away]

private theorem padCode {S : ∀ i, Finset (Fin (n i))} {y : ∀ i, Fin (S i).card → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (mask : Binary src (fun i ↦ .mask (S i)))
    (value : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .integerVector (pad (S i) (y i))) := by
  refine Binary.map seed (mask.pair value) fun E h ↦ ?_
  have ids := h.fst.orderedIndices (r := fun i ↦ (S i).card) fun _ ↦ rfl
  refine h.fst.len.vector fun _ l j ↦ ?_
  simp only [padSum]
  refine (h.snd.len.pull l).sumQ fun F t k ↦ ?_
  have col := (ids.pull (t.trans l)).get (i := fun i ↦ i.2) k
  have val := (h.snd.pull (t.trans l)).entry k
  refine ((col.eqFin (j.pull t)).ite val (Run.zeroQ F)).congr fun _ ↦ ?_
  simp [apply_ite Value.rat]

theorem call {E : Encoding} {D g : ℕ} (solve : BasePricingAt E D g)
    (ok : ∀ i, (restrictBase (J i) (X i)).Ready E D g) (pin : ∀ i, pins (I i) (X i))
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  have req := restrictCode arg mask
  obtain ⟨q,d,e,run⟩ := solve
  have res := Procedure.pre ⟨q,d,e,fun i ↦ run _ (ok i) (restrictBox (X i) (I i))
    (c i ∘ (X i).orderEmbOfFin rfl)⟩ req
  refine StepCode.dispatch (Y := fun i ↦ Fin (X i).card → ℤ)
    (pack := fun _ ↦ Value.integerVector) res ?_ ?_
  · intro Ξ π y code good
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
    have word := padCode (S := fun i ↦ X (π i)) (y := y)
      (arg.fst.pull π) (mask.pull π) code
    exact ((yes.pull π).pair word).result fun i ↦
      .inr ⟨_,rfl,optimal_pad (J := J (π i)) (c := c (π i)) (pin (π i)) (good i)⟩
  intro Ξ π missing
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  exact ((no.pair no).pull π).result fun i ↦ .inl ⟨rfl,no_solution (pin _) (missing i)⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals.Product

end

/-! # Recovering the two families from a display join

Masking a row to one shore preserves the assembled equation space.
Restricting columns reads each projection in its original increasing order.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Binary DisplayTree Gain Matrix Replication

variable {n h : ℕ} {T : Matrix (Fin h) (Fin n) ℤ}

private theorem projections (S : Set (Fin n)) (U : Submodule ℚ (S → ℚ))
    (W : Submodule ℚ (↥(Sᶜ) → ℚ)) :
    project (cutSum S U W) S = U ∧ project (cutSum S U W) Sᶜ = W := by
  constructor
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_cutSum.mp hy).1
    intro hx
    obtain ⟨y,hz,he⟩ := exists_zero_extension S x
    refine mem_project.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,he⟩
    · rwa [he]
    rw [hz]
    exact W.zero_mem
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_cutSum.mp hy).2
  intro hx
  obtain ⟨y,hz,he⟩ := exists_zero_extension Sᶜ x
  rw [compl_compl] at hz
  refine mem_project.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,he⟩
  · rw [hz]
    exact U.zero_mem
  rwa [he]

private theorem separable (X : Finset (Fin n)) {U : Submodule ℚ (↥X → ℚ)}
    {W : Submodule ℚ (↥((↑X : Set (Fin n))ᶜ) → ℚ)}
    (eq : Cap.rowSpace T = cutSum (↑X) U W) : Flow.Separable T X := by
  let A := Matrix.of fun i j ↦ if j ∈ X then T i j else 0
  have sub : Cap.rowSpace A ≤ Cap.rowSpace T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have row : (fun j ↦ (T i j : ℚ)) ∈ Cap.rowSpace T := Submodule.subset_span ⟨i,rfl⟩
    rw [eq] at row ⊢
    refine mem_cutSum.mpr ⟨?_,?_⟩
    · convert (mem_cutSum.mp row).1 using 1
      funext j
      change (A i j.val : ℚ) = (T i j.val : ℚ)
      simp [A,show j.val ∈ X from j.property]
    convert W.zero_mem using 1
    funext j
    simp [A,show j.val ∉ X from j.property]
  intro x hx
  refine Eq.trans ?_ (real_kernel_mono sub hx)
  funext i
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ X <;> simp [A,realMatrix,hj]

private theorem ordered (B : Finset (Fin n)) (S : Set (Fin n)) (e : Fin B.card ≃ S)
    (order : (B.orderEmbOfFin rfl : Fin B.card → Fin n) = Subtype.val ∘ e)
    (U : Rational B.card) (eq : project (Cap.rowSpace T) S = copies U e.symm) :
    Cap.rowSpace (restrictCols B T) = U := by
  have read : Cap.rowSpace (restrictCols B T) =
      copies (Cap.rowSpace T) (B.orderEmbOfFin rfl) := span_read _ _
  rw [read,order,← copies_comp]
  change copies (project (Cap.rowSpace T) S) e = U
  rw [eq]
  exact copies_leftInverse U e.symm_apply_apply

theorem parallelJoin :
    ∀ (P Q : Gain.Family) {n : ℕ} (X : Finset (Fin n))
      (V : Rational X.card) (Y : Rational Xᶜ.card),
      P _ V → Q _ Y → Flow.Parallel P Q n (DisplayTree.assemble X V Y) := by
  intro P Q n X V Y left right
  obtain ⟨T,_,eq⟩ := Cap.exists_presentation (DisplayTree.assemble X V Y)
  obtain ⟨inside,out⟩ := projections (↑X : Set (Fin n))
    (copies V (X.orderIsoOfFin rfl).symm) (copies Y (outside X).symm)
  refine ⟨_,T,eq,X,separable X eq,?_,?_⟩
  · rw [Fits,ordered (T := T) X (↑X) (X.orderIsoOfFin rfl).toEquiv rfl V
      (by rw [eq]; exact inside)]
    exact left
  change Fits Q (restrictCols Xᶜ T)
  rw [Fits,ordered (T := T) Xᶜ (↑X : Set (Fin n))ᶜ (outside X) rfl Y (by rw [eq]; exact out)]
  exact right

end GroupOptimization.DeltaModularIP.Shared.Terminals
