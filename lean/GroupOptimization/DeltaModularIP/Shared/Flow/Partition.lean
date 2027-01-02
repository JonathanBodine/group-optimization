import GroupOptimization.DeltaModularIP.Shared.Flow.Equality
import GroupOptimization.DeltaModularIP.Shared.FlowPrivate.TU
import GroupOptimization.DeltaModularIP.Shared.Terminals.FactorCases

/-! # Signed three-terminal tables with integral costs and group marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

variable {n s p g : ℕ} {G : Type} [AddCommGroup G]

namespace Tables

variable (A : Fin s → Path n) (T : Fin s → Menu G)

abbrev Pick := ∀ j, Fin (T j).size

def balance (S : Finset (Fin n)) :=
  ∃ c : Fin n → Bool, ∀ j k l v a w b,
    A j k = some (v,a) → A j l = some (w,b) → v ∈ S → w ∈ S →
    (c v == a) = (c w == b)

def pack (r : ℕ) :=
  ∀ {m : ℕ} (B : Fin m → Finset (Fin n)), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, ¬ balance A (B i)) → m ≤ r

structure Valid (r : ℕ) : Prop where
  nonempty : ∀ j, 0 < (T j).size
  exchange : ∀ j, (T j).Exchange
  separate : ∀ j k l v a b, A j k = some (v,a) → A j l = some (v,b) → k = l
  missing : ∀ j k, A j k = none → ∀ i, (T j).q i k = 0
  packed : pack A r

def emit (P : Path n) (x : Triple) : Fin n → ℤ := ∑ k, x k • pin (P k)

def total (x : Pick T) : Fin n → ℤ := ∑ j, emit (A j) ((T j).q (x j))

def mark (x : Pick T) : G := ∑ j, (T j).h (x j)

def cost (x : Pick T) : ℤ := ∑ j, (T j).c (x j)

def answer (d : Fin n → ℤ) (a : G) (yes : Prop) (x : Pick T) :=
  (yes → total A T x = d ∧ mark T x = a) ∧
    ∀ y, total A T y = d → mark T y = a → yes ∧ cost T x ≤ cost T y

def paths : Value := .vec s fun j ↦ .integerMatrix (pathMatrix (A j))

def menus (e : Fin g ≃ G) : Value := .vec s fun j ↦ (T j).input e

def output (yes : Prop) (x : Pick T) : Value :=
  .pair (.bit (decide yes)) (.vec s fun j ↦ .idx (x j).val)

end Tables

def PriceAt (r g : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n s p : Ω → ℕ} {L : ∀ i, Labelling.{0} (p i)}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {d : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ Tables.paths (A i)) →
    BitData src (fun i ↦ Tables.menus (T i) (L i).e) →
    BitData src (fun i ↦ .integerVector (d i)) →
    (∀ i, (L i).m ≤ g) → (∀ i, Tables.Valid (A i) (T i) r) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Tables.Pick (T i)),
      BitData src (fun i ↦ Tables.output (T i) (yes i) (x i)) ∧
      ∀ i, Tables.answer (A i) (T i) (d i) (L i).r (yes i) (x i)

def TablePricing : Prop := ∀ r g, PriceAt r g

end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

variable {t : ℕ} {G : Type} [AddCommGroup G] (P : Path t)

def live (i : Fin 3) := ∀ j, P j = P i → i ≤ j

def bin (i j : Fin 3) := live P i ∧ P j = P i

theorem rep (j : Fin 3) : ∃! i, bin P i j := by
  let s := univ.filter fun i ↦ P i = P j
  have mem (i) : i ∈ s ↔ P i = P j := by simp [s]
  have hs : s.Nonempty := ⟨j,(mem j).mpr rfl⟩
  have eq := (mem _).mp (min'_mem s hs)
  refine ⟨s.min' hs, ⟨fun i e ↦ min'_le s i ((mem _).mpr (e.trans eq)),eq.symm⟩,
    fun i h ↦ le_antisymm (h.1 _ (eq.trans h.2)) (min'_le _ _ ((mem i).mpr h.2.symm))⟩

def fuse : Triple →+ Triple where
  toFun x i := ∑ j, if bin P i j then x j else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [ite_add_zero,sum_add_distrib]

theorem fuse_apply (x : Triple) (i) :
    fuse P x i = ∑ j, if bin P i j then x j else 0 := rfl

theorem sum_fuse {M : Type} [AddCommMonoid M] [Module ℤ M]
    (x : Triple) (v : Fin 3 → M) (h : ∀ i j, bin P i j → v i = v j) :
    ∑ i, fuse P x i • v i = ∑ j, x j • v j := by
  simp only [fuse_apply,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨i,b,only⟩ := rep P j
  rw [sum_eq_single i]
  · rw [ite_eq_left b,h i j b]
  · intro k _ ne
    rw [ite_eq_right (mt (only k) ne),zero_smul]
  simp

theorem zeroSum {x : Triple} (h : x ∈ W) : ∑ j, x j = 0 := by
  change x 0 + x 1 + x 2 = 0 at h
  simpa [Fin.sum_univ_succ,← add_assoc] using h

theorem balanced {x : Triple} (h : x ∈ W) : fuse P x ∈ W := by
  have e := sum_fuse P x (fun _ ↦ (1:ℤ)) (fun _ _ _ ↦ rfl)
  change fuse P x 0 + fuse P x 1 + fuse P x 2 = 0
  simpa [Fin.sum_univ_succ,← add_assoc] using
    (show ∑ i, fuse P x i = 0 by simpa [zeroSum h] using e)

theorem coord (i : Fin 3) :
    (∀ x ∈ W, fuse P x i = 0) ∨
    ∃ j, (∀ x ∈ W, fuse P x i = x j) ∨ (∀ x ∈ W, fuse P x i = -x j) := by
  have run (x : Triple) : fuse P x i =
      (if bin P i 0 then x 0 else 0) + (if bin P i 1 then x 1 else 0) +
        (if bin P i 2 then x 2 else 0) := by simp [fuse_apply,Fin.sum_univ_succ,add_assoc]
  by_cases a : bin P i 0 <;> by_cases b : bin P i 1 <;> by_cases c : bin P i 2
  · left; intro x h; simpa [run,a,b,c] using (show x 0 + x 1 + x 2 = 0 from h)
  · exact .inr ⟨2,.inr (fun x h ↦ by
      simp [run,a,b,c]; exact eq_neg_of_add_eq_zero_left h)⟩
  · right; refine ⟨1,.inr ?_⟩; intro x h; change x 0 + x 1 + x 2 = 0 at h; simp [run,a,b,c]; omega
  · exact .inr ⟨0,.inl (fun x _ ↦ by simp [run,a,b,c])⟩
  · right; refine ⟨0,.inr ?_⟩; intro x h; change x 0 + x 1 + x 2 = 0 at h; simp [run,a,b,c]; omega
  · exact .inr ⟨1,.inl (fun x _ ↦ by simp [run,a,b,c])⟩
  · exact .inr ⟨2,.inl (fun x _ ↦ by simp [run,a,b,c])⟩
  · exact .inl (fun x _ ↦ by simp [run,a,b,c])

theorem bound {x : Triple} {B : ℤ} (h : x ∈ W) (b : ∀ j, |x j| ≤ B) (i) :
    |fuse P x i| ≤ B := by
  rcases coord P i with e|⟨j,e|e⟩
  · rw [e x h,abs_zero]; exact (abs_nonneg _).trans (b 0)
  · rw [e x h]; exact b j
  rw [e x h,abs_neg]; exact b j

theorem conform {x y : Triple} (ax : x ∈ W) (ay : y ∈ W)
    (h : Polyhedra.ConformalTo x y) : Polyhedra.ConformalTo (fuse P x) (fuse P y) := by
  intro i
  rcases coord P i with e|⟨j,e|e⟩
  · simp [e x ax]
  · rw [e x ax,e y ay]; exact h j
  rw [e x ax,e y ay,neg_mul_neg]
  exact ⟨fun eq ↦ neg_eq_zero.mpr ((h j).1 (neg_eq_zero.mp eq)), (h j).2⟩

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

variable {t : ℕ} (P : Path t)

def raised : Option (Stable.Clause.Literal (Fin t)) → Stable.Clause.Literal (Fin (t+1))
  | none => (0,true)
  | some (v,a) => (v.succ,a)

def path : Path (t+1) := fun i ↦ if live P i then some (raised (P i)) else none

theorem pin_inj : Function.Injective (Terminals.pin (t := t)) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) h
  · rfl
  · have := congrFun h j
    cases b <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act] at this
  · have := congrFun h i
    cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act] at this
  have e := congrFun h i
  by_cases eq : i = j
  · subst j
    cases a <;> cases b <;> simp_all [Terminals.pin,Gain.Reading.unit,Stable.Box.act]
  cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act,eq] at e

theorem atGround (i) : Terminals.pin (path P i) 0 = if live P i ∧ P i = none then 1 else 0 := by
  by_cases h : live P i
  · cases e : P i with
    | none => simp_all [path,Terminals.pin,raised,Gain.Reading.unit,Stable.Box.act]
    | some x => rcases x with ⟨j,b⟩; simp [path,h,e,Terminals.pin,raised,Gain.Reading.unit,Ne.symm (Fin.succ_ne_zero j)]
  simp [path,h,Terminals.pin]

theorem atReal (i) (v : Fin t) :
    Terminals.pin (path P i) v.succ = if live P i then Terminals.pin (P i) v else 0 := by
  by_cases h : live P i
  · simp only [path,ite_eq_left h]
    cases P i with
    | none => simp [Terminals.pin,raised,Gain.Reading.unit]
    | some x => rcases x with ⟨j,b⟩; simp [Terminals.pin,raised,Gain.Reading.unit]
  simp [path,h,Terminals.pin]

theorem realEmit (x : Triple) (v : Fin t) :
    Tables.emit (path P) (fuse P x) v.succ = Tables.emit P x v := by
  have e := sum_fuse P x (fun i ↦ Terminals.pin (P i) v) (fun i j h ↦ by rw [h.2])
  simp only [Tables.emit,Finset.sum_apply,Pi.smul_apply,atReal]
  rw [← e]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : live P i
  · rw [ite_eq_left h]
  simp [fuse_apply,bin,h]

theorem missing {i} (e : path P i = none) (x : Triple) : fuse P x i = 0 := by
  have h : ¬ live P i := by simp [path] at e; exact e
  simp [fuse_apply,bin,h]

theorem separate {B : Trio t} (ok : Placed B P) (i j v a b)
    (x : path P i = some (v,a)) (y : path P j = some (v,b)) : i = j := by
  simp [path] at x y
  have eq : P i = P j := by
    have hv : (raised (P i)).1 = (raised (P j)).1 := congrArg Prod.fst (x.2.trans
      (show (v,a) = (v,a) from rfl)) |>.trans (congrArg Prod.fst y.2).symm
    cases e : P i with
    | none => cases f : P j <;> simp [e,f,raised] at hv ⊢; exact Fin.succ_ne_zero _ hv.symm
    | some u =>
      rcases u with ⟨w,c⟩
      cases f : P j with
      | none => simp [e,f,raised] at hv
      | some z =>
        rcases z with ⟨l,d⟩
        simp [e,f,raised] at hv
        subst l
        rw [ok.same e f]
  exact le_antisymm (x.1 _ eq.symm) (y.1 _ eq)

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

variable {t : ℕ} {G : Type} [AddCommGroup G] (P : Path t) (T : Menu G)

def wins (i : Fin T.size) := ∀ j, fuse P (T.q i) = fuse P (T.q j) → T.h i = T.h j →
    T.c i ≤ T.c j ∧ (T.c i = T.c j → i ≤ j)

def retain := univ.filter (wins P T)

def index := (retain P T).orderEmbOfFin rfl

omit [AddCommGroup G] in
theorem best (i : Fin (retain P T).card) : wins P T (index P T i) :=
  (mem_filter.mp ((retain P T).orderEmbOfFin_mem rfl i)).2

def menu : Menu G where
  size := (retain P T).card
  q i := fuse P (T.q (index P T i))
  h i := T.h (index P T i)
  c i := T.c (index P T i)
  valid i := balanced _ (T.valid _)
  distinct := by
    intro i j h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    have x := best P T i _ a b
    have y := best P T j _ a.symm b.symm
    exact (index P T).injective (le_antisymm (x.2 (le_antisymm x.1 y.1))
      (y.2 (le_antisymm y.1 x.1)))

omit [AddCommGroup G] in
theorem choice (i : Fin T.size) :
    ∃ j, (menu P T).q j = fuse P (T.q i) ∧ (menu P T).h j = T.h i ∧
      (menu P T).c j ≤ T.c i := by
  let s := univ.filter fun j ↦ fuse P (T.q j) = fuse P (T.q i) ∧ T.h j = T.h i
  have hi : i ∈ s := by simp [s]
  obtain ⟨j,hj,m⟩ := exists_min_image s T.c ⟨i,hi⟩
  let a := s.filter fun k ↦ T.c k = T.c j
  have pos : a.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := a.min' pos
  obtain ⟨hk,eq⟩ := mem_filter.mp (min'_mem a pos)
  obtain ⟨pq,ph⟩ := (mem_filter.mp hk).2
  have ok : k ∈ retain P T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun l hq hh ↦ ?_⟩
    have hl : l ∈ s := mem_filter.mpr ⟨mem_univ _,hq.symm.trans pq,hh.symm.trans ph⟩
    exact ⟨eq.le.trans (m l hl),fun e ↦ min'_le _ _ (mem_filter.mpr ⟨hl,e.symm.trans eq⟩)⟩
  obtain ⟨l,hl⟩ := ((retain P T).range_orderEmbOfFin rfl).ge ok
  refine ⟨l,?_⟩
  change fuse P (T.q (index P T l)) = _ ∧ T.h (index P T l) = _ ∧ T.c (index P T l) ≤ _
  change index P T l = _ at hl
  rw [hl]
  exact ⟨pq,ph,eq.le.trans (m i hi)⟩

theorem exchange (h : T.Exchange) : (menu P T).Exchange := by
  intro i j
  obtain ⟨d,v,a,w,sq,sh,sc,ok,cost⟩ := h (index P T i) (index P T j)
  refine ⟨d,fun l ↦ fuse P (v l),a,w,?_,sh,sc,fun l ↦ ?_,fun S ↦ ?_⟩
  · rw [← map_sum,sq,map_sub]; rfl
  · have u := (ok l).1
    refine ⟨⟨balanced _ u.1,bound _ u.1 u.2⟩,?_⟩
    have mem : T.q (index P T j) - T.q (index P T i) ∈ W := by
      have g (k) : T.q k 0 + T.q k 1 + T.q k 2 = 0 := T.valid k
      change _ + _ + _ = (0:ℤ)
      simp only [Pi.sub_apply]
      have := g (index P T j)
      have := g (index P T i)
      omega
    have g := conform P u.1 mem (ok l).2
    rw [map_sub] at g
    exact g
  obtain ⟨z,⟨l,q,tag,c⟩,le⟩ := cost S
  obtain ⟨k,qk,hk,ck⟩ := choice P T l
  rw [q,map_add,map_sum] at qk
  exact ⟨_,⟨k,qk,hk.trans tag,rfl⟩,ck.trans (c.le.trans le)⟩

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Fixed finite group pricing of transfer tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

def FixedPrice (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ} {target : Ω → G}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu G}
    {d : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .groupIndex e (target i)) → BitData src (fun i ↦ paths (A i)) →
    BitData src (fun i ↦ menus (T i) e) → BitData src (fun i ↦ .integerVector (d i)) →
    (∀ i, Valid (A i) (T i) r) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)),
      BitData src (fun i ↦ output (T i) (yes i) (x i)) ∧
      ∀ i, answer (A i) (T i) (d i) (target i) (yes i) (x i)

variable {s : ℕ} {G : Type} [AddCommGroup G] (T : Fin s → Menu G)

abbrev Limits := ∀ j, Finset (Fin (T j).size)

def masks (M : Limits T) : Value := .vec s fun j ↦ .mask (M j)

def markAnswer (M : Limits T) (a : G) (yes : Prop) (x : Pick T) :=
  (yes → (∀ j, x j ∈ M j) ∧ mark T x = a) ∧
    ∀ y, (∀ j, y j ∈ M j) → mark T y = a → yes ∧ cost T x ≤ cost T y

def MarkPrice : Prop :=
  ∀ {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    {Ω : Type} {src : Ω → Value} {s : Ω → ℕ} {target : Ω → G}
    {T : ∀ i, Fin (s i) → Menu G} {M : ∀ i, Limits (T i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .groupIndex e (target i)) →
    BitData src (fun i ↦ menus (T i) e) → BitData src (fun i ↦ masks (T i) (M i)) →
    (∀ i j, 0 < (T i j).size) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)),
      BitData src (fun i ↦ output (T i) (yes i) (x i)) ∧
      ∀ i, markAnswer (T i) (M i) (target i) (yes i) (x i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {E : Env Ω}
  {G H : Type} {g h : ℕ} {κ : Type}

theorem groupBranch (e : Fin g ≃ G) {x : Ω → G} {body : G → Ω → Value}
    (key : SP E (fun i ↦ .groupIndex e (x i))) (rows : ∀ a, SP E (body a)) :
    SP E (fun i ↦ body (x i) i) := by
  let := Fintype.ofEquiv _ e
  refine Run.finiteBranch (key := x) (body := body) (fun a ↦ ?_) rows
  exact (key.eq (Run.const E (e.symm a).val)).iff fun _ ↦
    Fin.ext_iff.symm.trans e.symm.injective.eq_iff

theorem groupMap (e : Fin g ≃ G) (d : Fin h ≃ H) (f : G → H) {x : Ω → G}
    (key : SP E (fun i ↦ .groupIndex e (x i))) :
    SP E (fun i ↦ .groupIndex d (f (x i))) :=
  groupBranch e (body := fun a _ ↦ .groupIndex d (f a)) key fun _ ↦ Run.const E _

theorem groupMap₂ (e : Fin g ≃ G) (f : G → G → G) {x y : Ω → G}
    (a : SP E (fun i ↦ .groupIndex e (x i))) (b : SP E (fun i ↦ .groupIndex e (y i))) :
    SP E (fun i ↦ .groupIndex e (f (x i) (y i))) :=
  groupBranch e (body := fun u i ↦ .groupIndex e (f u (y i))) a fun u ↦ groupMap e e (f u) b

theorem finiteProcedure [Fintype κ] [DecidableEq κ] {ok : Ω → Value → Prop} {key : Ω → κ}
    (test : ∀ a, Binary src (fun i ↦ .bit (decide (key i = a))))
    (solve : ∀ a, Procedure (fun i : {u // key u = a} ↦ src i.1) (fun i ↦ ok i.1)) :
    Procedure src ok := by
  suffices go : ∀ S : Finset κ, ∀ {Ξ : Type} (π : Ξ → Ω), (∀ i, key (π i) ∈ S) →
      Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i)) from
    go univ id fun _ ↦ mem_univ _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Ξ π sub
    exact ⟨.divide,0,0,fun i ↦ False.elim (notMem_empty _ (sub i))⟩
  | @insert a S _ ih =>
    intro Ξ π sub
    refine Procedure.branch (C := fun i ↦ key (π i) = a) ((test a).pull π) ?_ ?_
    · exact (solve a).pull fun i : {u : Ξ // key (π u) = a} ↦ ⟨π i.1,i.2⟩
    exact ih (fun i : {u : Ξ // ¬key (π u) = a} ↦ π i.1) fun i ↦ (mem_insert.mp (sub i.1)).resolve_left i.2

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Marks

variable {G : Type} [AddCommGroup G] {s g : ℕ} {T : Fin s → Menu G}

structure Bid (T : Fin s → Menu G) where
  yes : Prop
  x : Pick T

def Bid.data (z : Bid T) := output T z.yes z.x

def past (s k : ℕ) := (univ : Finset (Fin s)).filter fun j ↦ j.val < k

theorem next (j : Fin s) : past s (j.val+1) = insert j (past s j.val) := by
  ext k
  simp [past,Fin.ext_iff]
  omega

theorem fresh (j : Fin s) : j ∉ past s j.val := by simp [past]

def price (T : Fin s → Menu G) (k : ℕ) (x : Pick T) := ∑ j ∈ past s k, (T j).c (x j)

def valid (M : Limits T) (k : ℕ) (a : G) (x : Pick T) :=
  (∀ j ∈ past s k, x j ∈ M j) ∧ (∑ j ∈ past s k, (T j).h (x j)) = a

def correct (M : Limits T) (k : ℕ) (U : G → Bid T) :=
  ∀ a, ((U a).yes → valid M k a (U a).x) ∧
    ∀ y, valid M k a y → (U a).yes ∧ price T k (U a).x ≤ price T k y

def branch (M : Limits T) (U : G → Bid T) (j : Fin s) (a : G) (l : Fin (T j).size) :
    Bid T :=
  let z := U (a - (T j).h l)
  ⟨l ∈ M j ∧ z.yes,Function.update z.x j l⟩

def beats (k : ℕ) (x y : Bid T) :=
  y.yes → x.yes ∧ price T k x.x ≤ price T k y.x

omit [AddCommGroup G] in
theorem winner {n : ℕ} (k : ℕ) (v : Fin n → Bid T) (pos : 0 < n) :
    ∃ j, ∀ l, beats k (v j) (v l) := by
  by_cases h : (univ.filter fun j ↦ (v j).yes).Nonempty
  · obtain ⟨j,hj,best⟩ := exists_min_image _ (fun j ↦ price T k (v j).x) h
    exact ⟨j,fun l hl ↦ ⟨(mem_filter.mp hj).2,best _ (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩⟩
  exact ⟨⟨0,pos⟩,fun l hl ↦ False.elim (h ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩)⟩

variable (M : Limits T) (ne : ∀ j, 0 < (T j).size)

def advance (U : G → Bid T) (j : Fin s) (a : G) :=
  let v := branch M U j a
  v (pick (winner (j.val+1) v (ne j)))

omit [AddCommGroup G] in
theorem price_step (j : Fin s) (y : Pick T) :
    price T (j.val+1) y = (T j).c (y j) + price T j.val y := by
  rw [price,next,sum_insert (fresh _),price]

theorem valid_step (j : Fin s) (a : G) (y : Pick T) :
    valid M (j.val+1) a y ↔ y j ∈ M j ∧ valid M j.val (a - (T j).h (y j)) y := by
  unfold valid
  rw [next,sum_insert (fresh _),forall_mem_insert,and_assoc,eq_sub_iff_add_eq,add_comm]

theorem old (j : Fin s) (x : Pick T) (l : Fin (T j).size) (a : G) :
    (valid M j.val a (Function.update x j l) ↔ valid M j.val a x) ∧
    price T j.val (Function.update x j l) = price T j.val x := by
  have eq (i) (hi : i ∈ past s j.val) : Function.update x j l i = x i :=
    Function.update_of_ne (show i ≠ j by rintro rfl; exact fresh _ hi) _ _
  refine ⟨and_congr (forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [eq i hi]) ?_,
    sum_congr rfl fun i hi ↦ by rw [eq i hi]⟩
  exact iff_of_eq (congrArg (· = a) (sum_congr rfl fun i hi ↦ congrArg (T i).h (eq i hi)))

theorem advance_ok {U : G → Bid T} (j : Fin s) (ok : correct M j.val U) :
    correct M (j.val+1) (advance M ne U j) := by
  intro a
  let v := branch M U j a
  let idx := pick (winner (j.val+1) v (ne j))
  change ((v idx).yes → valid M (j.val+1) a (v idx).x) ∧ _
  constructor
  · intro yes
    rw [valid_step]
    simp only [v,branch,Function.update_self]
    exact ⟨yes.1,(old M _ _ _ _).1.mpr ((ok _).1 yes.2)⟩
  intro y hy
  obtain ⟨allowed,before⟩ := (valid_step M _ _ _).mp hy
  obtain ⟨yes,le⟩ := (ok _).2 _ before
  obtain ⟨win,best⟩ := pick_spec (winner (j.val+1) v (ne j)) (y j) ⟨allowed,yes⟩
  refine ⟨win,best.trans ?_⟩
  rw [price_step,price_step]
  simp only [v,branch,Function.update_self]
  rw [(old M _ _ _ a).2]
  exact add_le_add_right le _

def scan : ℕ → G → Bid T
  | 0 => fun a ↦ ⟨0 = a, fun j ↦ ⟨0,ne j⟩⟩
  | k+1 => if h : k < s then advance M ne (scan k) ⟨k,h⟩ else scan k

theorem scan_ok {k : ℕ} (le : k ≤ s) : correct M k (scan M ne k) := by
  induction k with
  | zero => simp [correct,scan,valid,past,price]
  | succ k ih =>
    rw [scan,dite_eq_left (show k < s from le)]
    exact advance_ok M ne ⟨k,le⟩ (ih (by omega))

theorem result (target : G) :
    markAnswer T M target (scan M ne s target).yes (scan M ne s target).x := by
  have full : past s s = univ := by ext i; simp [past]
  simpa [valid,markAnswer,price,mark,cost,full] using scan_ok M ne le_rfl target

end Marks

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Marks

variable {G : Type} [AddCommGroup G] {g : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {E : Env Ω} {s n k : Ω → ℕ} {T : ∀ i, Fin (s i) → Menu G}
  {M : ∀ i, Limits (T i)} {x y : ∀ i, Bid (T i)}
  {j : ∀ i, Fin (s i)} {U : ∀ i, G → Bid (T i)}

section
omit [AddCommGroup G]

theorem priceCode (menu : SP E (fun i ↦ menus (T i) e))
    (arg : SP E (fun i ↦ .idx (k i))) (bid : SP E (fun i ↦ (x i).data)) :
    SP E (fun i ↦ .rat (price (T i) (k i) (x i).x)) := by
  simp only [price,past,sum_filter,Int.cast_sum,Int.cast_ite,Int.cast_zero]
  refine menu.len.sumQ fun D l row ↦ ?_
  have left := (menu.pull l).get (i := fun i ↦ i.2) row
  have key := (bid.snd.pull l).get (i := fun i ↦ i.2) row
  have val := (left.get (i := fun i ↦ (x i.1).x i.2) key).snd.snd
  exact (row.lt (arg.pull l)).iteQ val (Run.zeroQ D)

theorem beatsCode (menu : SP E (fun i ↦ menus (T i) e))
    (arg : SP E (fun i ↦ .idx (k i))) (l : SP E (fun i ↦ (x i).data))
    (r : SP E (fun i ↦ (y i).data)) :
    SP E (fun i ↦ .bit (decide (beats (k i) (x i) (y i)))) := by
  have le := (priceCode menu arg l).leQ (priceCode menu arg r)
  exact (r.fst.imp (l.fst.conj le)).iff fun _ ↦ by simp only [beats,Int.cast_le]

theorem winnerCode {v : ∀ i, Fin (n i) → Bid (T i)}
    (menu : SP E (fun i ↦ menus (T i) e)) (arg : SP E (fun i ↦ .idx (k i)))
    (bids : SP E (fun i ↦ .vec (n i) fun j ↦ (v i j).data)) (pos : ∀ i, 0 < n i) :
    SP E (fun i ↦ (v i (pick (winner (k i) (v i) (pos i)))).data) := by
  have idx := bids.len.selectIndex (R := fun i j ↦ ∀ l, beats (k i) (v i j) (v i l))
    (fun i ↦ winner (k i) (v i) (pos i)) ?_
  · exact bids.get idx
  intro _ h j
  have entry := (bids.pull h).get (i := fun i ↦ i.2) j
  refine (bids.len.pull h).all (R := fun i l ↦ beats (k i.1) (v i.1 i.2) (v i.1 l))
    fun _ r l ↦ ?_
  exact beatsCode (menu.pull (r.trans h)) (arg.pull (r.trans h)) (entry.pull r)
    ((bids.pull (r.trans h)).get (i := fun i ↦ i.2) l)

end

def state {s : ℕ} {T : Fin s → Menu G} (e : Fin g ≃ G) (U : G → Bid T) :=
  Value.vec g fun i ↦ (U (e i)).data

omit [AddCommGroup G] in
theorem lookup {a : Ω → G} (data : SP E (fun i ↦ state e (U i)))
    (key : SP E (fun i ↦ .groupIndex e (a i))) :
    SP E (fun i ↦ (U i (a i)).data) :=
  (data.get (i := fun i ↦ e.symm (a i)) key).congr fun i ↦ by simp

theorem advanceCode (ne : ∀ i j, 0 < (T i j).size)
    (menu : SP E (fun i ↦ menus (T i) e)) (mask : SP E (fun i ↦ masks (T i) (M i)))
    (arg : SP E (fun i ↦ .idx (j i).val)) (bids : SP E (fun i ↦ state e (U i))) :
    SP E (fun i ↦ state e (advance (M i) (ne i) (U i) (j i))) := by
  refine Run.fixedVector fun a ↦ ?_
  have row := menu.get (i := j) arg
  have yes := mask.get (i := j) arg
  let v (i : Ω) := branch (M i) (U i) (j i) (e a)
  refine winnerCode (v := v) menu (arg.add (Run.const E 1)) ?_ (fun i ↦ ne i (j i))
  refine row.len.vec fun D l t ↦ ?_
  have skip := (row.pull l).get (i := fun i ↦ i.2) t
  have key := groupMap e e (fun b ↦ e a - b) skip.snd.fst
  have old := lookup (bids.pull l) key
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact ((yes.pull l).mem (i := fun i ↦ i.2) t |>.conj old.fst).iff fun _ ↦ Iff.rfl
  refine old.snd.len.vec fun F h col ↦ ?_
  have prev := (old.snd.pull h).get (i := fun i ↦ i.2) col
  refine ((col.eqFin (arg.pull (h.trans l))).ite (t.pull h) prev).congr fun i ↦ ?_
  dsimp [v,branch]
  split
  · next he =>
      obtain ⟨i,c⟩ := i
      dsimp only at he ⊢
      subst c
      rw [Function.update_self]
  next he => rw [Function.update_of_ne he]

end Marks

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Fixed

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g n s r : ℕ} (a : Fin g ≃ G) (b : Fin g ≃ H)

def sums (x y : Fin g) : Fin g := a.symm (a x + a y)

def transfer (h : sums a = sums b) : G ≃+ H where
  toEquiv := a.symm.trans b
  map_add' x y := by
    change b (a.symm (x+y)) = b (a.symm x) + b (a.symm y)
    have eq := congrFun (congrFun h (a.symm x)) (a.symm y)
    simpa [sums] using congrArg b eq

variable {a b}
theorem index (h : sums a = sums b) (x : G) :
    Value.groupIndex b (transfer a b h x) = Value.groupIndex a x := by
  simp [Value.groupIndex,transfer]

def replace (e : G ≃+ H) (T : Menu G) : Menu H where
  size := T.size
  q := T.q
  h := e ∘ T.h
  c := T.c
  valid := T.valid
  distinct := by
    intro i j h
    obtain ⟨left,right⟩ := Prod.mk.inj h
    exact T.distinct (Prod.ext left (e.injective right))

theorem encoded (h : sums a = sums b) (T : Fin s → Menu G) :
    menus (replace (transfer a b h) ∘ T) b = menus T a := by
  simp only [menus,Menu.input,Function.comp_apply,replace,index h]

theorem exchanged (e : G ≃+ H) (T : Menu G) (hex : T.Exchange) :
    (replace e T).Exchange := by
  intro i j
  obtain ⟨d,v,a,w,hq,ha,hw,units,all⟩ := hex i j
  refine ⟨d,v,e ∘ a,w,hq,?_,hw,units,?_⟩
  · change (∑ l, e (a l)) = e (T.h j) - e (T.h i)
    simpa [map_sum] using congrArg e ha
  intro S
  obtain ⟨z,⟨k,kq,kh,kc⟩,le⟩ := all S
  refine ⟨z,⟨k,kq,?_,kc⟩,le⟩
  change e (T.h k) = e (T.h i) + ∑ l ∈ S, e (a l)
  simpa [map_sum] using congrArg e kh

variable {A : Fin s → Path n} {T : Fin s → Menu G}
theorem valid (e : G ≃+ H) (ok : Valid A T r) : Valid A (replace e ∘ T) r :=
  ⟨ok.nonempty,fun j ↦ exchanged _ _ (ok.exchange j),ok.separate,ok.missing,ok.packed⟩

theorem read (e : G ≃+ H) (x : Pick T) :
    mark (replace e ∘ T) x = e (mark T x) := by simp [mark,replace,map_sum]

theorem restore (e : G ≃+ H) {d : Fin n → ℤ} {target : G} {yes : Prop} {x : Pick T}
    (ok : answer A (replace e ∘ T) d (e target) yes x) : answer A T d target yes x := by
  constructor
  · intro proof
    exact ⟨(ok.1 proof).1, e.injective ((read e x).symm.trans (ok.1 proof).2)⟩
  exact fun y hy h ↦ ok.2 y hy ((read e y).trans (congrArg e h))

end Fixed

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Marks

variable {G : Type} [AddCommGroup G] {g : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {E : Env Ω} {s n k : Ω → ℕ} {T : ∀ i, Fin (s i) → Menu G}
  {M : ∀ i, Limits (T i)} {x y : ∀ i, Bid (T i)}
  {j : ∀ i, Fin (s i)} {U : ∀ i, G → Bid (T i)}

omit [AddCommGroup G] in
theorem stateWords {s : ℕ} {T : Fin s → Menu G} (e : Fin g ≃ G) (U : G → Bid T) :
    (state e U).words ≤ g*((menus T e).words + 2) + g + 1 := by
  unfold state
  rw [Value.words]
  gcongr
  apply le_trans (b := ∑ _ : Fin g, ((menus T e).words + 2))
  · apply sum_le_sum
    intro a _
    have le : (∑ j, (((U (e a)).x j).val + 1)) ≤ ∑ j, ((T j).input e).words := by
      refine sum_le_sum fun j _ ↦ le_trans (Nat.succ_le_of_lt ((U (e a)).x j).isLt) ?_
      rw [Menu.input,Value.words]
      omega
    simp only [Bid.data,output,menus,Value.words]
    omega
  simp

theorem scanCode (ne : ∀ i j, 0 < (T i j).size)
    (menu : SP E (fun i ↦ menus (T i) e)) (mask : SP E (fun i ↦ masks (T i) (M i))) :
    SP E (fun i ↦ state e (scan (M i) (ne i) (s i))) := by
  have store : Storage E s (fun i k ↦ state e (scan (M i) (ne i) k)) (fun _ _ _ ↦ True) := by
    constructor
    · have time : Time E.N (fun i ↦ g*((menus (T i) e).words + 2) + g + 1) :=
        (((Small.const g).mul (menu.words.add (.const 2))).add (.const g)).add (.const 1)
      exact (time.pull Sigma.fst).mono fun _ ↦ stateWords _ _
    refine (Small.const 0).mono fun i ↦ ?_
    simp [state,Bid.data,output,Value.width]
  have init : SP E (fun i ↦ state e (scan (M i) (ne i) 0)) := by
    refine Run.fixedVector fun a ↦ ?_
    have zero := menu.len.vec (x := fun _ _ ↦ .idx 0) fun D _ _ ↦ Run.zero D
    have bit : SP E (fun _ ↦ .bit (decide ((0 : G) = e a))) := by
      cases decide ((0 : G) = e a)
      · exact Run.no E
      exact Run.yes E
    exact (bit.both zero).congr fun i ↦ by
      simp only [Bid.data,scan,output]
      congr 2
  refine menu.len.fold init store fun D l j curr ↦ ?_
  have step := advanceCode (T := fun i : Steps s ↦ T i.1) (U := fun i ↦ scan (M i.1) (ne i.1) i.2.val)
    (j := fun i ↦ i.2) (M := fun i ↦ M i.1) (fun i ↦ ne i.1) (menu.pull l) (mask.pull l) j curr
  exact step.congr fun i ↦ by rw [scan,dite_eq_left i.2.isLt]

end Marks

theorem markPrice : MarkPrice := by
  intro G _ g e Ω src s target T M seed rhs menu mask ne
  let z (i : Ω) := Marks.scan (M i) (ne i) (s i) (target i)
  refine ⟨fun i ↦ (z i).yes,fun i ↦ (z i).x,bitData_iff.mpr ?_,
    fun i ↦ Marks.result (M i) (ne i) (target i)⟩
  refine Binary.map (bitData_iff.mp seed) ((bitData_iff.mp rhs).pair
    ((bitData_iff.mp menu).pair (bitData_iff.mp mask))) fun _ arg ↦ ?_
  exact Marks.lookup (Marks.scanCode ne arg.snd.fst arg.snd.snd) arg.fst

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Fixed

variable {Ω : Type} {src : Ω → Value} {g r : ℕ} {s n : Ω → ℕ}
    {G : Ω → Type} [∀ i, AddCommGroup (G i)]
    {e : ∀ i, Fin g ≃ G i} {target : ∀ i, G i}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu (G i)}
    {d : ∀ i, Fin (n i) → ℤ}

def good {n s : ℕ} {G : Type} [AddCommGroup G] (A : Fin s → Path n) (T : Fin s → Menu G)
    (d : Fin n → ℤ) (target : G) (v : Value) :=
  ∃ yes x, output T yes x = v ∧ answer A T d target yes x

abbrev All := ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G), FixedPrice r e

theorem commonTable (solve : All)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (rhs : Binary src (fun i ↦ .groupIndex (e i) (target i)))
    (path : Binary src (fun i ↦ paths (A i)))
    (menu : Binary src (fun i ↦ menus (T i) (e i)))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r)
    (same : ∀ i j, sums (e i) = sums (e j)) :
    Procedure src (fun i ↦ good (A i) (T i) (d i) (target i)) := by
  cases isEmpty_or_nonempty Ω with
  | inl h => exact ⟨.divide,0,0,fun i ↦ (h.false i).elim⟩
  | inr h =>
    obtain ⟨j⟩ := h
    let iso i := transfer (e i) (e j) (same i j)
    have arg : Binary src (fun i ↦ menus (replace (iso i) ∘ T i) (e j)) :=
      menu.congr fun i ↦ (encoded (same i j) (T i)).symm
    have key : Binary src (fun i ↦ .groupIndex (e j) (iso i (target i))) :=
      rhs.congr fun i ↦ (index (same i j) (target i)).symm
    obtain ⟨yes,x,res,spec⟩ := solve r (e j) (A := A) (T := fun i ↦ replace (iso i) ∘ T i)
      (target := fun i ↦ iso i (target i)) (d := d) (bitData_iff.mpr seed)
      (bitData_iff.mpr key) (bitData_iff.mpr path) (bitData_iff.mpr arg)
      (bitData_iff.mpr dem) (fun i ↦ valid (iso i) (ok i))
    exact (bitData_iff.mp res).result fun i ↦
      ⟨yes i,x i,rfl,restore (T := T i) (iso i) (spec i)⟩

theorem commonSize (solve : All)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (table : Binary src (fun i ↦ .fixedTable (e i)))
    (rhs : Binary src (fun i ↦ .groupIndex (e i) (target i)))
    (path : Binary src (fun i ↦ paths (A i)))
    (menu : Binary src (fun i ↦ menus (T i) (e i)))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r) :
    Procedure src (fun i ↦ good (A i) (T i) (d i) (target i)) := by
  refine finiteProcedure (key := fun i ↦ sums (e i)) (fun u ↦ ?_) (fun u ↦ ?_)
  · refine Binary.map seed table fun D h ↦ ?_
    refine (Run.fixedAll (P := fun i j ↦ ∀ k, sums (e i) j k = u j k) fun j ↦
      Run.fixedAll fun k ↦ ?_).iff fun i ↦ by simp only [funext_iff]
    have row := h.get (i := fun _ ↦ j) (Run.const D j.val)
    exact ((row.get (i := fun _ ↦ k) (Run.const D k.val)).eq (Run.const D (u j k).val)).iff
      fun _ ↦ Fin.ext_iff.symm
  let R := {i // sums (e i) = u}
  exact commonTable (G := fun i : R ↦ G i.1) (e := fun i ↦ e i.1)
    (A := fun i ↦ A i.1) (T := fun i ↦ T i.1) (target := fun i ↦ target i.1)
    (d := fun i ↦ d i.1) solve (seed.pull Subtype.val) (rhs.pull Subtype.val)
    (path.pull Subtype.val) (menu.pull Subtype.val) (dem.pull Subtype.val)
    (fun i ↦ ok i.1) (fun i j ↦ i.2.trans j.2.symm)

theorem reindex {G : Type} [AddCommGroup G] {g m s : ℕ} (e : Fin m ≃ G) (eq : g = m)
    (T : Fin s → Menu G) (x : G) :
    let e' := (finCongr eq).trans e
    Value.fixedTable e = Value.fixedTable e' ∧
    Value.groupIndex e x = Value.groupIndex e' x ∧ menus T e = menus T e' := by
  subst g
  exact ⟨rfl,rfl,rfl⟩

end Fixed

theorem fromFixed :
    (∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G), FixedPrice r e) →
      TablePricing := by
  intro solve r g Ω src n s p L A T d seed lab path menu dem ord ok
  have data := bitData_iff.mp lab
  have hs := bitData_iff.mp seed
  have price : Procedure src (fun i ↦ Fixed.good (A i) (T i) (d i) (L i).r) := by
    let order (i : Ω) : Fin (g+1) := ⟨(L i).m,Nat.lt_succ_of_le (ord i)⟩
    refine finiteProcedure (key := order) (fun a ↦ ?_) (fun a ↦ ?_)
    · refine Binary.map hs data.fst fun E h ↦ ?_
      exact (h.len.eq (Run.const E a.val)).iff fun i ↦ ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
    let R := {i // order i = a}
    have eq (i : R) : a.val = (L i.1).m := congrArg Fin.val i.2.symm
    let e (i : R) := (finCongr (eq i)).trans (L i.1).e
    have cast (i : R) := Fixed.reindex (L i.1).e (eq i) (T i.1) (L i.1).r
    exact Fixed.commonSize (G := fun i : R ↦ (L i.1).G) (e := e)
      (A := fun i ↦ A i.1) (T := fun i ↦ T i.1) (target := fun i ↦ (L i.1).r)
      (d := fun i ↦ d i.1) solve (hs.pull Subtype.val)
      ((data.fst.pull Subtype.val).congr fun i ↦ (cast i).1)
      ((data.snd.snd.pull Subtype.val).congr fun i ↦ (cast i).2.1)
      ((bitData_iff.mp path).pull Subtype.val)
      (((bitData_iff.mp menu).pull Subtype.val).congr fun i ↦ (cast i).2.2)
      ((bitData_iff.mp dem).pull Subtype.val) (fun i ↦ ok i.1)
  obtain ⟨v,code,hv⟩ := Procedure.iff_binary.mp price
  choose yes x h using hv
  exact ⟨yes,x,bitData_iff.mpr (code.congr fun i ↦ (h i).1.symm),fun i ↦ (h i).2⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Uncolored optimization and scalar prices for signed tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    (A : Fin s → Path n) (T : Fin s → Menu G)

def touches (x y : Pick T) (S : Finset (Fin n)) (i : Fin s) :=
  ∃ k v a, A i k = some (v,a) ∧ v ∈ S ∧ (T i).q (y i) k ≠ (T i).q (x i) k

def splitTables (x y : Pick T) (S : Finset (Fin n)) :=
  univ.filter fun i ↦ touches A T x y S i ∧ touches A T x y Sᶜ i

structure Quote (n s : ℕ) where
  scale : ℤ
  price : Fin n → ℤ
  R : ℤ
  loss : Fin s → ℤ
  count : ℕ
  active : Fin count → Prop
  shore : Fin count → Finset (Fin n)

def Quote.encode (q : Quote n s) : Value :=
  .pair (.pair (.rat q.scale) (.integerVector q.price))
    (.pair (.pair (.rat q.R) (.integerVector q.loss))
      (.vec q.count fun i ↦ .pair (.bit (decide (q.active i))) (.mask (q.shore i))))

structure Quoted (d : Fin n → ℤ) (x : Pick T) (q : Quote n s) : Prop where
  feasible : total A T x = d
  best : ∀ y, total A T y = d → cost T x ≤ cost T y
  pos : 0 < q.scale
  nonneg : ∀ i, 0 ≤ q.loss i
  budget : ∑ i, q.loss i = q.R
  bound : ∀ i j, -q.loss i ≤ q.scale * ((T i).c j - (T i).c (x i)) -
    q.price ⬝ᵥ emit (A i) ((T i).q j - (T i).q (x i))
  hard : ∀ i, q.active i → ¬balance A (q.shore i) ∧ ¬balance A (q.shore i)ᶜ
  cover : ∀ y, total A T y = d → q.scale * (cost T y - cost T x) < 2*q.R →
    ∃ i, q.active i ∧ (splitTables A T x y (q.shore i)).card ≤ 2

def FlowGlue : Prop :=
  ∀ r g : ℕ, ∀ {Ω : Type} {src : Ω → Value} {n s p : Ω → ℕ} {L : ∀ i, Labelling.{0} (p i)}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {d : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ paths (A i)) →
    BitData src (fun i ↦ menus (T i) (L i).e) →
    BitData src (fun i ↦ .integerVector (d i)) →
    (∀ i, (L i).m ≤ g) → (∀ i, Valid (A i) (T i) r) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)) (q : ∀ i, Quote (n i) (s i)),
      BitData src (fun i ↦ .pair (output (T i) (yes i) (x i)) (q i).encode) ∧
      ∀ i, (yes i → Quoted (A i) (T i) (d i) (x i) (q i)) ∧
        (∀ y, total (A i) (T i) y = d i → yes i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Breaking uncolored ties between different total key assignments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

def travel (u v : Triple) := ∑ k, |v k - u k|

def spread (T : Fin s → Menu G) (x : Pick T) :=
  ∑ i, ∑ j, travel ((T i).q (x i)) ((T i).q j)

def recost (M : Menu G) (p : Triple) (b : ℤ) : Menu G :=
  { M with c := fun j ↦ b * M.c j + travel p (M.q j) }

def tilted (T : Fin s → Menu G) (x : Pick T) :=
  fun i ↦ recost (T i) ((T i).q (x i)) (spread T x + 1)

def Separated (A : Fin s → Path n) (T : Fin s → Menu G) (d : Fin n → ℤ) (x : Pick T) :=
  ∀ y, total A T y = d → cost T y ≤ cost T x → ∀ i,
    (T i).q (y i) = (T i).q (x i) ∧ (T i).c (y i) = (T i).c (x i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # The absolute distance has increasing marginal cost along conformal steps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

variable {D : Type} {v : D → Triple}

theorem same_sign {d : Triple} (h : ∀ l, Polyhedra.ConformalTo (v l) d) (k : Fin 3) :
    (∀ l, 0 ≤ v l k) ∨ (∀ l, v l k ≤ 0) := by
  rcases le_total 0 (d k) with le|le
  · left
    intro l
    obtain ⟨z,m⟩ := h l k
    rcases le.eq_or_lt with t|t
    · exact (z t.symm).ge
    rcases mul_nonneg_iff.mp m with p|p <;> omega
  right
  intro l
  obtain ⟨z,m⟩ := h l k
  rcases le.eq_or_lt with t|t
  · exact (z t).le
  rcases mul_nonneg_iff.mp m with p|p <;> omega

theorem grows {u t : Triple} {l : D} {S U : Finset D} (sub : S ⊆ U)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) :
    travel u (t + ∑ i ∈ S, v i + v l) - travel u (t + ∑ i ∈ S, v i) ≤
    travel u (t + ∑ i ∈ U, v i + v l) - travel u (t + ∑ i ∈ U, v i) := by
  unfold travel
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  simp only [Pi.add_apply,Finset.sum_apply,abs_eq_max_neg]
  rcases same k with s|s
  · have mono := sum_le_sum_of_subset_of_nonneg sub (f := fun i ↦ v i k) fun i _ _ ↦ s i
    have := s l
    omega
  have mono := sum_le_sum_of_subset_of_nonpos sub (f := fun i ↦ v i k) fun i _ _ ↦ s i
  have := s l
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Splitting the key penalty among the steps of an exchange -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

theorem increments {D : Type} {v : D → Triple} (u t : Triple)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) (U : Finset D) :
    ∃ w : D → ℤ, travel u (t + ∑ i ∈ U, v i) = travel u t + ∑ i ∈ U, w i ∧
      ∀ S ⊆ U, travel u (t + ∑ i ∈ S, v i) ≤ travel u t + ∑ i ∈ S, w i := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun S e ↦ by simp [Finset.subset_empty.mp e]⟩
  | @insert l U hl ih =>
    obtain ⟨w,eq,base⟩ := ih
    let δ := travel u (t + ∑ i ∈ U, v i + v l) - travel u (t + ∑ i ∈ U, v i)
    let w' := fun i ↦ if i = l then δ else w i
    have sub {S} (h : S ⊆ U) : ∑ i ∈ S, w' i = ∑ i ∈ S, w i :=
      sum_congr rfl fun i hi ↦ ite_eq_right (show i ≠ l by rintro rfl; exact hl (h hi))
    refine ⟨w',?_,?_⟩
    · rw [sum_insert hl,sum_insert hl,sub (Subset.refl _),add_comm (v l),← add_assoc]
      rw [show w' l = δ by simp [w']]
      unfold δ
      omega
    intro S hS
    by_cases a : l ∈ S
    · have subS : S.erase l ⊆ U := fun i hi ↦
        (mem_insert.mp (hS (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have g := grows (v := v) (u := u) (t := t) (l := l) subS same
      have f := base _ subS
      rw [← add_sum_erase _ v a,← add_sum_erase _ w' a,sub subS,
        add_comm (v l),← add_assoc,show w' l = δ by simp [w']]
      unfold δ
      omega
    have hs : S ⊆ U := fun i hi ↦ (mem_insert.mp (hS hi)).resolve_left
      (fun eq ↦ a (eq ▸ hi))
    rw [sub hs]
    exact base S hs

theorem tiltExchange :
    ∀ {G : Type} [AddCommGroup G] (M : Menu G) (p : Triple) (b : ℤ), M.Exchange →
      0 ≤ b → (recost M p b).Exchange := by
  intro G _ M p b ex nn i j
  obtain ⟨d,v,a,w,q,h,c,good,sub⟩ := ex i j
  obtain ⟨z,tot,bound⟩ := increments p (M.q i) (same_sign (fun l ↦ (good l).2)) univ
  rw [q,add_sub_cancel] at tot
  refine ⟨d,v,a,fun l ↦ b*w l + z l,q,h,?_,good,fun S ↦ ?_⟩
  · rw [sum_add_distrib,← Finset.mul_sum,c]
    simp only [recost,tot]
    ring
  obtain ⟨t,⟨j,hq,ha,hc⟩,le⟩ := sub S
  refine ⟨_,⟨j,hq,ha,rfl⟩,?_⟩
  rw [sum_add_distrib,← Finset.mul_sum]
  simp only [recost,hq,hc]
  linarith [mul_le_mul_of_nonneg_left le nn,bound S (subset_univ S)]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # An integral scale preserving every strict total comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type}
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

theorem Quoted.le (h : Quoted A T d x q) (i : Fin s) (j : Fin (T i).size)
    (eq : (T i).q j = (T i).q (x i)) : (T i).c (x i) ≤ (T i).c j := by
  let y : Pick T := Function.update x i j
  have bal : total A T y = d := by
    rw [← h.feasible]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases e : k = i
    · subst k
      simp [y,eq]
    simp [y,e]
  have best := h.best y bal
  unfold cost at best
  have rr : ∑ k ∈ univ.erase i, (T k).c (y k) = ∑ k ∈ univ.erase i, (T k).c (x k) :=
    sum_congr rfl fun k hk ↦ by simp [y,(mem_erase.mp hk).1]
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun k ↦ (T k).c (y k)) (mem_univ i),rr,add_le_add_iff_right] at best
  simpa [y] using best

theorem travel_nonneg (u v : Triple) : 0 ≤ travel u v :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem travel_eq {u v : Triple} (h : travel u v = 0) : v = u := by
  funext k
  have bd := single_le_sum (f := fun k ↦ |v k - u k|) (fun _ _ ↦ abs_nonneg _) (mem_univ k)
  exact sub_eq_zero.mp (abs_eq_zero.mp ((bd.trans_eq h).antisymm (abs_nonneg _)))

theorem spread_nn (T : Fin s → Menu G) (x : Pick T) : 0 ≤ spread T x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ travel_nonneg _ _

def distance (T : Fin s → Menu G) (x y : Pick T) :=
  ∑ i, travel ((T i).q (x i)) ((T i).q (y i))

theorem distance_bounds (T : Fin s → Menu G) (x y : Pick T) :
    0 ≤ distance T x y ∧ distance T x y ≤ spread T x :=
  ⟨sum_nonneg fun _ _ ↦ travel_nonneg _ _,
    sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ travel ((T i).q (x i)) ((T i).q j))
      (fun _ _ ↦ travel_nonneg _ _) (mem_univ (y i))⟩

theorem tilt_cost (T : Fin s → Menu G) (x y : Pick T) :
    cost (tilted T x) y = (spread T x + 1) * cost T y + distance T x y := by
  simp [tilted,recost,cost,distance,sum_add_distrib,mul_sum]

theorem order_cost (T : Fin s → Menu G) (x y z : Pick T)
    (le : cost (tilted T x) y ≤ cost (tilted T x) z) : cost T y ≤ cost T z := by
  by_contra! gt
  have p := spread_nn T x
  have m := mul_le_mul_of_nonneg_left (show cost T z + 1 ≤ cost T y by omega)
    (show 0 ≤ spread T x + 1 by omega)
  rw [tilt_cost,tilt_cost] at le
  linarith [(distance_bounds T x y).1,(distance_bounds T x z).2]

theorem aligned {z : Pick T} (h : Quoted A T d x q) (hz : total A T z = d)
    (le : cost (tilted T x) z ≤ cost (tilted T x) x) (i : Fin s) :
    (T i).q (z i) = (T i).q (x i) := by
  have m := mul_le_mul_of_nonneg_left (h.best z hz)
    (show 0 ≤ spread T x + 1 by have := spread_nn T x; omega)
  rw [tilt_cost,tilt_cost,show distance T x x = 0 by simp [distance,travel]] at le
  have zero : distance T x z ≤ 0 := by omega
  have lo := single_le_sum (f := fun i ↦ travel ((T i).q (x i)) ((T i).q (z i)))
    (fun _ _ ↦ travel_nonneg _ _) (mem_univ i)
  exact travel_eq ((lo.trans zero).antisymm (travel_nonneg _ _))

theorem tiltSeparates :
    ∀ {n s : ℕ} {G : Type} [AddCommGroup G] (A : Fin s → Path n)
      (T : Fin s → Menu G) (d : Fin n → ℤ) (x z : Pick T) (u q : Quote n s),
      Quoted A T d x u → Quoted A (tilted T x) d z q →
      Separated A (tilted T x) d z ∧
      (∀ a yes y, answer A (tilted T x) d a yes y → answer A T d a yes y) := by
  intro n s G _ A T d x z u q hu hq
  constructor
  · intro y h le
    have best := hq.best x hu.feasible
    have eq (i) : (T i).q (y i) = (T i).q (z i) :=
      (aligned hu h (le.trans best) i).trans (aligned hu hq.feasible best i).symm
    have weak (i) : ((tilted T x) i).c (z i) ≤ ((tilted T x) i).c (y i) :=
      hq.le i _ (eq i)
    refine fun i ↦ ⟨eq i,le_antisymm (le_of_not_gt fun gt ↦ le.not_gt ?_) (weak i)⟩
    exact sum_lt_sum (fun j _ ↦ weak j) ⟨i,mem_univ i,gt⟩
  rintro a yes y ⟨feas,best⟩
  refine ⟨feas,fun w hw hm ↦ ?_⟩
  obtain ⟨yes,le⟩ := best w hw hm
  exact ⟨yes,order_cost T x y w le⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Positive-gap instances after fixing an uncolored optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

structure Instance (G : Type) where
  n : ℕ
  s : ℕ
  A : Fin s → Path n
  T : Fin s → Menu G
  x : Pick T
  q : Quote n s
  a : G

namespace Instance

variable (J : Instance G)

abbrev Word := Pick J.T

def keys (y : J.Word) : Value := .vec J.s fun i ↦ .idx (y i).val

def input (e : Fin g ≃ G) : Value :=
  .pair (.pair (paths J.A) (menus J.T e))
    (.pair (J.keys J.x) (.pair J.q.encode (.groupIndex e J.a)))

def move (i : Fin J.s) (j : Fin (J.T i).size) :=
  (J.T i).q j - (J.T i).q (J.x i)

def contrib (i : Fin J.s) (j : Fin (J.T i).size) := emit (J.A i) (J.move i j)

def weight (i : Fin J.s) (j : Fin (J.T i).size) :=
  J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) -
    J.q.price ⬝ᵥ J.contrib i j + 2 * J.q.loss i

def excess (y : J.Word) := J.q.scale * (cost J.T y - cost J.T J.x)

def home (i : Fin J.s) := univ.filter fun j ↦
  (J.T i).q j = (J.T i).q (J.x i) ∧ (J.T i).c j = (J.T i).c (J.x i)

def shift (i : Fin J.s) (j : Fin (J.T i).size) := (J.T i).h j - (J.T i).h (J.x i)

def feasible (y : J.Word) := total J.A J.T y = total J.A J.T J.x ∧ mark J.T y = J.a

def optimal (y : J.Word) := J.feasible y ∧ ∀ z, J.feasible z → cost J.T y ≤ cost J.T z

structure Ready (r : ℕ) : Prop where
  valid : Valid J.A J.T r
  quoted : Quoted J.A J.T (total J.A J.T J.x) J.x J.q
  gap : ∀ y, J.feasible y → 0 < J.excess y

end Instance

def GapPrice (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → (∀ i, (J i).Ready r) →
    ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
      BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
      ∀ i, answer (J i).A (J i).T (total (J i).A (J i).T (J i).x) (J i).a (yes i) (y i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

def Sparse : Prop :=
  ∀ (b : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    {Ω : Type} {src : Ω → Value} {J : Ω → Instance G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) →
    ∃ (m : Ω → ℕ) (w : ∀ i, Fin (m i) → (J i).Word),
      BitData src (fun i ↦ .vec (m i) fun j ↦ (J i).keys (w i j)) ∧
      ∀ i (y : (J i).Word), (univ.filter fun j ↦ y j ≠ (J i).x j).card ≤ b → ∃ j, w i j = y

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Few

open Graphic.Grid

variable {G : Type} {g m b : ℕ} (J : Instance G)

def width := (∑ i, (J.T i).size) + 1

def add (w : Fin m → J.Word) (a : Fin (m*(J.s+1)*width J)) : J.Word :=
  fun i ↦ if h : i.val = (col (row a)).val ∧ (col a).val < (J.T i).size then
    ⟨(col a).val,h.2⟩ else w (row (row a)) i

def diff (y : J.Word) := univ.filter fun i ↦ y i ≠ J.x i

theorem cover {w : Fin m → J.Word} (hw : ∀ y, (diff J y).card ≤ b → ∃ i, w i = y)
    (y : J.Word) (small : (diff J y).card ≤ b+1) : ∃ i, add J w i = y := by
  by_cases le : (diff J y).card ≤ b
  · obtain ⟨i,h⟩ := hw y le
    refine ⟨Graphic.Grid.pack (Graphic.Grid.pack i (Fin.last J.s)) ⟨0,Nat.succ_pos _⟩,?_⟩
    funext j
    simp [add,ne_of_lt j.isLt,h]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (diff J y).card by omega)
  let z := Function.update y k (J.x k)
  have ss : diff J z ⊆ (diff J y).erase k := by
    intro i hi
    have ne : i ≠ k := by rintro rfl; simp [diff,z] at hi
    exact mem_erase.mpr ⟨ne,by simpa [diff,z,ne] using hi⟩
  obtain ⟨i,h⟩ := hw z ((card_le_card ss).trans (by rw [card_erase_of_mem hk];omega))
  have size : (y k).val < width J := (y k).isLt.trans_le ((single_le_sum
    (f := fun j ↦ (J.T j).size) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans (Nat.le_succ _))
  refine ⟨Graphic.Grid.pack (Graphic.Grid.pack i k.castSucc) ⟨_,size⟩,?_⟩
  funext j
  by_cases eq : j = k
  · subst j; simp [add]
  simp [add,show j.val ≠ k.val from fun h ↦ eq (Fin.ext h),h,z,eq]

theorem addCode {Ω : Type} {s : Ω → ℕ} {D : Ω → Instance G} {E : Env Ω}
    {e : Fin g ≃ G} {w : ∀ i, Fin (s i) → (D i).Word}
    (data : SP E (fun i ↦ (D i).input e))
    (prev : SP E (fun i ↦ .vec (s i) fun j ↦ (D i).keys (w i j))) :
    SP E (fun i ↦ .vec (s i*((D i).s+1)*width (D i)) fun j ↦
      (D i).keys (add (D i) (w i) j)) := by
  have menus := data.fst.snd
  have cap : SP E (fun i ↦ .idx (width (D i))) := by
    refine Run.add (menus.len.sumIdx (x := fun i j ↦ ((D i).T j).size) ?_) (Run.one E)
    exact fun _ l j ↦ ((menus.pull l).get (i := fun i ↦ i.2) j).len
  have rows := menus.len.add (Run.one E)
  have prod := prev.len.mul rows
  refine (prod.mul cap).vec fun _ l j ↦ ?_
  have a := (prod.pull l).gridRow (cap.pull l) j
  have z := (cap.pull l).unpackVertex (prod.pull l) j
  have idx := (prev.len.pull l).gridRow (rows.pull l) a
  have k := (rows.pull l).unpackVertex (prev.len.pull l) a
  have old := (prev.pull l).get (i := fun i ↦ row (row i.2)) idx
  refine old.len.vec fun _ h t ↦ ?_
  have dim := ((menus.pull (h.trans l)).get (i := fun i ↦ i.2) t).len
  have v := z.pull h
  refine (((t.eq (k.pull h)).conj (v.lt dim)).ite v
    ((old.pull h).get (i := fun i ↦ i.2) t)).congr fun i ↦ ?_
  unfold add
  unfold Graphic.Grid.col
  split <;> rfl

end Few

theorem sparse : Sparse := by
  intro b G _ g e Ω src J hs data
  have seed := bitData_iff.mp hs
  have arg := bitData_iff.mp data
  induction b with
  | zero =>
    refine ⟨fun _ ↦ 1,fun i _ ↦ (J i).x,bitData_iff.mpr ?_,?_⟩
    · exact Binary.map seed arg.snd.fst fun _ h ↦ Run.fixedVector fun _ ↦ h
    intro i y hy
    refine ⟨0,?_⟩
    funext j
    by_contra ne
    have := card_pos.mpr (show (univ.filter fun k ↦ y k ≠ (J i).x k).Nonempty from
      ⟨j,mem_filter.mpr ⟨mem_univ _,fun eq ↦ ne eq.symm⟩⟩)
    omega
  | succ b ih =>
    obtain ⟨m,w,c,h⟩ := ih
    refine ⟨_,fun i ↦ Few.add (J i) (w i),bitData_iff.mpr ?_,fun i ↦ Few.cover (J i) (h i)⟩
    exact Binary.map seed (arg.pair (bitData_iff.mp c)) fun _ a ↦
      Few.addCode (D := J) (w := w) (e := e) a.fst a.snd

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Labelled unit moves and their signed lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

open GainGraphs

def rootKey (a b : Fin 3) : Triple :=
  fun i ↦ (if i = a then 1 else 0) - if i = b then 1 else 0

namespace Instance

variable (J : Instance G)

structure Roots (E : Type) where
  table : E → Fin J.s
  item : ∀ u, Fin (J.T (table u)).size
  plus : E → Fin 3
  minus : E → Fin 3
  dart : E → Dart (Fin J.n)
  key : ∀ u, J.move (table u) (item u) = rootKey (plus u) (minus u)
  atPlus : ∀ u, J.A (table u) (plus u) = some (dart u).tail
  atMinus : ∀ u, J.A (table u) (minus u) = some (dart u).head

variable {J} {E : Type}

def Roots.w (R : J.Roots E) (u : E) := J.weight (R.table u) (R.item u)
def Roots.gain (R : J.Roots E) (u : E) := J.shift (R.table u) (R.item u)
def Roots.graph (R : J.Roots E) := gainLift R.dart R.gain

def Roots.Full (R : J.Roots E) :=
  ∀ i j a b, a ≠ b → J.move i j = rootKey a b →
    ∃ u, R.table u = i ∧ (R.item u).val = j.val ∧ R.plus u = a ∧ R.minus u = b

def rare (J : Instance G) (H : AddSubgroup G) (t : ℚ) :=
  univ.filter fun i ↦ ∃ j, J.move i j = 0 ∧ J.shift i j ∉ H ∧
    ((J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) : ℤ) : ℚ) ≤ t

end Instance

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Reduced costs and the signs of the two endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

theorem weight_floor (h : J.Ready r) (i : Fin J.s) (j : Fin (J.T i).size) :
    J.q.loss i ≤ J.weight i j := by
  have b := h.quoted.bound i j
  unfold weight contrib move
  omega

theorem weight_nonneg (h : J.Ready r) (i : Fin J.s) (j : Fin (J.T i).size) :
    0 ≤ J.weight i j := (h.quoted.nonneg i).trans (weight_floor h i j)

theorem budget_nonneg (h : J.Ready r) : 0 ≤ J.q.R := by
  rw [← h.quoted.budget]
  exact sum_nonneg fun i _ ↦ h.quoted.nonneg i

theorem pin_atom {n : ℕ} (v : State (Fin n)) : pin (some v) = atom v := by
  funext i
  by_cases hi : i = v.1 <;> simp [Terminals.pin,Gain.Reading.unit,atom,Stable.Box.act,sgn,hi]

theorem root_emit {n : ℕ} (P : Path n) (a b : Fin 3) :
    emit P (rootKey a b) = pin (P a) - pin (P b) := by
  simp [emit,rootKey,sub_smul,sum_sub_distrib,ite_smul]

omit [AddCommGroup G] in
theorem Roots.contrib_eq (R : J.Roots E) (u : E) :
    J.contrib (R.table u) (R.item u) = Values R.dart u := by
  rw [contrib,R.key,root_emit,R.atPlus,R.atMinus,pin_atom,pin_atom]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

def CutPrice : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G),
    (∀ u, u < r → FixedPrice u e) →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ (J i).input e) → (∀ i, (J i).Ready r) →
      ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
        BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
        ∀ i, (yes i → (J i).feasible (y i)) ∧
          ∀ z, (J i).optimal z → (J i).excess z < 2 * (J i).q.R →
            yes i ∧ cost (J i).T (y i) ≤ cost (J i).T z

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

def slots (P : Path n) (S : Finset (Fin n)) : Finset (Fin 3) :=
  univ.filter fun k ↦ ∃ v ∈ S, pin (P k) v ≠ 0

theorem slot {P : Path n} {S : Finset (Fin n)} {k v a} (eq : P k = some (v,a)) :
    k ∈ slots P S ↔ v ∈ S := by
  rw [slots,mem_filter,eq]
  cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]

structure Side (J : Instance G) where
  S : Finset (Fin J.n)
  w : J.Word
  own : Finset (Fin J.s)

namespace Side

variable (D : Side J)

def other : Side J := ⟨D.Sᶜ,D.w,D.ownᶜ⟩

def path (i : Fin J.s) : Path J.n :=
  fun k ↦ if k ∈ slots (J.A i) D.S then J.A i k else none

def allow (i : Fin J.s) := univ.filter fun j ↦
  (i ∉ D.own → j = D.w i) ∧
  ∀ k ∉ slots (J.A i) D.S, (J.T i).q j k = (J.T i).q (D.w i) k

def read (i : Fin J.s) := (D.allow i).orderEmbOfFin rfl

omit [AddCommGroup G] in
theorem holds (i) (j : Fin (D.allow i).card) :
    (i ∉ D.own → D.read i j = D.w i) ∧
      ∀ k ∉ slots (J.A i) D.S, (J.T i).q (D.read i j) k = (J.T i).q (D.w i) k :=
  (mem_filter.mp ((D.allow i).orderEmbOfFin_mem rfl j)).2

omit [AddCommGroup G] in
theorem choose {i} {j} (ok : j ∈ D.allow i) : ∃ a, D.read i a = j :=
  ((D.allow i).range_orderEmbOfFin rfl).ge ok

def menu (i : Fin J.s) : Menu G where
  size := (D.allow i).card
  q j := (J.T i).q (D.read i j) - (J.T i).q (D.w i)
  h j := if i ∈ D.own then (J.T i).h (D.read i j) else 0
  c j := if i ∈ D.own then (J.T i).c (D.read i j) else 0
  valid j := by
    have a (l) : (J.T i).q l 0 + (J.T i).q l 1 + (J.T i).q l 2 = 0 := (J.T i).valid l
    simp only [W,Set.mem_ofPred_eq,Pi.sub_apply]
    linarith [a (D.read i j),a (D.w i)]
  distinct := by
    intro j l eq
    apply (D.read i).injective
    by_cases live : i ∈ D.own
    · obtain ⟨x,y⟩ := Prod.mk.inj eq
      simp only [live,ite_true] at y
      exact (J.T i).distinct (Prod.ext (sub_left_inj.mp x) y)
    exact ((D.holds i j).1 live).trans ((D.holds i l).1 live).symm

theorem exchange (i) (h : (J.T i).Exchange) : (D.menu i).Exchange := by
  intro a b
  by_cases live : i ∈ D.own
  swap
  · have eq : a = b := (D.read i).injective (((D.holds i a).1 live).trans
      ((D.holds i b).1 live).symm)
    subst b
    refine ⟨0,0,0,0,by simp,by simp,by simp,fun i ↦ Fin.elim0 i,?_⟩
    intro S
    exact ⟨_,⟨a,by simp,by simp,rfl⟩,by simp⟩
  obtain ⟨d,v,t,w,hv,ht,hw,step,offers⟩ := h (D.read i a) (D.read i b)
  have diff : (D.menu i).q b - (D.menu i).q a =
      (J.T i).q (D.read i b) - (J.T i).q (D.read i a) := by simp [menu]
  refine ⟨d,v,t,w,hv.trans diff.symm,by simpa [menu,live] using ht,
    by simpa [menu,live] using hw,by rw [diff];exact step,?_⟩
  intro S
  obtain ⟨z,⟨j,eq,tag,cost⟩,le⟩ := offers S
  have ok : j ∈ D.allow i := by
    refine mem_filter.mpr ⟨mem_univ _,fun n ↦ (n live).elim,fun k hk ↦ ?_⟩
    have eqk := (D.holds i a).2 k hk
    have vanish (u) (_ : u ∈ S) : v u k = 0 := (step u).2 k |>.1 (by
      rw [Pi.sub_apply,eqk,(D.holds i b).2 k hk,sub_self])
    rw [eq,Pi.add_apply,eqk,Finset.sum_apply,sum_eq_zero vanish,add_zero]
  obtain ⟨l,hl⟩ := D.choose ok
  refine ⟨z,⟨l,?_,?_,?_⟩,?_⟩
  · simp only [menu,hl,eq];abel
  · simpa [menu,live,hl] using tag
  · simpa [menu,live,hl] using cost
  simpa [menu,live] using le

end Side
end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

namespace Side

variable (D : Side J)

omit [AddCommGroup G] in
theorem origin {i k v a} (h : D.path i k = some (v,a)) :
    J.A i k = some (v,a) ∧ v ∈ D.S := by
  unfold path at h
  split at h
  · next m => exact ⟨h,(slot h).mp m⟩
  contradiction

omit [AddCommGroup G] in
theorem drop (pack : pack J.A r) (bad : ¬ balance J.A D.Sᶜ)
    {m : ℕ} (B : Fin m → Finset (Fin J.n)) (sep : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (un : ∀ i, ¬balance D.path (B i)) : m+1 ≤ r := by
  let C : Fin (m+1) → Finset (Fin J.n) := Fin.cons D.Sᶜ (fun i ↦ B i ∩ D.S)
  apply pack C
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simp [C,disjoint_left];tauto
    · simp [C,disjoint_left]
    · next i j =>
        simp only [C,Fin.cons_succ]
        exact (sep (fun h : i = j ↦ ne (congrArg Fin.succ h))).mono inter_subset_left inter_subset_left
  intro i
  cases i using Fin.cases
  · exact bad
  next i =>
    rintro ⟨c,hc⟩
    apply un i
    refine ⟨c,?_⟩
    intro j k l v a w b h g p q
    obtain ⟨h,hv⟩ := D.origin h
    obtain ⟨g,hw⟩ := D.origin g
    exact hc _ _ _ _ _ _ _ h g (mem_inter.mpr ⟨p,hv⟩) (mem_inter.mpr ⟨q,hw⟩)

theorem valid (ok : Valid J.A J.T r) (bad : ¬ balance J.A D.Sᶜ) :
    Valid D.path D.menu (r-1) := by
  constructor
  · intro i
    exact card_pos.mpr ⟨D.w i,mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl,fun _ _ ↦ rfl⟩⟩
  · exact fun i ↦ D.exchange i (ok.exchange i)
  · exact fun i k l v a b h g ↦ ok.separate i k l v a b (D.origin h).1 (D.origin g).1
  · intro i k h j
    apply sub_eq_zero.mpr
    by_cases mem : k ∈ slots (J.A i) D.S
    · rw [path,ite_eq_left mem] at h
      exact (ok.missing i k h _).trans (ok.missing i k h _).symm
    exact (D.holds i j).2 k mem
  intro m B sep un
  have := D.drop ok.packed bad B sep un
  omega

omit [AddCommGroup G] in
theorem pos (ok : pack J.A r) (bad : ¬ balance J.A D.Sᶜ) : 0 < r :=
  ok (fun _ : Fin 1 ↦ D.Sᶜ) (fun _ _ ne ↦ (ne (Subsingleton.elim _ _)).elim) fun _ ↦ bad

end Side
end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

namespace Side

variable (D : Side J)

def join (x : Pick D.menu) (y : Pick D.other.menu) : J.Word :=
  fun i ↦ if i ∈ D.own then D.read i (x i) else D.other.read i (y i)

def delta := total J.A J.T J.x - total J.A J.T D.w

def demand := fun v ↦ if v ∈ D.S then D.delta v else 0

theorem marks (x : Pick D.menu) (y : Pick D.other.menu) :
    mark J.T (D.join x y) = mark D.menu x + mark D.other.menu y := by
  rw [mark,mark,mark,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : i ∈ D.own <;> simp [join,menu,other,h]; rfl

theorem costs (x : Pick D.menu) (y : Pick D.other.menu) :
    cost J.T (D.join x y) = cost D.menu x + cost D.other.menu y := by
  rw [cost,cost,cost,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : i ∈ D.own <;> simp [join,menu,other,h]; rfl

theorem single (i) (j : Fin (D.menu i).size) :
    emit (D.path i) ((D.menu i).q j) =
      emit (J.A i) ((J.T i).q (D.read i j)) - emit (J.A i) ((J.T i).q (D.w i)) := by
  rw [emit,emit,emit,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  change ((J.T i).q (D.read i j) k - (J.T i).q (D.w i) k) • _ = _
  rw [← sub_smul]
  by_cases hk : k ∈ slots (J.A i) D.S
  · rw [path,ite_eq_left hk]
  rw [(D.holds i j).2 k hk,sub_self,zero_smul,zero_smul]

theorem totals (x : Pick D.menu) (y : Pick D.other.menu) :
    total J.A J.T (D.join x y) - total J.A J.T D.w =
      total D.path D.menu x + total D.other.path D.other.menu y := by
  simp only [total,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [D.single,D.other.single]
  by_cases h : i ∈ D.own
  · have u := (D.other.holds i (y i)).1 (by simp [other,h])
    rw [u,sub_self,add_zero,join,ite_eq_left h]
  rw [(D.holds i (x i)).1 h,sub_self,zero_add,join,ite_eq_right h]
  rfl

theorem supported (x : Pick D.menu) {v} (out : v ∉ D.S) :
    total D.path D.menu x v = 0 := by
  rw [total,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [emit,Finset.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  cases eq : D.path i k with
  | none => simp [Terminals.pin]
  | some l =>
    have ne : v ≠ l.1 := fun h ↦ out (h.symm ▸ (D.origin eq).2)
    simp [Terminals.pin,Gain.Reading.unit,ne]

theorem matched (x : Pick D.menu) (y : Pick D.other.menu) :
    total J.A J.T (D.join x y) = total J.A J.T J.x ↔
      total D.path D.menu x = D.demand ∧ total D.other.path D.other.menu y = D.other.demand := by
  rw [← sub_left_inj (a := total J.A J.T D.w),D.totals]
  change _ + _ = D.delta ↔ _
  constructor
  · intro h
    constructor
    · funext v
      by_cases hv : v ∈ D.S
      · rw [demand,ite_eq_left hv,← h,Pi.add_apply,D.other.supported y (by simp [other,hv]),add_zero]
      rw [demand,ite_eq_right hv,D.supported x hv]
    funext v
    unfold demand
    change _ = if v ∈ D.Sᶜ then D.delta v else 0
    by_cases hv : v ∈ D.S
    · rw [ite_eq_right (by simp [hv]),D.other.supported y (by simp [other,hv])]
    rw [ite_eq_left (by simp [hv]),← h,Pi.add_apply,D.supported x hv,zero_add]
  rintro ⟨u,v⟩
  rw [u,v]
  funext i
  by_cases h : i ∈ D.S <;> simp [demand,other,delta,h]

end Side
end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

def side (J : Instance G) (S : Finset (Fin J.n)) (w : J.Word) : Side J :=
  ⟨S,w,univ.filter fun i ↦ 2 ≤ (slots (J.A i) S).card⟩

variable {z : J.Word} {S : Finset (Fin J.n)} {i : Fin J.s}

omit [AddCommGroup G] in
theorem little (p q : Triple) (hp : p ∈ W) (hq : q ∈ W)
    (ne : p ≠ q) : 2 ≤ (univ.filter fun k ↦ p k ≠ q k).card := by
  by_contra! h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  have same (l) (hl : l ≠ k) : p l = q l := by
    by_contra bad
    have sub : ({l,k} : Finset _) ⊆ univ.filter fun j ↦ p j ≠ q j := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,bad⟩
      exact mem_filter.mpr ⟨mem_univ _,hk⟩
    have lt := lt_of_le_of_lt (card_le_card sub) h
    simp [hl] at lt
  change p 0 + p 1 + p 2 = 0 at hp
  change q 0 + q 1 + q 2 = 0 at hq
  fin_cases k
  · exact hk (by linarith! [same 1 (by decide), same 2 (by decide)])
  · exact hk (by linarith! [same 0 (by decide), same 2 (by decide)])
  exact hk (by linarith! [same 0 (by decide), same 1 (by decide)])

theorem confined (ok : Valid J.A J.T r) (no : ¬ touches J.A J.T J.x z Sᶜ i) :
    (univ.filter fun k ↦ (J.T i).q (z i) k ≠ (J.T i).q (J.x i) k) ⊆ slots (J.A i) S := by
  intro k hk
  have ne := (mem_filter.mp hk).2
  cases eq : J.A i k with
  | none => exact False.elim (ne ((ok.missing i k eq _).trans (ok.missing i k eq _).symm))
  | some l =>
    apply (slot eq).mpr
    exact by_contra fun hv ↦ no ⟨k,l.1,l.2,eq,mem_compl.mpr hv,ne⟩

omit [AddCommGroup G] in
theorem few (P : Path n) (S : Finset (Fin n)) (many : 2 ≤ (slots P S).card) :
    (slots P Sᶜ).card < 2 := by
  have dis : Disjoint (slots P S) (slots P Sᶜ) := by
    apply disjoint_left.mpr
    intro k hk hl
    cases eq : P k with
    | none => rw [slots,mem_filter,eq] at hk; simp [Terminals.pin] at hk
    | some l => exact (mem_compl.mp ((slot eq).mp hl)) ((slot eq).mp hk)
  have b := card_le_univ (slots P S ∪ slots P Sᶜ)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at b
  omega

def patch (J : Instance G) (S : Finset (Fin J.n)) (z : J.Word) : J.Word :=
  fun i ↦ if i ∈ splitTables J.A J.T J.x z S then z i else J.x i

omit [AddCommGroup G] in
theorem size (small : (splitTables J.A J.T J.x z S).card ≤ 2) :
    (Few.diff J (patch J S z)).card ≤ 2 := by
  refine (card_le_card ?_).trans small
  intro j hj
  by_contra h
  exact (mem_filter.mp hj).2 (ite_eq_right h)

namespace Side

def includes (D : Side J) (z : J.Word) :=
  ∀ i ∈ D.own, ∀ k ∉ slots (J.A i) D.S, (J.T i).q (z i) k = (J.T i).q (D.w i) k

theorem pull {D : Side J} (h : D.includes z) :
    ∃ x : Pick D.menu, ∀ i ∈ D.own, D.read i (x i) = z i := by
  have each (i : Fin J.s) : ∃ a : Fin (D.menu i).size, i ∈ D.own → D.read i a = z i := by
    by_cases hi : i ∈ D.own
    · obtain ⟨a,e⟩ := D.choose (i := i) (j := z i)
        (mem_filter.mpr ⟨mem_univ _,fun n ↦ (n hi).elim,h i hi⟩)
      exact ⟨a,fun _ ↦ e⟩
    obtain ⟨a,_⟩ := D.choose (i := i) (j := D.w i)
      (mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl,fun _ _ ↦ rfl⟩)
    exact ⟨a,fun h ↦ (hi h).elim⟩
  exact Classical.axiomOfChoice each

end Side

theorem cover (ok : Valid J.A J.T r) (S : Finset (Fin J.n)) (z : J.Word) :
    let D := side J S (patch J S z)
    ∃ x y, D.join x y = z := by
  let D := side J S (patch J S z)
  have choose (i : Fin J.s) (ne : (J.T i).q (z i) ≠ (J.T i).q (J.x i))
      (free : i ∉ splitTables J.A J.T J.x z S) :
      (i ∈ D.own → ¬ touches J.A J.T J.x z Sᶜ i) ∧
      (i ∉ D.own → ¬ touches J.A J.T J.x z S i) := by
    have m := little _ _ ((J.T i).valid _) ((J.T i).valid _) ne
    simp only [splitTables,mem_filter,mem_univ,true_and,not_and] at free
    constructor
    · intro own hs
      have e := confined (S := Sᶜ) (z := z) (i := i) ok
        (by rw [compl_compl]; exact fun h ↦ free h hs)
      exact (few _ S (mem_filter.mp own).2).not_ge (m.trans (card_le_card e))
    exact fun out h ↦ out (mem_filter.mpr ⟨mem_univ _,m.trans (card_le_card (confined ok (free h)))⟩)
  have left : D.includes z := by
    intro i hi k hk
    change _ = (J.T i).q (patch J S z i) k
    unfold patch
    split
    · rfl
    next free =>
      by_contra bad
      have ne := fun h ↦ bad (congrFun h k)
      exact hk (confined ok ((choose i ne free).1 hi) (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have right : D.other.includes z := by
    intro i hi k hk
    change _ = (J.T i).q (patch J S z i) k
    unfold patch
    split
    · rfl
    next free =>
      by_contra bad
      have ne := fun h ↦ bad (congrFun h k)
      have a := (choose i ne free).2 (mem_compl.mp hi)
      exact hk (confined (S := Sᶜ) (i := i) (z := z) ok (by simpa using a)
        (mem_filter.mpr ⟨mem_univ _,bad⟩))
  obtain ⟨x,hx⟩ := Side.pull left
  obtain ⟨y,hy⟩ := Side.pull right
  refine ⟨x,y,?_⟩
  change D.join x y = z
  funext i
  unfold Side.join
  split
  · next h => exact hx i h
  next h => exact hy i (mem_compl.mpr h)

end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

def Side.info (D : Side J) : Value :=
  .pair (.mask D.S) (.pair (.mask D.own) (J.keys D.w))

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}

omit [AddCommGroup G] in
theorem slotCode {n : Ω → ℕ} {P : ∀ i, Path (n i)} {A : ∀ i, Finset (Fin (n i))}
    (path : SP E (fun i ↦ .integerMatrix (pathMatrix (P i)))) (a : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ .mask (slots (P i) (A i))) := by
  refine path.len.mask fun _ l j ↦ ?_
  have row := (path.pull l).get (i := fun i ↦ i.2) j
  refine (row.len.any (R := fun (i : Steps (fun _ : Ω ↦ 3)) k ↦ k ∈ A i.1 ∧ pathMatrix (P i.1) i.2 k ≠ 0) ?_).iff
    fun i ↦ by rw [slots,mem_filter,and_iff_right (mem_univ _)];rfl
  intro H r k
  have mem := (a.pull (r.trans l)).mem (i := fun i ↦ i.2) k
  exact (mem.conj (((row.pull r).entry k).eqQ (Run.zeroQ H)).neg).iff
    fun _ ↦ by simp

omit [AddCommGroup G] in
theorem sideCode (path : SP E (fun i ↦ paths (K i).A))
    (a : SP E (fun i ↦ .mask (S i))) (z : SP E (fun i ↦ (K i).keys (w i))) :
    SP E (fun i ↦ (side (K i) (S i) (w i)).info) := by
  refine a.both ((path.len.mask ?_).both z)
  intro F l j
  have h := slotCode (P := fun i : Steps (fun i ↦ (K i).s) ↦ (K i.1).A i.2)
    ((path.pull l).get (i := fun i ↦ i.2) j) (a.pull l)
  exact ((Run.const F 2).le h.card).iff fun _ ↦ by simp [side]

theorem complCode {n : Ω → ℕ} {A : ∀ i, Finset (Fin (n i))}
    (a : SP E (fun i ↦ .mask (A i))) : SP E (fun i ↦ .mask (A i)ᶜ) :=
  a.len.mask fun _ l j ↦ ((a.pull l).mem (i := fun i ↦ i.2) j).neg.iff fun _ ↦ mem_compl.symm

omit [AddCommGroup G] in
theorem otherCode (a : SP E (fun i ↦ (D i).info)) : SP E (fun i ↦ (D i).other.info) :=
  (complCode a.fst).both ((complCode a.snd.fst).both a.snd.snd)

omit [AddCommGroup G] in
theorem pathCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info)) :
    SP E (fun i ↦ paths (D i).path) := by
  refine data.fst.fst.len.vec fun _ l j ↦ ?_
  have m := (data.fst.fst.pull l).get (i := fun i ↦ i.2) j
  have slot := slotCode (P := fun i : Steps (fun i ↦ (K i).s) ↦ (K i.1).A i.2) m (a.fst.pull l)
  refine m.len.vec fun _ h k ↦ ?_
  have yes := (slot.pull h).mem (i := fun i ↦ i.2) k
  have row := (m.pull h).get (i := fun i ↦ i.2) k
  refine row.len.vector fun F u v ↦ ?_
  refine ((yes.pull u).ite ((row.pull u).entry v) (Run.zeroQ F)).congr fun i ↦ ?_
  simp only [pathMatrix,Side.path,Matrix.of_apply]
  split <;> simp [Terminals.pin]

omit [AddCommGroup G] in
theorem allowCode {j : ∀ i, Fin (K i).s}
    (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info))
    (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask ((D i).allow (j i))) := by
  have sl := slotCode (P := fun i ↦ (K i).A (j i)) (data.fst.fst.get (i := j) key) a.fst
  have own := a.snd.fst.mem (i := j) key
  have menu := data.fst.snd.get (i := j) key
  have anchor := a.snd.snd.get (i := j) key
  have old := (menu.get (i := fun i ↦ (D i).w (j i)) anchor).fst
  refine menu.len.mask fun _ l k ↦ ?_
  have x := ((menu.pull l).get (i := fun i ↦ i.2) k).fst
  have lock := (own.neg.pull l).imp (k.eqFin (anchor.pull l))
  have holds := x.len.all (R := fun i t ↦ t ∉ slots ((K i.1).A (j i.1)) (D i.1).S →
      ((K i.1).T (j i.1)).q i.2 t = ((K i.1).T (j i.1)).q ((D i.1).w (j i.1)) t) ?_
  · exact (lock.conj holds).iff fun _ ↦ by simp [Side.allow]
  intro _ h t
  have off := (sl.pull (h.trans l)).mem (i := fun i ↦ i.2) t
  exact (off.neg.imp (((x.pull h).entry t).eqQ ((old.pull (h.trans l)).entry t))).iff
    fun _ ↦ by simp

end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}

theorem menuCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info)) :
    SP E (fun i ↦ menus (D i).menu e) := by
  refine data.fst.snd.len.vec fun F l j ↦ ?_
  let P := Steps fun i ↦ (K i).s
  have mask := allowCode (K := fun i : P ↦ K i.1) (D := fun i ↦ D i.1)
    (j := fun i ↦ i.2) (data.pull l) (a.pull l) j
  have ix := mask.orderedIndices (r := fun i ↦ ((D i.1).allow i.2).card) (fun _ ↦ rfl)
  have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have key := (a.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have owns := (a.snd.fst.pull l).mem (i := fun i ↦ i.2) j
  have old := (row.get (i := fun i ↦ (D i.1).w i.2) key).fst
  refine ix.len.vec fun H h k ↦ ?_
  have raw := (ix.pull h).get (i := fun i ↦ i.2) k
  have val := (row.pull h).get (i := fun i ↦ (D i.1.1).read i.1.2 i.2) raw
  have on := owns.pull h
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine val.fst.len.vector fun _ u t ↦ ?_
    exact (((val.fst.pull u).entry t).subQ ((old.pull (u.trans h)).entry t)).congr
      fun _ ↦ by simp [Side.menu]
  refine ((on.ite val.snd.fst (Run.const H (e.symm 0).val)).both
    (on.ite val.snd.snd (Run.zeroQ H))).congr fun i ↦ ?_
  simp only [Side.menu]
  split <;> simp [Value.groupIndex,Side.read]

omit [AddCommGroup G] in
theorem totalCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (K i).keys (w i))) :
    SP E (fun i ↦ .integerVector (total (K i).A (K i).T (w i))) := by
  refine data.snd.snd.fst.fst.snd.len.vector fun _ l v ↦ ?_
  simp only [total,Finset.sum_apply,Int.cast_sum]
  refine (data.fst.snd.len.pull l).sumQ fun _ h j ↦ ?_
  have path := (data.fst.fst.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have menu := (data.fst.snd.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have key := (a.pull (h.trans l)).get (i := fun i ↦ i.2) j
  have row := (menu.get (i := fun i ↦ w i.1.1 i.2) key).fst
  simp only [emit,Finset.sum_apply,Int.cast_sum]
  refine row.len.sumQ fun _ u k ↦ ?_
  have coeff := (row.pull u).entry k
  have val := ((path.pull u).get (i := fun i ↦ i.2) k).entry (v.pull (u.trans h))
  exact (coeff.mulQ val).congr fun _ ↦ by simp [pathMatrix]

omit [AddCommGroup G] in
theorem demandCode (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info)) :
    SP E (fun i ↦ .integerVector (D i).demand) := by
  have old := totalCode (w := fun i ↦ (K i).x) data data.snd.fst
  have new := totalCode (w := fun i ↦ (D i).w) data a.snd.snd
  refine old.len.vector fun F l v ↦ ?_
  have yes := (a.fst.pull l).mem (i := fun i ↦ i.2) v
  exact (yes.ite (((old.pull l).entry v).subQ ((new.pull l).entry v))
    (Run.zeroQ F)).congr fun i ↦ by simp only [Side.demand,Side.delta];split <;> simp

theorem joinCode {x : ∀ i, Pick (D i).menu} {y : ∀ i, Pick (D i).other.menu}
    (data : SP E (fun i ↦ (K i).input e)) (a : SP E (fun i ↦ (D i).info))
    (left : SP E (fun i ↦ .vec (K i).s fun j ↦ .idx (x i j).val))
    (right : SP E (fun i ↦ .vec (K i).s fun j ↦ .idx (y i j).val)) :
    SP E (fun i ↦ (K i).keys ((D i).join (x i) (y i))) := by
  refine left.len.vec fun F l j ↦ ?_
  let P := Steps fun i ↦ (K i).s
  have mask := allowCode (K := fun i : P ↦ K i.1) (D := fun i ↦ D i.1)
    (j := fun i ↦ i.2) (data.pull l) (a.pull l) j
  have more := allowCode (K := fun i : P ↦ K i.1) (D := fun i ↦ (D i.1).other)
    (j := fun i ↦ i.2) (data.pull l) ((otherCode a).pull l) j
  have ix := mask.orderedIndices (r := fun i ↦ ((D i.1).allow i.2).card) (fun _ ↦ rfl)
  have iy := more.orderedIndices (r := fun i ↦ ((D i.1).other.allow i.2).card) (fun _ ↦ rfl)
  have xx := ix.get (i := fun i ↦ x i.1 i.2) ((left.pull l).get (i := fun i ↦ i.2) j)
  have yy := iy.get (i := fun i ↦ y i.1 i.2) ((right.pull l).get (i := fun i ↦ i.2) j)
  exact (((a.snd.fst.pull l).mem (i := fun i ↦ i.2) j).ite xx yy).congr
    fun i ↦ by unfold Side.join;split <;> rfl

end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

def matchGoal (D : Side J) (a : G) (b : Marks.Bid J.T) :=
  (b.yes → J.feasible b.x) ∧
  ∀ x y, J.feasible (D.join x y) → mark D.menu x = a →
    b.yes ∧ cost J.T b.x ≤ cost J.T (D.join x y)

theorem combine {D : Side J} {a : G} {x : Pick D.menu} {y : Pick D.other.menu}
    {p q : Prop} (one : answer D.path D.menu D.demand a p x)
    (two : answer D.other.path D.other.menu D.other.demand (J.a-a) q y) :
    matchGoal D a ⟨p ∧ q,D.join x y⟩ := by
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨u,v⟩ := one.1 hp
    obtain ⟨t,w⟩ := two.1 hq
    exact ⟨(D.matched x y).mpr ⟨u,t⟩,by rw [D.marks,v,w,add_sub_cancel]⟩
  rintro u v ⟨feas,tag⟩ hu
  obtain ⟨a,b⟩ := (D.matched u v).mp feas
  obtain ⟨hp,le⟩ := one.2 _ a hu
  rw [D.marks,hu] at tag
  obtain ⟨hq,le'⟩ := two.2 _ b (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans tag))
  exact ⟨⟨hp,hq⟩,by rw [D.costs,D.costs]; exact add_le_add le le'⟩

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}
variable {src : Ω → Value} {a : Ω → G}

theorem priceSide (solve : ∀ u, u < r → FixedPrice u e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (data : Binary src (fun i ↦ (K i).input e))
    (cut : Binary src (fun i ↦ (D i).info)) (target : Binary src (fun i ↦ .groupIndex e (a i)))
    (ok : ∀ i, (K i).Ready r) (bad : ∀ i, ¬balance (K i).A (D i).Sᶜ) :
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (D i).menu),
      Binary src (fun i ↦ output (D i).menu (yes i) (x i)) ∧
      ∀ i, answer (D i).path (D i).menu (D i).demand (a i) (yes i) (x i) := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    refine ⟨fun _ ↦ False,fun i ↦ (h.false i).elim,bitData_iff.mp ?_,fun i ↦ (h.false i).elim⟩
    exact ⟨.divide,0,0,fun i ↦ (h.false i).elim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    have pos := (D i).pos (ok i).valid.packed (bad i)
    obtain ⟨yes,x,code,hx⟩ := solve (r-1) (by omega)
      (A := fun i ↦ (D i).path) (T := fun i ↦ (D i).menu) (d := fun i ↦ (D i).demand)
      (target := a) (bitData_iff.mpr seed) (bitData_iff.mpr target)
      (bitData_iff.mpr (Binary.map seed (data.pair cut) fun _ t ↦ pathCode t.fst t.snd))
      (bitData_iff.mpr (Binary.map seed (data.pair cut) fun _ t ↦ menuCode t.fst t.snd))
      (bitData_iff.mpr (Binary.map seed (data.pair cut) fun _ t ↦ demandCode t.fst t.snd))
      (fun j ↦ (D j).valid (ok j).valid (bad j))
    exact ⟨yes,x,bitData_iff.mp code,hx⟩

theorem call (solve : ∀ u, u < r → FixedPrice u e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (data : Binary src (fun i ↦ (K i).input e))
    (cut : Binary src (fun i ↦ (D i).info)) (target : Binary src (fun i ↦ .groupIndex e (a i)))
    (ok : ∀ i, (K i).Ready r)
    (bad : ∀ i, ¬balance (K i).A (D i).S ∧ ¬balance (K i).A (D i).Sᶜ) :
    ∃ b : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (b i).data) ∧
      ∀ i, matchGoal (D i) (a i) (b i) := by
  obtain ⟨p,x,left,hx⟩ := priceSide (a := a) solve seed data cut target ok (fun i ↦ (bad i).2)
  have alt : Binary src (fun i ↦ (D i).other.info) :=
    Binary.map seed cut fun _ h ↦ otherCode h
  have key : Binary src (fun i ↦ .groupIndex e ((K i).a - a i)) :=
    Binary.map seed (data.snd.snd.snd.pair target) fun _ h ↦ groupMap₂ e (· - ·) h.fst h.snd
  obtain ⟨q,y,right,hy⟩ := priceSide (D := fun i ↦ (D i).other)
    (a := fun i ↦ (K i).a - a i) solve seed data alt key ok
    (fun i ↦ by simpa [Side.other] using (bad i).1)
  refine ⟨fun i ↦ ⟨p i ∧ q i,(D i).join (x i) (y i)⟩,?_,fun i ↦ combine (hx i) (hy i)⟩
  have bits : Binary src (fun i ↦ .bit (decide (p i ∧ q i))) :=
    Binary.map seed (left.fst.pair right.fst) fun _ h ↦ h.fst.conj h.snd
  have word := Binary.map seed ((data.pair cut).pair (left.snd.pair right.snd)) fun _ h ↦
    joinCode (D := D) (x := x) (y := y) h.fst.fst h.fst.snd h.snd.fst h.snd.snd
  exact (bits.pair word).congr fun i ↦ by unfold Marks.Bid.data output; congr 2; exact decide_eq_decide.mpr Iff.rfl

end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

open Graphic.Grid

def live (J : Instance G) := univ.filter J.q.active

def cuts (J : Instance G) := (live J).orderEmbOfFin rfl

def tasks (J : Instance G) (m g : ℕ) := (live J).card*m*g

def proposal {m : ℕ} (J : Instance G) (w : Fin m → J.Word) (a : Fin (tasks J m g)) :=
  side J (J.q.shore (cuts J (row (row a)))) (w (col (row a)))

theorem hard {m : ℕ} {w : Fin m → J.Word} (a : Fin (tasks J m g)) (ok : J.Ready r) :
    ¬balance J.A (proposal J w a).S ∧ ¬balance J.A (proposal J w a).Sᶜ :=
  ok.quoted.hard _ (mem_filter.mp ((live J).orderEmbOfFin_mem rfl (row (row a)))).2

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}
variable {m : Ω → ℕ} {src : Ω → Value} {W : ∀ i, Fin (m i) → (K i).Word}

omit [AddCommGroup G] in
theorem liveCode (data : SP E (fun i ↦ (K i).input e)) :
    SP E (fun i ↦ .mask (live (K i))) := by
  have q := data.snd.snd.fst.snd.snd
  refine q.len.mask fun F l j ↦ ?_
  exact ((q.pull l).get (i := fun i ↦ i.2) j).fst.iff fun i ↦ by simp [live]

omit [AddCommGroup G] in
theorem proposalCode {a : ∀ i, Fin (tasks (K i) (m i) g)}
    (data : SP E (fun i ↦ (K i).input e))
    (list : SP E (fun i ↦ .vec (m i) fun j ↦ (K i).keys (W i j)))
    (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .pair (proposal (K i) (W i) (a i)).info (.groupIndex e (e (col (a i))))) := by
  have mask := liveCode data
  have ix := mask.orderedIndices (r := fun i ↦ (live (K i)).card) fun _ ↦ rfl
  have prod := ix.len.mul list.len
  have z := prod.gridRow (Run.const E g) idx
  have tag := (Run.const E g).unpackVertex prod idx
  have j := ix.len.gridRow list.len z
  have k := list.len.unpackVertex ix.len z
  have u := ix.get (i := fun i ↦ row (row (a i))) j
  have hs := (data.snd.snd.fst.snd.snd.get (i := fun i ↦ cuts (K i) (row (row (a i)))) u).snd
  have w := list.get (i := fun i ↦ col (row (a i))) k
  refine (sideCode (K := K) data.fst.fst hs w).both (Q := fun _ _ ↦ True) ?_
  exact tag.congr fun i ↦ by simp [Value.groupIndex,Graphic.Grid.col]

theorem trials (solve : ∀ u, u < r → FixedPrice u e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (data : Binary src (fun i ↦ (K i).input e))
    (list : Binary src (fun i ↦ .vec (m i) fun j ↦ (K i).keys (W i j)))
    (ok : ∀ i, (K i).Ready r) :
    ∃ B : ∀ i, Fin (tasks (K i) (m i) g) → Marks.Bid (K i).T,
      Binary src (fun i ↦ .vec (tasks (K i) (m i) g) fun j ↦ (B i j).data) ∧
      ∀ i j, matchGoal (proposal (K i) (W i) j) (e (col j)) (B i j) := by
  let n (i : Ω) := tasks (K i) (m i) g
  have count : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map seed (data.pair list) fun E h ↦
      ((liveCode h.fst).card.mul h.snd.len).mul (Run.const E g)
  let arg := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have ww := arg.fst.seq (list.pull Sigma.fst)
  have inpt := Binary.map ss (dd.pair (ww.pair arg.snd)) fun _ h ↦
    proposalCode (K := fun i : Steps n ↦ K i.1) (W := fun i ↦ W i.1)
      (a := fun i ↦ i.2) h.fst h.snd.fst h.snd.snd
  obtain ⟨b,code,spec⟩ := call (K := fun i : Steps n ↦ K i.1)
    (D := fun i ↦ proposal (K i.1) (W i.1) i.2) (a := fun i ↦ e (col i.2))
    solve ss dd inpt.fst inpt.snd (fun i ↦ ok i.1) (fun i ↦ hard i.2 (ok i.1))
  exact ⟨fun i j ↦ b ⟨i,j⟩,Binary.tab count code,fun i j ↦ spec ⟨i,j⟩⟩

end Partition

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

theorem captures {m : ℕ} (e : Fin g ≃ G) (w : Fin m → J.Word)
    (B : Fin (tasks J m g) → Marks.Bid J.T)
    (ok : J.Ready r) (rich : ∀ y, (Few.diff J y).card ≤ 2 → ∃ j, w j = y)
    (tested : ∀ j, matchGoal (proposal J w j) (e (Graphic.Grid.col j)) (B j))
    (z : J.Word) (hz : J.optimal z) (gap : J.excess z < 2 * J.q.R) :
    ∃ j, (B j).yes ∧ cost J.T (B j).x ≤ cost J.T z := by
  obtain ⟨i,active,small⟩ := ok.quoted.cover z hz.1.1 gap
  obtain ⟨c,hc⟩ := ((live J).range_orderEmbOfFin rfl).ge
    (show i ∈ live J from mem_filter.mpr ⟨mem_univ _,active⟩)
  change cuts J c = i at hc
  let S := J.q.shore i
  let D := side J S (patch J S z)
  obtain ⟨k,hk⟩ := rich (patch J S z) (size small)
  obtain ⟨x,y,hxy⟩ := cover ok.valid S z
  change D.join x y = z at hxy
  let a := mark D.menu x
  let j : Fin (tasks J m g) := Graphic.Grid.pack (Graphic.Grid.pack c k) (e.symm a)
  have hit : matchGoal D a (B j) := by
    have eq : proposal J w j = D := by simp [proposal,j,hc,hk,D,S]
    have key : e (Graphic.Grid.col j) = a := by simp [j]
    simpa only [eq,key] using tested j
  exact ⟨j,by simpa only [hxy] using hit.2 x y (hxy.symm ▸ hz.1) rfl⟩

variable {Ω : Type} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}
    {m : Ω → ℕ} {B : ∀ i, Fin (m i) → Marks.Bid (K i).T}

omit [AddCommGroup G] in
theorem best (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (list : Binary src (fun i ↦ .vec (m i) fun j ↦ (B i j).data)) :
    ∃ b : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (b i).data) ∧
      ∀ i, ((b i).yes → ∃ j, b i = B i j) ∧
        ∀ j, (B i j).yes → (b i).yes ∧ cost (K i).T (b i).x ≤ cost (K i).T (B i j).x := by
  let b (i : Ω) : Marks.Bid (K i).T :=
    if h : 0 < m i then B i (pick (Marks.winner (K i).s (B i) h))
    else ⟨False,(K i).x⟩
  refine ⟨b,?_,?_⟩
  · have test : Binary src (fun i ↦ .bit (decide (0 < m i))) :=
      Binary.map seed list fun E h ↦ (Run.zero E).lt h.len
    refine Binary.split (C := fun i ↦ 0 < m i) test ?_ ?_
    · let P := {i // 0 < m i}
      refine Binary.map (seed.pull Subtype.val) ((data.fst.snd.pair list).pull Subtype.val)
        fun _ h ↦ ?_
      refine (Marks.winnerCode (T := fun i : P ↦ (K i.1).T) (v := fun i ↦ B i.1)
        (e := e) h.fst h.fst.len h.snd (fun i ↦ i.2)).congr fun i ↦ ?_
      rw [show b i.1 = _ from dite_eq_left i.2]
    refine Binary.map (seed.pull Subtype.val) (data.snd.fst.pull Subtype.val) fun E h ↦ ?_
    exact ((Run.no E).both h).congr fun i ↦ by simp [b,i.2,Marks.Bid.data,output,Instance.keys]
  intro i
  by_cases ht : 0 < m i
  · have h : Marks.past (K i).s (K i).s = univ := by ext; simp [Marks.past]
    unfold b
    rw [dite_eq_left ht]
    exact ⟨fun _ ↦ ⟨_,rfl⟩,fun j hj ↦ by
      simpa only [Marks.price,h,cost] using pick_spec (Marks.winner (K i).s (B i) ht) j hj⟩
  exact ⟨by simp [b,ht],fun j ↦ (ht (Nat.zero_lt_of_lt j.isLt)).elim⟩

end Partition

open GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Partition in
theorem cutPrice : CutPrice := by
  intro r G _ g e solve Ω src J seed data ok
  obtain ⟨m,w,code,rich⟩ := sparse 2 e (J := J) seed data
  have base := bitData_iff.mp seed
  have arg := bitData_iff.mp data
  obtain ⟨B,list,hB⟩ := trials (K := J) (W := w) solve base arg (bitData_iff.mp code) ok
  obtain ⟨b,out,hb⟩ := best (K := J) (B := B) base arg list
  refine ⟨fun i ↦ (b i).yes,fun i ↦ (b i).x,bitData_iff.mpr out,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (hb i).1 yes
    change (J i).feasible (b i).x
    rw [hj] at yes ⊢
    exact (hB i j).1 yes
  intro z hz gap
  obtain ⟨j,yes,le⟩ := captures e (w i) (B i) (ok i) (rich i) (hB i) z hz gap
  obtain ⟨win,lower⟩ := (hb i).2 j yes
  exact ⟨win,lower.trans le⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # The cheap repair alternative for positive-gap instances -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs
open scoped Classical

def CheapRepair : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] [Fintype G], ∃ c K : ℕ, 0 < K ∧
    ∀ {J : Instance G} {E : Type} [Fintype E] (R : J.Roots E) (y : J.Word) (t : ℚ),
    J.Ready r → J.optimal y → 0 < t →
    (Fintype.card G + 1 : ℚ) * t < (J.excess y : ℚ) →
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧ (J.rare H t).card ≤ (Fintype.card G)^2 ∧
      ¬ (∃ S : Finset (E × Bool), K * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ t ∧
         ∀ X : Finset (State (Fin J.n)), X.card ≤ c →
           ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧
             ∀ j ∈ C.arcs, j ∈ S)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Same-key offers and reduced costs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

def reduced (J : Instance G) (i : Fin J.s) (j : Fin (J.T i).size) :=
  J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) - J.q.price ⬝ᵥ J.contrib i j

def offers (J : Instance G) (t : ℚ) (i : Fin J.s) (g : G) :=
  ∃ j, J.move i j = 0 ∧ J.shift i j = g ∧ (J.reduced i j : ℚ) ≤ t

def baseline (J : Instance G) (t : ℚ) (H : AddSubgroup G) (i : Fin J.s) :=
  ∀ g, J.offers t i g → g ∈ H

theorem emit_zero {n} (A : Path n) : emit A 0 = 0 := by simp [emit]

theorem emit_add {n} (A : Path n) (x y : Triple) :
    emit A (x+y) = emit A x + emit A y := by simp [emit,add_smul,sum_add_distrib]

theorem emit_sub {n} (A : Path n) (x y : Triple) :
    emit A (x-y) = emit A x - emit A y := by simp [emit,sub_smul,sum_sub_distrib]

theorem emit_sum {n} (A : Path n) (S : Finset E) (v : E → Triple) :
    emit A (∑ i ∈ S, v i) = ∑ i ∈ S, emit A (v i) := by
  induction S using Finset.induction_on with
  | empty => simp [emit_zero]
  | insert _ _ h ih => rw [sum_insert h,sum_insert h,emit_add,ih]

variable {i : Fin J.s} {j : Fin (J.T i).size}

omit [AddCommGroup G] in
@[simp] theorem move_self (J : Instance G) (i) : J.move i (J.x i) = 0 := by simp [move]
@[simp] theorem shift_self (J : Instance G) (i) : J.shift i (J.x i) = 0 := by simp [shift]
omit [AddCommGroup G] in
@[simp] theorem contrib_self (J : Instance G) (i) : J.contrib i (J.x i) = 0 := by
  simp [contrib,emit_zero]

omit [AddCommGroup G] in
@[simp] theorem reduced_self (J : Instance G) (i) : J.reduced i (J.x i) = 0 := by
  simp [reduced]

theorem reduced_le (h : J.Ready r) (i) (j) : J.reduced i j ≤ J.weight i j := by
  have := h.quoted.nonneg i
  unfold reduced weight
  omega

omit [AddCommGroup G] in
theorem reduced_base (zero : J.move i j = 0) :
    J.reduced i j = J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) := by
  simp [reduced,contrib,zero,emit_zero]

theorem base_nonneg (h : J.Ready r) (zero : J.move i j = 0) : 0 ≤ J.reduced i j := by
  rw [reduced_base zero]
  exact mul_nonneg h.quoted.pos.le (sub_nonneg.mpr
    (h.quoted.le i j (sub_eq_zero.mp zero)))

def net (J : Instance G) (y : J.Word) := ∑ i, J.shift i (y i)
def expense (J : Instance G) (y : J.Word) := ∑ i, J.reduced i (y i)
def effect (J : Instance G) (y : J.Word) := ∑ i, J.contrib i (y i)

theorem net_eq (y : J.Word) : J.net y = mark J.T y - mark J.T J.x := by
  simp [net,shift,mark,sum_sub_distrib]

omit [AddCommGroup G] in
theorem effect_eq (y : J.Word) : J.effect y = total J.A J.T y - total J.A J.T J.x := by
  simp [effect,total,contrib,move,emit_sub,sum_sub_distrib]

omit [AddCommGroup G] in
theorem expense_eq {y : J.Word} (bal : J.effect y = 0) :
    J.expense y = J.excess y := by
  unfold expense reduced excess cost
  rw [sum_sub_distrib,← Finset.mul_sum,← dotProduct_sum,← effect,bal,dotProduct_zero,
    sub_zero,sum_sub_distrib]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n : ℕ}

def correction (π : Fin n → G) (σ : G) (x : Fin n → ℤ) : G :=
  -(∑ v, x v • π v) + ((∑ v, x v) / 2 : ℤ) • σ

namespace Instance
variable (J : Instance G) (F : Finset (Fin J.s)) (U : Fin J.s → Finset (Fin 3))

def allowed (y : J.Word) :=
  ∀ i, y i ≠ J.x i → i ∈ F ∧ ∀ k ∉ U i, J.move i (y i) k = 0

def inexpensive (D N : ℕ) (T : ℚ) (y : J.Word) :=
  ∀ i, y i ≠ J.x i → (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
    (J.weight i (y i) : ℚ) ≤ T / N ∧ (J.weight i (J.x i) : ℚ) ≤ T / N

def corrected (π : Fin J.n → G) (σ : G) (T : ℚ) (H : AddSubgroup G) :=
  ∀ i ∈ F, ∀ j, (∀ k ∉ U i, J.move i j k = 0) → (J.weight i j : ℚ) ≤ T →
    J.move i j ∈ UnitTransferOrZero → J.shift i j - correction π σ (J.contrib i j) ∈ H

end Instance

def RestrictPrice : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) (D : ℕ),
    ∃ N : ℕ, 0 < N ∧ ∀ (H : AddSubgroup G), H ≠ ⊤ →
    (∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G}
      {F : ∀ i, Finset (Fin (J i).s)} {U : ∀ i, Fin (J i).s → Finset (Fin 3)}
      {π : ∀ i, Fin (J i).n → G} {σ : Ω → G} {T : Ω → ℚ}
      {d : ∀ i, Fin (J i).n → ℤ} {a : Ω → G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ (J i).input e) →
    BitData src (fun i ↦ .mask (F i)) →
    BitData src (fun i ↦ .vec (J i).s fun j ↦ .mask (U i j)) →
    BitData src (fun i ↦ .labels e (π i)) → BitData src (fun i ↦ .groupIndex e (σ i)) →
    BitData src (fun i ↦ .rat (T i)) → BitData src (fun i ↦ .integerVector (d i)) →
    BitData src (fun i ↦ .groupIndex e (a i)) →
    (∀ i, (J i).Ready r) → (∀ i, 0 < T i) → (∀ i, (J i).corrected (F i) (U i) (π i) (σ i) (T i) H) →
    ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
      BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
      ∀ i, (yes i → (∑ j, (J i).contrib j (y i j)) = d i ∧
          (∑ j, (J i).shift j (y i j)) = a i ∧ (J i).allowed (F i) (U i) (y i)) ∧
        ∀ z : (J i).Word, (∑ j, (J i).contrib j (z j)) = d i →
          (∑ j, (J i).shift j (z j)) = a i → (J i).allowed (F i) (U i) z →
          (J i).inexpensive D N (T i) z → yes i ∧ cost (J i).T (y i) ≤ cost (J i).T z

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end
