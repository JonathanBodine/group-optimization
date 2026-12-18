import GroupOptimization.GroupConstrainedIP.Lemmas.OrderedEquationsAndCircuits
import GroupOptimization.GroupConstrainedIP.TotalUnimodularity

/-! # Programs for ordered equations and guarded trials -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine OrderedRow
open scoped Classical

/-! ### Group-dependent costs and enlarged labels -/

def EquationProgram.Bound {Ω : Type*} (m N z : Ω → ℕ) :=
  ∃ d C : ℕ → ℕ, Computable d ∧ ∀ u, z u ≤ C (m u) * (N u + 2) ^ d (m u)

local notation "PB" => EquationProgram.Bound

namespace EquationProgram.Bound

variable {Ω Δ : Type*} {m N x y z : Ω → ℕ}

theorem mono (h : PB m N y) (le : ∀ u, x u ≤ y u) : PB m N x := by
  obtain ⟨d,C,hd,h⟩ := h
  exact ⟨d,C,hd,fun u ↦ (le u).trans (h u)⟩

theorem enlarge (h : PB m N x) (le : ∀ u, N u ≤ y u) : PB m y x := by
  obtain ⟨d,C,hd,h⟩ := h
  exact ⟨d,C,hd,fun u ↦ (h u).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (le u) _) _))⟩

theorem pull (h : PB m N x) (f : Δ → Ω) :
    PB (fun i ↦ m (f i)) (fun i ↦ N (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨d,C,hd,h⟩ := h
  exact ⟨d,C,hd,fun i ↦ h (f i)⟩

theorem base : PB m N N :=
  ⟨fun _ ↦ 1,fun _ ↦ 1,.const _,fun _ ↦ by simp⟩

theorem param (f : ℕ → ℕ) : PB m N (fun u ↦ f (m u)) :=
  ⟨fun _ ↦ 0,f,.const _,fun _ ↦ by simp⟩

theorem const (k : ℕ) : PB m N (fun _ ↦ k) := param (fun _ ↦ k)

theorem add (h : PB m N x) (k : PB m N y) : PB m N (fun u ↦ x u + y u) := by
  obtain ⟨d,A,hd,h⟩ := h
  obtain ⟨e,B,he,k⟩ := k
  refine ⟨fun i ↦ d i + e i,fun i ↦ A i + B i,Primrec.nat_add.to_comp.comp hd he,fun u ↦ ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))))
    ((k u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))))

theorem mul (h : PB m N x) (k : PB m N y) : PB m N (fun u ↦ x u * y u) := by
  obtain ⟨d,A,hd,h⟩ := h
  obtain ⟨e,B,he,k⟩ := k
  refine ⟨fun i ↦ d i + e i,fun i ↦ A i * B i,Primrec.nat_add.to_comp.comp hd he,fun u ↦ ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h u) (k u)

theorem powB (h : PB m N x) (d : ℕ) : PB m N (fun u ↦ x u ^ d) := by
  induction d with
  | zero => simpa using (const (m := m) (N := N) 1)
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem maxB (h : PB m N x) (k : PB m N y) : PB m N (fun u ↦ max (x u) (y u)) :=
  (h.add k).mono fun _ ↦ by omega

theorem comp (h : PB m N x) (k : PB m x y) : PB m N y := by
  obtain ⟨d,A,hd,h⟩ := h.add (.const 2)
  obtain ⟨e,B,he,k⟩ := k
  refine ⟨fun i ↦ d i * e i,fun i ↦ B i * A i ^ e i,
    Primrec.nat_mul.to_comp.comp hd he,fun u ↦ ?_⟩
  rw [pow_mul,mul_assoc,← mul_pow]
  exact (k u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h u) _))

theorem ofTime (h : Time N x) : PB m N x := by
  obtain ⟨d,hd⟩ := h.bound
  exact ⟨fun _ ↦ d,fun _ ↦ 1,.const _,fun u ↦ by simpa using hd u⟩

theorem casesB {P : Ω → Prop}
    (a : PB (fun u : {i // P i} ↦ m u.1) (fun u ↦ N u.1) (fun u ↦ z u.1))
    (b : PB (fun u : {i // ¬ P i} ↦ m u.1) (fun u ↦ N u.1) (fun u ↦ z u.1)) :
    PB m N z := by
  obtain ⟨d,A,hd,h⟩ := a
  obtain ⟨e,B,he,k⟩ := b
  refine ⟨fun i ↦ d i + e i,fun i ↦ A i + B i,Primrec.nat_add.to_comp.comp hd he,fun u ↦ ?_⟩
  by_cases hu : P u
  · exact (h ⟨u,hu⟩).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))
  exact (k ⟨u,hu⟩).trans (Nat.mul_le_mul (Nat.le_add_left ..)
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))

end EquationProgram.Bound

def EquationProgram.Fast {Ω : Type*} (m : Ω → ℕ) (x y : Ω → Value) :=
  ∃ (p : WithLiterals.ICode) (t : Ω → Cost), (∀ u, WithLiterals.IExec p (x u) (t u) (y u)) ∧
    PB m (fun u ↦ (x u).words) (fun u ↦ (t u).time) ∧
    PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ (t u).bits)

local notation "Fast" => EquationProgram.Fast

def EquationProgram.env {Ω : Type*} (x : Ω → Value) :=
  Certificates.make (fun u ↦ (x u).words) x Small.base

local notation "envOf" => EquationProgram.env

namespace EquationProgram.Fast

open EquationProgram.Bound

variable {Ω Δ : Type*} {m : Ω → ℕ} {x y z : Ω → Value}

theorem ofISP (h : ISP (envOf x) y) : Fast m x y := by
  obtain ⟨p,t,h,ht,e,hb⟩ := h
  exact ⟨p,t,h,ofTime ht,fun _ ↦ e,fun _ ↦ 1,.const _,fun u ↦
    by rw [one_mul]; exact hb u (x u).width le_rfl⟩

theorem ofSP (h : SP (envOf x) y) : Fast m x y := ofISP (h.integer (fun _ ↦ rfl))

theorem arg : Fast m x x := ofSP (Run.arg _)

theorem pull (h : Fast m x y) (f : Δ → Ω) :
    Fast (fun u ↦ m (f u)) (fun u ↦ x (f u)) (fun u ↦ y (f u)) := by
  obtain ⟨p,t,h,ht,hb⟩ := h
  exact ⟨p,t ∘ f,fun u ↦ h (f u),ht.pull f,hb.pull f⟩

theorem reindex {f : ℕ → ℕ} (h : Fast (fun u ↦ f (m u)) x y) (hf : Computable f) :
    Fast m x y := by
  obtain ⟨p,t,h,⟨d,A,hd,ht⟩,e,B,he,hb⟩ := h
  exact ⟨p,t,h,⟨d ∘ f,A ∘ f,hd.comp hf,ht⟩,e ∘ f,B ∘ f,he.comp hf,hb⟩

theorem congr (h : Fast m x y) (e : ∀ u, y u = z u) : Fast m x z := funext e ▸ h

theorem pair (h : Fast m x y) (k : Fast m x z) :
    Fast m x (fun u ↦ .pair (y u) (z u)) := by
  obtain ⟨p,t,h,ht,hb⟩ := h
  obtain ⟨q,r,k,kt,kb⟩ := k
  exact ⟨.pair p q,fun u ↦ (t u).join (r u),fun u ↦ .pair (h u) (k u),
    (ht.add kt).add (.const 1),hb.maxB kb⟩

theorem comp (h : Fast m x y) (k : Fast m y z) : Fast m x z := by
  obtain ⟨p,t,h,ht,hb⟩ := h
  obtain ⟨q,r,k,kt,kb⟩ := k
  have w := ht.mono fun i ↦ (h i).sized.2.2.2.1
  have b := hb.mono fun i ↦ (h i).sized.2.2.2.2
  exact ⟨.comp p q,fun u ↦ (t u).join (r u),fun u ↦ .comp (h u) (k u),
    (ht.add (w.comp kt)).add (.const 1),
    hb.maxB (((w.enlarge fun _ ↦ Nat.le_add_right ..).add b).comp kb)⟩

theorem post (h : Fast m x y) (k : SP (envOf y) z) : Fast m x z := h.comp (ofSP k)

theorem fst (h : Fast m x (fun i ↦ .pair (y i) (z i))) : Fast m x y :=
  h.post (Run.arg _).fst

theorem snd (h : Fast m x (fun i ↦ .pair (y i) (z i))) : Fast m x z :=
  h.post (Run.arg _).snd

theorem branch {P : Ω → Prop} [DecidablePred P]
    (h : Fast m x (fun u ↦ .bit (decide (P u))))
    (yes : Fast (fun u : {i // P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1))
    (no : Fast (fun u : {i // ¬ P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1)) :
    Fast m x y := by
  obtain ⟨p,s,hs,ht,hb⟩ := h
  obtain ⟨q,b,hf,bt,bw⟩ := yes
  obtain ⟨r,c,hg,ct,cw⟩ := no
  let d := fun u ↦ if t : P u then b ⟨u,t⟩ else c ⟨u,t⟩
  have db : (fun u : {u // P u} ↦ d u.1) = b := by funext u; simp [d,u.2]
  have dc : (fun u : {u // ¬ P u} ↦ d u.1) = c := by funext u; simp [d,u.2]
  refine ⟨.branch p q r,fun u ↦ (s u).join (d u),?_,
    (ht.add (y := fun u ↦ (d u).time) (casesB (P := P) ?_ ?_)).add (.const 1),
    hb.maxB (y := fun u ↦ (d u).bits) (casesB (P := P) ?_ ?_)⟩
  · intro u
    dsimp only
    have hh := hs u
    dsimp only at hh
    by_cases hu : P u
    · rw [decide_eq_true hu] at hh
      rw [show d u = _ from congrFun db ⟨u,hu⟩]
      exact .branchT hh (hf ⟨u,hu⟩)
    rw [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u,hu⟩]
    exact .branchF hh (hg ⟨u,hu⟩)
  · rw [← db] at bt; exact bt
  · rw [← dc] at ct; exact ct
  · rw [← db] at bw; exact bw
  · rw [← dc] at cw; exact cw

end EquationProgram.Fast

namespace EquationProgram.Fast

variable {Ω : Type*} {m N : Ω → ℕ} {x : Ω → Value} {P : Ω → Value → Prop}

theorem call {p : ICode} {d e C : ℕ → ℕ} (hd : Computable d) (he : Computable e)
    (size : PB m (fun u ↦ (x u).words) N)
    (h : ∀ u, Runs p (d (m u)) (e (m u)) (N u) (x u) (P u) (C (m u))) :
    ∃ y, Fast m x y ∧ ∀ u, P u (y u) := by
  choose t y run _ ht hb ok using h
  choose a ha ta ba using fun u ↦ LiteralLift.ofZ (run u)
  have w : PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ N u + (x u).width) :=
    (size.enlarge fun _ ↦ Nat.le_add_right ..).add
      (EquationProgram.Bound.base.mono fun _ ↦ Nat.le_add_left ..)
  exact ⟨y,⟨_,a,ha,size.comp ⟨d,C,hd,fun u ↦ (ta u).trans (ht u)⟩,
    w.comp ⟨e,C,he,fun u ↦ (ba u).trans (hb u)⟩⟩,ok⟩

/-- At a fixed order, taking the largest coefficient over all addition tables
makes bounds independent of the chosen numbering and carrier type. -/
theorem uniform {n : Ω → ℕ} (L : ∀ u, Labelling.{0} (n u))
    (R : Ω → ℕ → Prop) (mono : ∀ u a b, a ≤ b → R u a → R u b)
    (h : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C, ∀ u, ((L u).G ≃+ G) → R u C) :
    ∃ C : ℕ → ℕ, ∀ u, R u (C (L u).m) := by
  let T := fun m ↦ Fin m → Fin m → Fin m
  let Enc := fun (m : ℕ) (t : T m) (u : Ω) ↦
    ∃ e : Fin m ≃ (L u).G, ∀ a b, e (t a b) = e a + e b
  have aux (m) (t : T m) : ∃ c, ∀ u, Enc m t u → R u c := by
    by_cases hv : ∃ v, Enc m t v
    · obtain ⟨v,e,he⟩ := hv
      obtain ⟨c,hc⟩ := h (L v).G
      refine ⟨c,fun u ⟨f,hf⟩ ↦ hc u ⟨f.symm.trans e,?_⟩⟩
      intro a b
      obtain ⟨a,rfl⟩ := f.surjective a
      obtain ⟨b,rfl⟩ := f.surjective b
      simp [← hf,he]
    exact ⟨0,fun u hu ↦ (hv ⟨u,hu⟩).elim⟩
  choose c hc using aux
  refine ⟨fun m ↦ Finset.univ.sup (c m),fun u ↦ ?_⟩
  let e := (L u).e
  let t : T (L u).m := fun a b ↦ e.symm (e a + e b)
  exact mono u _ _ (Finset.le_sup (f := c _) (Finset.mem_univ t))
    (hc _ t u ⟨e,fun _ _ ↦ e.apply_symm_apply _⟩)

end EquationProgram.Fast

namespace EquationProgram.labels

open GroupSFM.Machine.Run GroupSFM.Height

section
def productOrder {G H : Type} {m n : ℕ} (e : Fin m ≃ G) (f : Fin n ≃ H) :
    Fin (m*n) ≃ G × H :=
  finProdFinEquiv.symm.trans (e.prodCongr f)

variable {Ω : Type*} {E : Env Ω} {n m : Ω → ℕ}
  {G H : Ω → Type} {e : ∀ u, Fin (m u) ≃ G u} {f : ∀ u, Fin (n u) ≃ H u}
  {a : ∀ u, G u} {b : ∀ u, H u}

theorem productElement (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) (hb : SP E (fun u ↦ .element (f u) (b u))) :
    SP E (fun u ↦ .element (productOrder (e u) (f u)) (a u,b u)) :=
  hn.packIndex (i := fun u ↦ (e u).symm (a u)) (v := fun u ↦ (f u).symm (b u)) ha hb

theorem indexedElement (e : ∀ u, Fin (m u) ≃ G u)
    {i : ∀ u, Fin (m u)} (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .element (e u) (e u (i u))) :=
  hi.congr fun _ ↦ by simp [Value.element]

variable [∀ u, AddCommGroup (G u)] [∀ u, AddCommGroup (H u)]

theorem productGroup (he : SP E (fun u ↦ .group (e u)))
    (hf : SP E (fun u ↦ .group (f u))) :
    SP E (fun u ↦ .group (productOrder (e u) (f u))) := by
  have hn := hf.snd.len
  have hm := he.snd.len
  have hk := hm.mul hn
  refine (productElement hn he.fst hf.fst).both
    (hk.vec fun _ l hi ↦ (hk.pull l).vec fun _ t hj ↦ ?_)
  have h := t.trans l
  have hi' := hi.pull t
  have hv := hn.pull h
  have hw := hm.pull h
  have he' := he.pull h
  have hf' := hf.pull h
  exact productElement hv
    (he'.plus (indexedElement _ (gridRow hw hv hi')) (indexedElement _ (gridRow hw hv hj)))
    (hf'.plus (indexedElement _ (hv.unpackVertex hw hi')) (indexedElement _ (hv.unpackVertex hw hj)))

end

section
def cyclicOrder (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun i := (i.val : ZMod M)
  invFun a := ⟨a.val,a.val_lt⟩
  left_inv i := Fin.ext (by dsimp; rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv a := ZMod.natCast_zmod_val a

variable {Ω : Type*} {E : Env Ω} {M : Ω → ℕ} [∀ u, NeZero (M u)]

theorem cyclicGroup (hm : SP E (fun u ↦ .idx (M u))) :
    SP E (fun u ↦ .group (cyclicOrder (M u))) := by
  have hz : SP E (fun u ↦ .element (cyclicOrder (M u)) 0) :=
    (zero E).congr fun _ ↦ by simp [Value.element,cyclicOrder]
  refine hz.both (hm.vec fun _ l hi ↦ (hm.pull l).vec fun _ t hj ↦ ?_)
  have hv := (hi.pull t).add hj
  have hd := hm.pull (t.trans l)
  refine ((hv.lt hd).ite hv (hv.sub hd)).congr fun i ↦ ?_
  let a := cyclicOrder _ i.1.2
  let b := cyclicOrder _ i.2
  change _ = Value.idx (a+b).val
  have ha : a.val = i.1.2.val := by
    change ((i.1.2.val : ZMod (M i.1.1))).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.1.2.isLt]
  have hb : b.val = i.2.val := by
    change ((i.2.val : ZMod (M i.1.1))).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.2.isLt]
  rw [← ha,← hb]
  split
  · rw [ZMod.val_add_of_lt ‹_›]
  · rw [ZMod.val_add_of_le (le_of_not_gt ‹_›)]

theorem residue {a : Ω → ℤ} (hs : ∀ u, E.oracle u = silent)
    (hm : SP E (fun u ↦ .idx (M u))) (ha : SP E (fun u ↦ .rat (a u))) :
    ISP E (fun u ↦ .element (cyclicOrder (M u)) (a u : ZMod (M u))) := by
  have hd : SP E (fun u ↦ .rat ((M u : ℤ) : ℚ)) := hm.castQ.congr fun _ ↦ by simp
  have hp (u) : (0 : ℤ) < M u := by exact_mod_cast NeZero.pos (M u)
  refine (((ha.both hd).integer hs).divMod hp).share hs fun D l h ↦ ?_
  have hr : SP D (fun u ↦ .rat (a u : ZMod (M u)).val) := h.snd.congr fun _ ↦ by
    rw [← ZMod.val_intCast,Int.cast_natCast]
  exact (hr.boundedIndex (hm.pull l) (fun _ ↦ (ZMod.val_lt _).le)).integer
    (fun u ↦ (l.oracle u).trans (hs _))

end

def extend {n : ℕ} (L : Labelling.{0} n) (e : OrderedRow n) (M : ℕ) (hp : 0 < M) :
    Labelling.{0} n :=
  letI : NeZero M := ⟨hp.ne'⟩
  ⟨L.m*M,L.G × ZMod M,inferInstance,productOrder L.e (cyclicOrder M),
    fun j ↦ (L.γ j,e.w j),(L.r,e.num)⟩

theorem extend_iff {n M : ℕ} (L : Labelling.{0} n) (e : OrderedRow n) (hp : 0 < M)
    (x : Vec ℤ n) :
    evaluate (extend L e M hp).γ x = (extend L e M hp).r ↔
      evaluate L.γ x = L.r ∧ e.w ⬝ᵥ x ≡ e.num [ZMOD (M : ℤ)] := by
  let _ : NeZero M := ⟨hp.ne'⟩
  change (∑ j, x j • (L.γ j,(e.w j : ZMod M))) = (L.r,(e.num : ZMod M)) ↔ _
  rw [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,← ZMod.intCast_eq_intCast_iff]
  simp [evaluate,dotProduct,zsmul_eq_mul,mul_comm]

section
variable {Ω : Type*} {E : Env Ω} {n M : Ω → ℕ}
  {L : ∀ u, Labelling.{0} (n u)} {e : ∀ u, OrderedRow (n u)}

theorem extendCode (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ (L u).input)) (he : SP E (fun u ↦ (e u).input))
    (hm : SP E (fun u ↦ .idx (M u))) (hp : ∀ u, 0 < M u) :
    ISP E (fun u ↦ (extend (L u) (e u) (M u) (hp u)).input) := by
  let _ : ∀ u, NeZero (M u) := fun u ↦ ⟨(hp u).ne'⟩
  have ht := productGroup ha.labellingGroup (cyclicGroup hm)
  have hy := residue hs hm (a := fun u ↦ (e u).num) he.snd.fst
  have hr := hy.share hs fun D l h ↦ (productElement (hm.pull l)
    (ha.snd.snd.pull l) h).integer (l.silent hs)
  refine (ht.snd.integer hs).pair ((ISP.vec (he.fst.len.integer hs) ?_).pair hr)
  intro D l hi
  have hz := residue (l.silent hs) (hm.pull l) ((he.fst.pull l).entry hi)
  refine hz.share (l.silent hs) fun F r h ↦ ?_
  have hx := ((ha.snd.fst.pull l).get (i := fun i ↦ i.2) hi).pull r
  exact (productElement (hm.pull (r.trans l)) hx h).integer ((r.trans l).silent hs)
end

end EquationProgram.labels

namespace EquationProgram.labels
open EquationProgram.Fast EquationProgram.Bound

def changeBound (D k m : ℕ) := m * D^2 * Λ D k

def modulus (D k m : ℕ) :=
  let E := changeBound D k m
  E * E.factorial

theorem positive {D m : ℕ} (k : ℕ) (hD : 1 ≤ D) (hm : 0 < m) : 0 < modulus D k m :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm (pow_pos hD _)) (Stages.positive_length _ _))
    (Nat.factorial_pos _)

theorem computed (D k : ℕ) : Computable (fun m ↦ m * modulus D k m) := by
  have hf : Primrec Nat.factorial := by
    apply Primrec.of_eq (Primrec.nat_rec₁ (f := fun i a ↦ (i+1)*a) 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd))
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [Nat.factorial_succ,ih]
  have h : Primrec (changeBound D k) := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp Primrec.id (Primrec.const _)) (Primrec.const _)
  exact (Primrec.nat_mul.comp Primrec.id (Primrec.nat_mul.comp h (hf.comp h))).to_comp

theorem factorialCode {Ω : Type*} (m : Ω → ℕ) (D k : ℕ) :
    Fast m (fun i ↦ .idx (m i)) (fun i ↦ .idx (modulus D k (m i))) := by
  let E := fun i ↦ changeBound D k (m i)
  let N := fun i ↦ m i + 1 + (E i).factorial
  let a := fun i ↦ Value.idx (m i)
  have hw : Time N (fun i ↦ (a i).words) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  let F := Certificates.make N a hw
  have hm : SP F a := Run.arg _
  have he : SP F (fun i ↦ .idx (E i)) :=
    (hm.mul (Run.const F (D^2))).mul (Run.const F (Λ D k))
  have hf : SP F (fun i ↦ .idx (E i).factorial) := by
    let s := fun (_ : Ω) j ↦ Value.idx (Nat.factorial j)
    refine he.fold (s := s) (Run.one F) ⟨?_,.const 0⟩ ?_
    · exact (Small.base.add (.const 1)).mono fun i ↦
        Nat.add_le_add_right ((Nat.factorial_le i.2.isLt.le).trans (Nat.le_add_left ..)) _
    exact fun G _ hi hs ↦ ((hi.add (Run.one G)).mul hs).congr fun _ ↦ by
      simp only [s,Nat.factorial_succ]
  obtain ⟨p,t,run,ht,e,hb⟩ := (he.mul hf).integer fun _ ↦ rfl
  have hn : PB m (fun i ↦ (a i).words) N :=
    base.add (param fun j ↦ (changeBound D k j).factorial)
  refine ⟨p,t,run,hn.comp (ofTime ht),?_⟩
  exact (hn.enlarge (fun _ ↦ Nat.le_add_right ..)).comp ⟨fun _ ↦ e,fun _ ↦ 1,.const _,fun i ↦ by
    rw [one_mul]; exact hb i 0 le_rfl⟩

theorem lastModuli (D k m : ℕ) : ∃ M : Fin (k+1) → ℕ,
    Moduli D m M ∧ M (Fin.last k) = modulus D k m := by
  suffices h : ∀ j : ℕ, ∃ M : Fin j → ℕ, Moduli D m M by
    obtain ⟨M,hm⟩ := h (k+1)
    refine ⟨M,hm,?_⟩
    rw [hm]
    have he : (Finset.univ.filter (fun i ↦ Fin.last k < i)) = ∅ := by
      ext i; simp [not_lt_of_ge (Fin.le_last i)]
    simp only [he,Finset.prod_empty,mul_one,Fin.val_last,modulus,changeBound]
  intro j
  induction j generalizing m with
  | zero => exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩
  | succ j ih =>
    let b := modulus D j m
    obtain ⟨M,h⟩ := ih (m*b)
    let A := Fin.lastCases (motive := fun _ ↦ ℕ) b M
    refine ⟨A,?_⟩
    intro i
    rw [Finset.prod_filter,Fin.prod_univ_castSucc]
    cases i using Fin.lastCases with
    | last =>
      simp [A,b,not_lt_of_ge (Fin.le_last _),modulus,changeBound]
    | cast i =>
      have eq : m * ((∏ l : Fin j, if i < l then M l else 1) * b) =
          m*b * ∏ l with i < l, M l := by rw [Finset.prod_filter]; ring
      simpa only [A,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.castSucc_lt_last,ite_true,
        Fin.castSucc_lt_castSucc_iff,Fin.val_castSucc,eq] using h i

end EquationProgram.labels

namespace EquationProgram.Fast
open EquationProgram.Bound
theorem size_le (I : Center.Data) : I.size ≤ I.input.words := by
  simp only [Center.Data.size,Center.Data.input,Labelling.input,Value.fixedTable,Value.integerMatrix,
    Value.fractions,Value.integerVector,Value.rats_words,Value.words]
  omega

theorem runMono {p : ICode} {d e n : ℕ} {x : Value} {P : Value → Prop}
    {a b : ℕ} (h : a ≤ b) (r : Runs p d e n x P a) : Runs p d e n x P b := by
  obtain ⟨t,y,he,hc,ht,hb,hy⟩ := r
  exact ⟨t,y,he,hc,ht.trans (Nat.mul_le_mul_right _ h),
    hb.trans (Nat.mul_le_mul_right _ h),hy⟩

theorem tuCall {Ω : Type*} (I : Ω → Center.Data) (tu : ∀ u, TotallyUnimodular (I u).sys.T) :
    ∃ a : ∀ u, Answer (I u).n,
      Fast (fun u ↦ (I u).L.m) (fun u ↦ (I u).input) (fun u ↦ .ipAnswer (a u)) ∧
      ∀ u, (I u).problem.Correct (a u) := by
  obtain ⟨p,d,e,hd,he,h⟩ := tuOptimization
  let P := fun u y ↦ ∃ a, y = Value.ipAnswer a ∧ (I u).problem.Correct a
  obtain ⟨C,hC⟩ := uniform (fun u ↦ (I u).L)
    (fun u c ↦ Runs p (d (I u).L.m) (e (I u).L.m) (I u).size (I u).input (P u) c)
    (fun _ _ _ h ↦ runMono h) (by
      intro G _ _
      obtain ⟨C,hC⟩ := h G
      exact ⟨C,fun u iso ↦ hC (I u) iso (tu u)⟩)
  obtain ⟨y,hy,ok⟩ := call (m := fun u ↦ (I u).L.m) (C := C) (N := fun u ↦ (I u).size)
    (x := fun u ↦ (I u).input) (P := P) hd he (base.mono fun u ↦ size_le _) hC
  choose a ha valid using ok
  exact ⟨a,hy.congr ha,valid⟩

end EquationProgram.Fast

end GroupOptimization.GroupConstrainedIP
