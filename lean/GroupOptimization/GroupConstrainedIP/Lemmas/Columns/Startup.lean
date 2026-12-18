import GroupOptimization.Minimization.Seed.Tables
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.ILift
import GroupOptimization.Minimization.Seed.Counter
import GroupOptimization.Minimization.Seed.Silent
import GroupOptimization.Minimization.Seed.Integer

namespace GroupOptimization.GroupSFM.Machine.Seed.Integral

open GroupOptimization.GroupSFM.Machine.Seed.Euclidean (integer_sized)

variable {Ω : Type*} {N : Ω → ℕ} {P : Ω → ℕ → Prop} {src a b : Ω → Value}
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

theorem noCalls {p : ICode} {x y : Value} {a : Cost} (h : IExec p x a y) : a.silent := by
  induction h with
  | rational he => exact noQueries he
  | divide => exact ⟨rfl, rfl⟩
  | pair _ _ h k | comp _ _ h k | branchT _ _ h k | branchF _ _ h k => exact h.join k
  | tab _ _ h k => exact h.join (Cost.silent.many k)
  | loop _ _ _ h k l => exact h.join (k.join (Cost.silent.many l))

theorem start {z : Ω → Value} (hp : ∀ u, 0 < n u)
    (h : Fits N P (fun u ↦ (a u).pair ((Value.vec (n u) (f u)).pair (z u)))) :
    Runs N P (fun u ↦ (a u).pair ((Value.vec (n u) (f u)).pair (z u))) (.rational prepare)
      (fun u ↦ .pair (seed false) ((a u).pair ((Value.vec (n u) (f u)).pair (z u)))) := by
  choose t ht hw hb _ using fun u ↦ prepare_short (o := silent) (x := a u)
    (v := f u) (z := z u) (hp u) le_rfl le_rfl
  refine ⟨t,fun u ↦ .rational (ht u), ?_,h.2.mono hb⟩
  exact ((((Small.const 6).mul h.1).add (.const 52)).mul
    ((((Small.const 8).mul h.1).add (.const 80)).pow 2)).mono hw

variable {E : Env Ω}

theorem simulated (h : ISP E a) :
    ∃ p, Runs E.N E.pre (fun u ↦ .pair (seed true) (E.src u)) p a := by
  obtain ⟨q,t,ht,hw,hb⟩ := h
  choose s he hs sb _ using fun u ↦ simulate (ht u) (le_max_right (t u).bits 3)
    le_rfl (le_max_left _ _)
  refine ⟨_,s,he,?_,(hb.max (.const 3)).mono sb⟩
  exact (hw.mul ((Small.const 64).mul ((((Small.const 8).mul hw).add (.const 80)).pow 2))).mono
    fun u ↦ le_trans (Nat.le_add_right ..) (hs u)

theorem discrete (hs : ∀ u, E.oracle u = silent) (h : Seed.SP E a) :
    ∃ p, Runs E.N E.pre (fun u ↦ .pair (seed false) (E.src u)) p a := by
  obtain ⟨q,t,ht,hf,_⟩ := h
  have hh (u) : Trace silent false q (E.src u) (t u) (a u) := hs u ▸ ht u
  choose s he hw hb hh' using fun u ↦ (hh u).simulate (le_max_right (t u).bits 3)
    le_rfl (le_max_left _ _)
  have hb' := hf.bits.restrict (Q := E.pre) fun u B h ↦
    ⟨h, (hh' u).symm.trans (noQueries (he u)).2 |>.le.trans (Nat.zero_le _)⟩
  refine ⟨.rational q,s,fun u ↦ .rational (he u),?_,(hb'.max (.const 3)).mono hb⟩
  exact (hf.time.mul ((Small.const 64).mul
    ((((Small.const 8).mul hf.time).add (.const 80)).pow 2))).mono
    fun u ↦ le_trans (Nat.le_add_right ..) (hw u)

variable {C : Ω → Prop} [DecidablePred C]

private theorem by_parts {N z : Ω → ℕ}
    (h : Small (fun u : {u // C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1))
    (k : Small (fun u : {u // ¬ C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1)) :
    Small N P z := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨max d e, fun u B t ↦ ?_⟩
  by_cases hu : C u
  · exact (hd ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (he ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem split (h : Runs E.N E.pre src p (fun u ↦ .bit (decide (C u))))
    (yes : ∃ q, Runs (E.on C).N (E.on C).pre (fun u ↦ src u.1) q (fun u ↦ a u.1))
    (no : ∃ r, Runs (E.on fun u ↦ ¬ C u).N (E.on fun u ↦ ¬ C u).pre
      (fun u ↦ src u.1) r (fun u ↦ a u.1)) :
    ∃ q, Runs E.N E.pre src q a := by
  obtain ⟨s,he,ht,hw⟩ := h
  obtain ⟨q,b,hf,bt,bw⟩ := yes
  obtain ⟨r,c,hg,ct,cw⟩ := no
  let d := fun u ↦ if t : C u then b ⟨u, t⟩ else c ⟨u, t⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := by
    funext u
    simp [d, u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := by
    funext u
    simp [d, u.2]
  have td : Time E.N (fun u ↦ (d u).time) := by
    apply by_parts (C := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have wd : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply by_parts (C := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨.branch p q r,fun u ↦ (s u).join (d u),?_,(ht.add td).add (.const 1),hw.max wd⟩
  intro u
  change IExec _ _ ((s u).join (d u)) _
  have hh := he u
  by_cases hu : C u
  · simp only [decide_eq_true hu] at hh
    rw [show d u = _ from congrFun db ⟨u, hu⟩]
    exact .branchT hh (hf ⟨u, hu⟩)
  · simp only [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u, hu⟩]
    exact .branchF hh (hg ⟨u, hu⟩)

end GroupOptimization.GroupSFM.Machine.Seed.Integral
