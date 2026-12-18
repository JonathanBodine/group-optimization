import GroupOptimization.CongruencySubmodular.Data.CongruenceData
import GroupOptimization.Minimization.Seed.Integer

noncomputable section

namespace GroupOptimization.CongruencySubmodular.Congruences

open GroupSFM GroupSFM.Machine Seed Seed.Euclidean

variable {k : ℕ} (M : Moduli k) (e : Fin (Fintype.card (Residue M)) ≃ Residue M)

def digits (r : Residue M) : Fin k → ℚ := fun i ↦ (r i).val

def lookup := Tuple.table (digits M ∘ e)

theorem lookup_runs {A : Type} {N : A → ℕ} {P : A → ℕ → Prop} (r : A → Residue M) :
    Runs N P (fun u ↦ .pair (lookup M e) (Tuple.row (digits M (r u))))
      (.rational .residueIndex) (fun u ↦ .groupIndex e (r u)) := by
  have hinj : Function.Injective (digits M) := by
    intro x y he
    funext i
    apply ZMod.val_injective
    exact_mod_cast (show ((x i).val : ℚ) = (y i).val from congrFun he i)
  have run (z : Residue M) :
      Tuple.Gives (.pair (lookup M e) (Tuple.row (digits M z))) .residueIndex (.groupIndex e z) := by
    have h := Tuple.index (hinj.comp e.injective) (e.symm z)
    simpa only [lookup,Value.groupIndex,Function.comp_apply, Equiv.apply_symm_apply] using h
  choose t ht using run
  refine ⟨fun u ↦ t (r u), fun u ↦ .rational (ht _), ?_, ?_⟩
  · exact (Small.const (Finset.univ.sup fun z ↦ (t z).time)).mono fun u ↦
      Finset.le_sup (f := fun z ↦ (t z).time) (Finset.mem_univ (r u))
  · exact (Small.const (Finset.univ.sup fun z ↦ (t z).bits)).mono fun u ↦
      Finset.le_sup (f := fun z ↦ (t z).bits) (Finset.mem_univ (r u))

def column (a : Fin k → ℤ) := Value.vec k fun i ↦ .integerPair (a i) (M.q i)

def label (a : Fin k → ℤ) : Residue M := fun i ↦ a i

theorem reduce_entry {A : Type} {N : A → ℕ} {P : A → ℕ → Prop}
    (a : A → ℤ) (q : A → ℕ) (pos : ∀ u, 0 < q u) {x : A → Value} {p : ICode}
    (h : Runs N P x p (fun u ↦ .integerPair (a u) (q u))) :
    Runs N P x ((p.comp .divide).comp (.rational (.prim .snd)))
      (fun u ↦ .rat ((a u : ZMod (q u)).val)) := by
  have hb (u : A) : 0 < (q u : ℤ) := by exact_mod_cast pos u
  let y := fun u ↦ Value.integerPair (a u / q u) (a u % q u)
  have hy : Fits N P y := ⟨.const 3, h.out.2.mono fun u ↦ division_width (hb u)⟩
  have hd := h.comp (h.out.step hy (p := .divide) fun u ↦ .divide (hb u) rfl rfl)
  let inst (u : A) : NeZero (q u) := ⟨(pos u).ne'⟩
  simpa only [y, Value.integerPair, ← ZMod.val_intCast, Int.cast_natCast] using hd.comp hy.second

theorem reduce_column {A : Type} {N : A → ℕ} {P : A → ℕ → Prop}
    (a : A → Fin k → ℤ) (h : Fits N P (fun u ↦ column M (a u))) :
    let get := ICode.rational (.prim .get)
    let op := ICode.tab (.rational (.prim .len)) ((get.comp .divide).comp (.rational (.prim .snd)))
    Runs N P (fun u ↦ column M (a u)) op (fun u ↦ Tuple.row (digits M (label M (a u)))) := by
  have count := h.prim (b := fun _ ↦ .idx k) .len .len (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine count.tab h fun w ↦ ?_
  refine reduce_entry (A := Steps (fun _ : A ↦ k)) (fun i ↦ a i.1 i.2) (fun i ↦ M.q i.2) (fun i ↦ M.pos i.2) ?_
  exact w.prim .get .get (fun i ↦ by simp [column,WithLiterals.Prim.eval])
    (fun i ↦ by simp [column,Prim.eval])

structure Case (M : Moduli k) where
  n : ℕ
  D : Description n
  f : Finset (Fin n) → ℚ
  sub : SubmodularOn D.family f
  coef : Fin k → Fin n → ℤ
  allowed : Finset (Residue M)

namespace Case
variable {M} (I : Case M)

def dim := I.n + I.D.arcs.length

def pres : Presentation (Fin I.n) := ⟨false,I.D.required,I.D.excluded,I.D.arcs⟩

theorem family : I.pres.family = I.D.family := by
  ext X
  simp [pres, Presentation.Closed, Description.family]

def labels (v : Fin I.n) := label M (fun j ↦ I.coef j v)

def targets := Value.vec (Fintype.card (Residue M)) fun j ↦ .bit (decide (e j ∈ I.allowed))

def aux := Value.pair I.D.input (.pair (.fixedTable e) (I.targets e))

def src := input M e I.D I.coef I.allowed

def reduced := Value.pair (.labels e I.labels) (I.aux e)

def budget (B : ℕ) := (I.src e).width ≤ B

variable (M)

theorem fit : Fits (dim (M := M)) (budget e) (src e) := by
  have hn : Time (dim (M := M)) n := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have ha : Time (dim (M := M)) (fun u ↦ u.D.arcs.length) :=
    Small.base.mono fun _ ↦ Nat.le_add_left ..
  have ht := hn.presentation (d := pres) ha
  have hd : Time (dim (M := M)) (fun u ↦ u.D.input.words) := ht.mono fun u ↦ by
    change u.D.input.words ≤ (Value.pair (.bit false) u.D.input).words
    simp [Value.words]
    omega
  let m := Fintype.card (Residue M)
  have hv := (((Small.const (k*3+k+1)).mul hn).add hn).add (.const 1)
  have htgt : Time (dim (M := M)) (fun u ↦ (u.targets e).words) := by
    simpa [targets,Value.words,m] using (Small.const (m+m+1) : Time (dim (M := M)) _)
  have haux := (hd.add (((Small.const (Value.fixedTable e).words).add htgt).add (.const 1))).add (.const 1)
  refine ⟨?_, Small.budget fun _ _ h ↦ h⟩
  have hc : Time (dim (M := M)) (fun u ↦ (Value.vec u.n fun v ↦
      column M (fun i ↦ u.coef i v)).words) := by
    simpa [column, Value.words, Value.integerPair, Nat.mul_comm] using hv
  exact ((Small.const (lookup M e).words).add ((hc.add haux).add (.const 1))).add (.const 1)

theorem reduction : Runs (dim (M := M)) (budget e) (src e) reduce (reduced e) := by
  have h := fit M e
  have cols := h.second.comp h.second.out.first
  refine Runs.pair (cols.length.tab h ?_) (h.second.comp h.second.out.second)
  intro _ x
  have snd := x.first.out.second
  have c := x.first.comp (snd.comp snd.out.first)
  have hcol := c.get (i := fun i ↦ i.2) x.second
  have tuple := hcol.comp (reduce_column M (fun (i : Steps (n (M := M))) j ↦ i.1.coef j i.2) hcol.out)
  exact ((x.first.comp x.first.out.first).pair tuple).comp
    (lookup_runs M e (fun i : Steps (n (M := M)) ↦ i.1.labels i.2))

end Case
end GroupOptimization.CongruencySubmodular.Congruences
