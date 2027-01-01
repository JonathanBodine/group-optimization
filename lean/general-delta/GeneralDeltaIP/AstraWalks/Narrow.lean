import GeneralDeltaIP.AstraWalks.Crawl

/-! # Select consecutive rows starting in the right direction and a subsequence of columns -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

variable {R W : ℕ} {u v : Cell R W}


structure Narrow (r w R W : ℕ) where
  row : Fin r ↪o Fin R
  col : Fin w ↪o Fin W
  adj : ∀ i j, i.val+1 = j.val → (row i).val+1 = (row j).val
  even : ∀ i, (row i).val % 2 = i.val % 2

namespace Narrow

variable (N : Narrow r w R W)

def put (a : Cell r w) : Cell R W := (N.row a.1,N.col a.2)

theorem inj : Function.Injective N.put := fun _ _ e ↦
  Prod.ext (N.row.injective (congrArg Prod.fst e)) (N.col.injective (congrArg Prod.snd e))

def InSpan (a d : Cell r w) (u : Cell R W) :=
  u.1 = N.row a.1 ∧
    if a.1.val % 2 = 0 then N.col a.2 ≤ u.2 ∧ u.2 ≤ N.col d.2
    else N.col d.2 ≤ u.2 ∧ u.2 ≤ N.col a.2

def Along (a d : Cell r w) (u v : Cell R W) :=
  N.InSpan a d u ∧ N.InSpan a d v ∧
    (u = v → u ≠ N.put a ∧ u ≠ N.put d)

def Retains (a d : Cell r w) (u v : Cell R W) :=
  (a = d ∧ u = N.put a ∧ v = N.put d) ∨
    (a.Down d ∧ u = N.put a ∧ v = N.put d) ∨
    (a.Across d ∧ N.Along a d u v)

variable {N}

theorem row_le {x y : Fin w} {i : Fin W}
    (l : N.col x ≤ i) (h : i ≤ N.col y) : x ≤ y := N.col.le_iff_le.mp (l.trans h)

theorem picked (t : a.Across d) (g : N.InSpan a d (N.put e)) : e = a ∨ e = d := by
  obtain ⟨u,v⟩ := g
  have m : e.1 = a.1 := N.row.injective u
  have h := t.1
  have p := t.2
  change Prod.mk e.1 e.2 = _ ∨ Prod.mk e.1 e.2 = _
  suffices e.2 = a.2 ∨ e.2 = d.2 from this.imp (Prod.ext m) (Prod.ext (m.trans h))
  split at v <;> rename_i z <;> simp only [put,z,↓reduceIte] at p v <;> have := row_le v.1 v.2 <;>
    simp only [OrderEmbedding.le_iff_le] at v <;> omega

theorem Along.excludes (t : a.Across d) (g : N.Along a d u v) (eq : u = v) (i : Cell r w) :
    u ≠ N.put i := by
  rintro rfl
  rcases picked t g.1 with rfl|rfl
  · exact (g.2.2 eq).1 rfl
  exact (g.2.2 eq).2 rfl

theorem overlapping (t : a.Across d) (p : e.Across j)
    (l : N.Along a d u v) (g : N.Along e j u v) : a = e ∧ d = j := by
  have m := N.row.injective (l.1.1.symm.trans g.1.1)
  have a₁ := t.1
  have e₁ := p.1
  have t' := t.2
  have p' := p.2
  have x := l.1.2
  have y := g.1.2
  have x' := l.2.1.2
  have y' := g.2.1.2
  have no : u ≠ v ∨ u ≠ N.put a ∧ u ≠ N.put d := or_iff_not_imp_left.mpr (by
    simpa using l.2.2)
  have zz (z : Cell r w) (h : z.1 = a.1) (r : u.2 = N.col z.2) (s : v.2 = N.col z.2) :
      False := by
    have q : u = N.put z := Prod.ext (l.1.1.trans (congrArg N.row h.symm)) r
    have k : v = N.put z := Prod.ext (l.2.1.1.trans (congrArg N.row h.symm)) s
    exact l.excludes t (q.trans k.symm) z q
  have neq (i k : Cell r w) (h : i.1 = a.1) (x : u.2 ≤ N.col i.2) (x' : v.2 ≤ N.col i.2)
      (y : N.col k.2 ≤ u.2) (y' : N.col k.2 ≤ v.2) : k.2 < i.2 := by
    refine lt_of_le_of_ne (row_le y x) ?_
    intro eq
    rw [eq] at y y'
    exact zz _ h (x.antisymm y) (x'.antisymm y')
  refine ⟨Prod.ext m ?_,Prod.ext (a₁.symm.trans (m.trans e₁)) ?_⟩ <;>
    rw [← m] at y y' p' <;> by_cases h : a.1.val % 2 = 0 <;>
    simp only [h,↓reduceIte] at x y x' y' t' p'
  all_goals first
    | have := neq d e a₁.symm x.2 x'.2 y.1 y'.1
      have := neq j a (e₁.symm.trans m.symm) y.2 y'.2 x.1 x'.1
      omega
    | have := neq a j rfl x.2 x'.2 y.1 y'.1
      have := neq e d m.symm y.2 y'.2 x.1 x'.1
      omega

theorem Retains.unique (l : N.Retains a d u v) (g : N.Retains e j u v) : a = e ∧ d = j := by
  have q {i j : Cell r w} (h : i.Down j) : (N.put i).1 ≠ (N.put j).1 :=
    N.row.injective.ne (by have := h.1; omega)
  rcases l with ⟨rfl,rfl,rfl⟩|⟨a,rfl,rfl⟩|⟨a,l⟩ <;>
    rcases g with ⟨e,b,c⟩|⟨e,b,c⟩|⟨e,g⟩
  all_goals first
    | exact ⟨N.inj b,N.inj c⟩
    | exact (g.excludes e rfl _ rfl).elim
    | exact (q a (g.1.1.trans g.2.1.1.symm)).elim
    | subst u v; subst j; exact (l.excludes a rfl _ rfl).elim
    | subst u v; exact (q e (l.1.1.trans l.2.1.1.symm)).elim
    | exact overlapping a e l g

end Narrow
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
