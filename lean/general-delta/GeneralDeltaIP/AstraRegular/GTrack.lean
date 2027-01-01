import GeneralDeltaIP.AstraRegular.GPaths

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

/-! # Proper terminal paths and loose ends

We use the exposure argument of Chudnovsky, Geelen, Gerards, Goddyn, Lohman
and Seymour, *Packing non-zero A-paths in group-labelled graphs*, Combinatorica
26 (2006), 521–532, doi:10.1007/s00493-006-0030-1, especially Lemmas 4.1
and 5.1. The exchange proof uses a 0/1 edge cost and two loose ends only. -/

structure Track (G : Net Γ V) (w : Cost Γ V) where
  x : V
  y : V
  gain : Γ
  S : Set V
  bill : ℕ
  trip : Trip G w x y gain S bill

structure Marked (D A : Set V) (t : Track G w) : Prop where
  sub : t.S ⊆ D
  start : t.x ∈ A
  only : ∀ u ∈ A, u ∈ t.S → u = t.x ∨ u = t.y

structure Matched (D A : Set V) (p : V → Γ) (t : Track G w) : Prop extends Marked D A t where
  finish : t.y ∈ A
  diff : p t.x + t.gain ≠ p t.y

structure Loose (D A : Set V) (p : V → Γ) (a : V × Γ) (t : Track G w) : Prop where
  sub : t.S ⊆ D
  start : t.x ∈ A
  only : ∀ u ∈ A, u ∈ t.S → u = t.x
  tip : t.y = a.1
  value : p t.x + t.gain = a.2

structure Pack (G : Net Γ V) (w : Cost Γ V) (D A : Set V) (p : V → Γ) (k : ℕ) where
  path : Fin k → Track G w
  good : ∀ i, Matched D A p (path i)
  sep : Pairwise (fun i j ↦ Disjoint (path i).S (path j).S)

def Pack.Free (P : Pack G w D A p k) (S : Set V) := ∀ i, Disjoint S (P.path i).S

def Exposed (G : Net Γ V) (D A : Set V) (p : V → Γ) (k : ℕ) (a : V × Γ) :=
  ∃ (P : Pack G 0 D A p k) (t : Track G 0), Loose D A p a t ∧ P.Free t.S

def Joint (G : Net Γ V) (D A : Set V) (p : V → Γ) (k : ℕ) (a b : V × Γ) :=
  ∃ (P : Pack G 0 D A p k) (t u : Track G 0), Loose D A p a t ∧ P.Free t.S ∧
    Loose D A p b u ∧ P.Free u.S ∧ Disjoint t.S u.S

def MaximalPack (G : Net Γ V) (D A : Set V) (p : V → Γ) (k : ℕ) :=
  IsEmpty (Pack G 0 D A p (k+1))

theorem Joint.symm (h : Joint G D A p k a b) : Joint G D A p k b a := by
  obtain ⟨P,t,u,ht,ft,hu,fu,h⟩ := h
  exact ⟨P,u,t,hu,fu,ht,ft,h.symm⟩

variable {t : Track G w}

theorem Matched.ne (h : Matched D A p t) : t.x ≠ t.y := by
  intro e
  exact h.diff (by rw [(t.trip.same e).1, add_zero, e])

def Track.recost (t : Track G w) (v : Cost Γ V) : Track G v :=
  ⟨t.x,t.y,t.gain,t.S,_,(t.trip.recost v).choose_spec⟩

theorem Matched.recost (h : Matched D A p t) (v : Cost Γ V) : Matched D A p (t.recost v) :=
  ⟨⟨h.sub,h.start,h.only⟩,h.finish,h.diff⟩

theorem Loose.recost (h : Loose D A p a t) (v : Cost Γ V) : Loose D A p a (t.recost v) :=
  ⟨h.sub,h.start,h.only,h.tip,h.value⟩

def Pack.recost (P : Pack G w D A p k) (v : Cost Γ V) : Pack G v D A p k :=
  ⟨fun i ↦ (P.path i).recost v, fun i ↦ (P.good i).recost v, fun _ _ h ↦ P.sep h⟩

def Pack.add (P : Pack G w D A p k) (ht : Matched D A p t) (ft : P.Free t.S) :
    Pack G w D A p (k+1) where
  path := Fin.cons t P.path
  good := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using ht
    | succ i => simpa using P.good i
  sep := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢
    · exact ft _
    · exact (ft _).symm
    · exact P.sep h

theorem MaximalPack.full (m : MaximalPack G D A p k) (P : Pack G w D A p k)
    (ht : Matched D A p t) (ft : P.Free t.S) : False :=
  m.false ((P.add ht ft).recost 0)

def Pack.used (P : Pack G w D A p k) := ⋃ i, (P.path i).S

theorem Pack.card (P : Pack G w D A p k) : (P.used ∩ A).ncard = 2*k := by
  let f : Fin k × Bool → V := fun (i,b) ↦ if b then (P.path i).x else (P.path i).y
  have h (i : Fin k) (b : Bool) : f (i,b) ∈ (P.path i).S ∩ A := by
    cases b
    · exact ⟨(P.path i).trip.right,(P.good i).finish⟩
    · exact ⟨(P.path i).trip.left,(P.good i).start⟩
  have hi : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    by_cases eq : i = j
    · subst j
      cases b <;> cases c <;> simp [f,(P.good i).ne,(P.good i).ne.symm] at e ⊢
    exact False.elim (Set.disjoint_left.mp (P.sep eq) (h i b).1 (e.symm ▸ (h j c).1))
  have eq : P.used ∩ A = Set.range f := by
    ext x
    constructor
    · rintro ⟨hx,hA⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      rcases (P.good i).only _ hA hi with e|e
      · exact ⟨(i,true),e.symm⟩
      · exact ⟨(i,false),e.symm⟩
    · rintro ⟨⟨i,b⟩,rfl⟩
      exact ⟨Set.mem_iUnion.mpr ⟨i,(h i b).1⟩,(h i b).2⟩
  rw [eq, Set.ncard_range_of_injective hi]
  simp [Nat.card_eq_fintype_card, mul_comm]

theorem Pack.free_iff (P : Pack G w D A p k) (S : Set V) :
    P.Free S ↔ Disjoint S P.used := by simp [Pack.Free, Pack.used, Set.disjoint_iUnion_right]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
