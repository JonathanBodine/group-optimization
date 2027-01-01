import GeneralDeltaChallenges.AstraWalksBalance
import GroupOptimization.Minimization.CandidatePrograms

/-! # Encoding small cuts by their boundary and an incident component -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


def ends (d : Dart V) (x y : V) :=
  x = d.tail.1 ∧ y = d.head.1 ∨ y = d.tail.1 ∧ x = d.head.1

def Adj (f : I → Dart V) (x y : V) := ∃ i, ends (f i) x y

theorem adj_symm : Std.Symm (Adj f) := by
  constructor
  rintro x y ⟨i,h⟩
  exact ⟨i,h.symm⟩

variable [Fintype V]

def root (R : V → V → Prop) (r : V → ℕ) (v : V) : ℕ :=
  Finset.min' ((univ.filter (ReflTransGen R v)).image r)
    ⟨r v,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,.refl⟩,rfl⟩⟩

theorem root_path (R : V → V → Prop) (r : V → ℕ) (v : V) :
    ∃ x, ReflTransGen R v x ∧ r x = root R r v := by
  obtain ⟨x,m,e⟩ := mem_image.mp (min'_mem _ (show
    ((univ.filter (ReflTransGen R v)).image r).Nonempty from
    ⟨r v,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,.refl⟩,rfl⟩⟩))
  exact ⟨x,(mem_filter.mp m).2,e⟩

theorem root_le {R : V → V → Prop} (r : V → ℕ) {x y} (h : ReflTransGen R x y) :
    root R r x ≤ r y := min'_le _ _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

theorem root_lt {R : V → V → Prop} (r : V → ℕ) (x y : V) :
    root R r x < root R r y ↔ ∃ i, ReflTransGen R x i ∧
      ∀ j, ReflTransGen R y j → r i < r j := by
  obtain ⟨i,m,e⟩ := root_path R r x
  obtain ⟨j,n,d⟩ := root_path R r y
  exact ⟨fun h ↦ ⟨i,m,fun _ g ↦ by rw [e]; exact h.trans_le (root_le r g)⟩,
    fun ⟨_,a,b⟩ ↦ (root_le r a).trans_lt ((b j n).trans_eq d)⟩

omit [Fintype V] in
theorem rev {R : V → V → Prop} (s : Std.Symm R) {x y : V}
    (h : ReflTransGen R x y) : ReflTransGen R y x := by
  induction h with
  | refl => exact .refl
  | tail _ a ih => exact ih.head (s.symm _ _ a)

theorem root_eq {R : V → V → Prop} (s : Std.Symm R) {r : V → ℕ}
    (h : Function.Injective r) {x y} :
    root R r x = root R r y ↔ ReflTransGen R x y := by
  obtain ⟨i,m,e⟩ := root_path R r x
  obtain ⟨j,n,d⟩ := root_path R r y
  constructor
  · intro eq
    obtain rfl := h (e.trans (eq.trans d.symm))
    exact m.trans (rev s n)
  intro a
  exact le_antisymm ((root_le r (a.trans n)).trans_eq d)
    ((root_le r ((rev s a).trans m)).trans_eq e)

def part (F : Fin m → Dart (Fin n)) := root (Adj F) Fin.val

theorem same {x y} : part F x = part F y ↔ ReflTransGen (Adj F) x y :=
  root_eq adj_symm Fin.val_injective

def boundary (F : Fin m → Dart (Fin n)) (S : Finset (Fin n)) :=
  univ.filter fun i ↦ ¬ ((F i).tail.1 ∈ S ↔ (F i).head.1 ∈ S)

def Step (F : Fin m → Dart (Fin n)) (C : Finset (Fin m)) (x y : State (Fin n)) :=
  ∃ i, ends (F i) x.1 y.1 ∧ (x.2 ≠ y.2 ↔ i ∈ C)

def decode (F : Fin m → Dart (Fin n)) (v : Fin n) (C : Finset (Fin m)) :=
  univ.filter fun x ↦ part F x < part F v ∨ ReflTransGen (Step F C) (v,true) (x,true)

theorem encoded (S : Finset (Fin n)) {i x y} (e : ends (F i) x y) :
    (decide (x ∈ S) ≠ decide (y ∈ S)) ↔ i ∈ boundary F S := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [boundary,iff_comm]

theorem lifted (S : Finset (Fin n)) {v x} (h : ReflTransGen (Adj F) v x) :
    ReflTransGen (Step F (boundary F S)) (v,decide (v ∈ S)) (x,decide (x ∈ S)) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨i,g⟩ := e
    exact ih.tail ⟨i,g,encoded S g⟩

theorem lifted_mem (S : Finset (Fin n)) {v x : State (Fin n)}
    (h : ReflTransGen (Step F (boundary F S)) v x) (h' : v.2 = decide (v.1 ∈ S)) :
    ReflTransGen (Adj F) v.1 x.1 ∧ x.2 = decide (x.1 ∈ S) := by
  induction h with
  | refl => exact ⟨.refl,h'⟩
  | tail _ e ih =>
    obtain ⟨i,g,t⟩ := e
    refine ⟨ih.1.tail ⟨i,g⟩,?_⟩
    rw [ih.2,← encoded S g] at t
    exact (show ∀ a b c : Bool, (a ≠ b ↔ a ≠ c) → b = c by decide) _ _ _ t

def score (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (x : Fin n) :=
  toLex (part F x,r x)

def down (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (v : Fin n) :=
  univ.filter fun x ↦ score F r x ≤ score F r v

theorem down_mem {r : Fin n → ℕ} {v x : Fin n} :
    x ∈ down F r v ↔ part F x < part F v ∨ part F x = part F v ∧ r x ≤ r v := by
  simp [down,score,Prod.Lex.le_iff]

theorem down_decode (r : Fin n → ℕ) (v : Fin n) :
    decode F v (boundary F (down F r v)) = down F r v := by
  have m : v ∈ down F r v := by simp [down]
  ext x
  rw [decode,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro (l|l)
    · exact down_mem.mpr (Or.inl l)
    have u := (lifted_mem _ l (by simp [m])).2
    simpa using u.symm
  intro p
  rcases down_mem.mp p with e|⟨e,_⟩
  · exact Or.inl e
  exact Or.inr (by simpa [m,p] using lifted (down F r v) (same.mp e.symm))

theorem down_width {r : Fin n → ℕ} (h : Width F univ r w) (v : Fin n) :
    (boundary F (down F r v)).card ≤ w := by
  refine (card_le_card ?_).trans (h.2 (r v+1))
  intro i hi
  have e : part F (F i).tail.1 = part F (F i).head.1 :=
    same.mpr (.single ⟨i,Or.inl ⟨rfl,rfl⟩⟩)
  have t := (mem_filter.mp hi).2
  rw [down_mem,down_mem,e] at t
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold crosses
  omega

open GroupSFM

def options (F : Fin m → Dart (Fin n)) (w : ℕ) : List (Finset (Fin n)) :=
  ∅ :: ((List.finRange n).product (choices (List.finRange m) w)).map
    (fun p ↦ decode F p.1 p.2)

theorem down_option {r : Fin n → ℕ} (h : Width F univ r w) (v : Fin n) :
    down F r v ∈ options F w := by
  refine List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨(v,boundary F (down F r v)),?_,down_decode r v⟩))
  exact List.mem_product.mpr ⟨by simp,mem_choices (by simp) (down_width h v)⟩

end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

