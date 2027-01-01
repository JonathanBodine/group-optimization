import GeneralDeltaChallenges.AstraWalksEdits
import GeneralDeltaIP.AstraWalks.Offenders
import GeneralDeltaIP.AstraWalks.Prefixes

/-! # An unswitchable set or a word in a bad interval -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


variable {S T : Finset I} {σ : V → Bool} {x y z : State V}

def und (f : I → Dart V) (S : Finset I) (x y : State V) :=
  cover f S x y ∨ cover f S y x

def Good (f : I → Dart V) (S : Finset I) :=
  (∃ σ, Direct f σ S) ∧ acyclic f S

theorem und_symm : Std.Symm (und f S) := ⟨fun _ _ h ↦ h.symm⟩

theorem preserves (h : Direct f σ S) (e : cover f S x y) : recolor σ x = recolor σ y := by
  obtain ⟨i,m,p⟩ := e
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h i m
  simpa [recolor,mate] using (h i m).symm

theorem preserved (h : Direct f σ S) (e : ReflTransGen (und f S) x y) :
    recolor σ x = recolor σ y := by
  induction e with
  | refl => rfl
  | tail _ d ih => exact ih.trans (d.elim (preserves h) (fun p ↦ (preserves h p).symm))

section
variable [Fintype V] {k : State V → ℕ}

def first (f : I → Dart V) (S : Finset I) (k : State V → ℕ) (x : State V) :=
  root (und f S) k x < root (und f S) k (mate x)

def signOf (f : I → Dart V) (S : Finset I) (k : State V → ℕ) (v : V) :=
  decide (first f S k (v,false))

theorem switched (a : Function.Injective k) (h : Direct f σ S) (x : State V) :
    recolor (signOf f S k) x = true ↔ first f S k x := by
  have ne : root (und f S) k x ≠ root (und f S) k (mate x) :=
    fun e ↦ Tour.mate_color σ x (preserved h ((root_eq und_symm a).mp e)).symm
  rcases x with ⟨v,b⟩
  cases b
  · simp [recolor,signOf]
  simp [recolor,signOf,first,mate]
  simp [mate] at ne
  omega

theorem sign_direct (a : Function.Injective k) (h : Direct f σ S) : Direct f (signOf f S k) S := by
  intro i m
  have p : (f i).Goes (f i).tail (f i).head := .inl ⟨rfl,rfl⟩
  have u := (root_eq (R := und f S) und_symm a).mpr (.single (.inl ⟨i,m,p⟩))
  have v := (root_eq (R := und f S) und_symm a).mpr (.single (.inl ⟨i,m,backwards p⟩))
  rw [Bool.eq_iff_iff,switched a h,switched a h,first,first,u,v]

end

theorem through (h : Direct f σ S) (p : Segment f T x y) (m : T ⊆ S) :
    recolor σ x = recolor σ y := by
  induction p with
  | empty => rfl
  | cons e _ _ ih =>
    obtain ⟨a,b⟩ := insert_subset_iff.mp m
    exact (preserves h ⟨_,a,e⟩).trans (ih b)

theorem repeated {i : I} (h : Direct f σ S) (p : Segment f T x y) (m : T ⊆ S)
    (v : i ∈ T) (e : (f i).Goes z x) :
    ∃ W ⊆ S, Word f W := by
  suffices ∃ A ⊆ T, Segment f A x z ∧ i ∉ A by
    obtain ⟨A,sub,s,g⟩ := this
    exact ⟨insert i A,insert_subset (m v) (sub.trans m),insert_nonempty ..,by
      rw [sum_insert g,s.sum,value e]; abel⟩
  suffices ∀ {u : State V} {B : Finset I}, Segment f B u y → B ⊆ S → i ∈ B →
      recolor σ u = recolor σ x → ∃ A ⊆ B, Segment f A u z ∧ i ∉ A from
    this p m v rfl
  clear p
  intro u B s
  induction s with
  | empty => simp
  | @cons B u t y j g fresh tail ih =>
    intro sub mem same
    obtain ⟨a,b⟩ := insert_subset_iff.mp sub
    have col := preserves h ⟨_,a,g⟩
    rcases mem_insert.mp mem with rfl|mi
    · have eq : u = z := by
        rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rfl
        · exact (Tour.mate_color σ _ same.symm).elim
        · exact (Tour.mate_color σ _ same).elim
        rfl
      exact ⟨∅,empty_subset _,by rw [eq]; exact .empty _,notMem_empty _⟩
    obtain ⟨A,l,r,w⟩ := ih b mi (col.symm.trans same)
    exact ⟨insert j A,insert_subset_insert _ l,.cons g (fun p ↦ fresh (l p)) r,
      fun h ↦ (mem_insert.mp h).elim (fun d ↦ fresh (d ▸ mi)) w⟩

theorem path (h : Direct f σ S) (free : ¬ ∃ W ⊆ S, Word f W)
    (p : ReflTransGen (cover f S) x y) : ∃ T ⊆ S, Segment f T x y := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨∅,empty_subset _,.empty _⟩
  | head e _ ih =>
    obtain ⟨T,m,s⟩ := ih
    obtain ⟨i,d,g⟩ := e
    exact ⟨insert i T,insert_subset d m,.cons g (fun t ↦ free (repeated h s m t g)) s⟩

theorem obstruction (bad : ¬ Good f S) : Negative f S ∨ ∃ W ⊆ S, Word f W := by
  by_cases p : Negative f S
  · exact .inl p
  have ex := Classical.byContradiction p
  obtain ⟨σ,h⟩ := ex
  right
  by_contra free
  refine bad ⟨⟨σ,h⟩,fun x y e g ↦ ?_⟩
  obtain ⟨T,m,s⟩ := path h free g
  obtain ⟨i,d,v⟩ := e
  have fresh : i ∉ T := fun u ↦ free (repeated h s m u v)
  exact free ⟨insert i T,insert_subset d m,insert_nonempty ..,by
    rw [sum_insert fresh,s.sum,value v]; abel⟩

end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

