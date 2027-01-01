import GeneralDeltaIP.AstraWalks.SoundAfter
import GeneralDeltaIP.AstraWalks.AtEnds

/-! # Cutting all dependent baselines and transitions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable {S Z D : Finset (Place V I P)} {w u v : Place V I P}
  {ξ : ℕ} {e : Link f p} {A B : Finset (Place V I P)}

theorem incident (h : spot f p x = some s) (m : s.1 ∈ X) : through f p X x.1 := by
  rcases x with ⟨_|_,_|_⟩ <;> simp [spot] at h <;> subst s
  · exact .inr m
  · exact .inl m
  exact m

theorem extra_safe {e : Transition f p} (a : ¬ through f p X e.val.1.1) :
    Disjoint (extra f p (.inl e)) X := by
  apply disjoint_left.mpr
  intro v m h
  rw [mem_singleton.mp m] at h
  exact a (incident e.property.2.choose_spec.1 h)

variable [Fintype I] [Fintype P]

def can (f : I → Dart V) (p : P → State V) (O : Finset (I ⊕ P)) :=
  Access (directed (dirs f p)) (sources I P) (both O)

theorem can_all (h : portWalk f p i j L) (safe : ∀ x ∈ L, x.1 ∉ O) :
    ∀ x ∈ L, can f p O x := by
  refine throughout (can f p O) (fun x ↦ x.1 ∉ O) h.1 h.2.2 safe ?_ ?_
  · intro y z a e b
    rw [step_directions] at e
    exact .step a e (mt in_both.mp b)
  exact .start (mem_image_of_mem _ (mem_univ _))
    (mt in_both.mp (safe _ (List.mem_of_mem_head? h.1)))

theorem can_mate (h : portWalk f p i j L) (safe : ∀ x ∈ L, x.1 ∉ O) :
    ∀ x ∈ L, can f p O (mate x) := by
  have back : ∀ x ∈ L.reverse.map mate, x.1 ∉ O := by
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact safe y (List.mem_reverse.mp u)
  exact fun x m ↦ can_all (reverse_walk h) back _ (List.mem_map.mpr ⟨x,List.mem_reverse.mpr m,rfl⟩)

theorem dependent : Dependent := by
  intro V I P _ _ _ f p q ξ pack Ξ dim
  obtain ⟨O,X,o,r,k⟩ := sound_after pack dim
  constructor
  · refine ⟨O,o,?_⟩
    rintro i j L h t ⟨x,b⟩ m
    have a := can_all h t _ m
    have c := can_mate h t _ m
    apply k
    · simp [extra]
    · cases b <;> first | exact a | exact c
    cases b <;> first | exact a | exact c
  refine ⟨O,X,o,r,?_⟩
  intro i j L h t e u
  have safe := fun x m ↦ (t x m).1
  have a : ∀ x ∈ L, can f p O x := can_all h safe
  have b : ∀ x ∈ L, can f p O (mate x) := can_mate h safe
  have g {x y : Node I P} (q : [x,mate y] <:+: L) :
      can f p O x ∧ can f p O y ∧ ¬ through f p X x.1 ∧ ¬ through f p X y.1 := by
    have l := q.subset (show x ∈ [x,mate y] by simp)
    have z := q.subset (show mate y ∈ [x,mate y] by simp)
    exact ⟨a _ l,by simpa only [mate_twice] using b _ z,(t x l).2,(t _ z).2⟩
  have d : can f p O e.val.1 ∧ can f p O e.val.2 ∧ ¬ through f p X e.val.1.1 := by
    rcases u with u|u
    · exact ⟨(g u).1,(g u).2.1,(g u).2.2.1⟩
    exact ⟨(g u).2.1,(g u).1,(g u).2.2.2⟩
  refine k _ (extra_safe d.2.2) d.1 ?_
  simp only [rightEnd,dirs,mate_twice]
  exact d.2.1

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports