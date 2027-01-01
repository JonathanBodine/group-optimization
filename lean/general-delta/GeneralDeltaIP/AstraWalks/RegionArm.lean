import GeneralDeltaIP.FlowEquality.Dom
import GeneralDeltaIP.AstraWalks.ArcFacts
import GeneralDeltaIP.AstraWalks.Switching
import GeneralDeltaChallenges.AstraWalksDependent

/-! # Dominated arms in the walk digraph

The first-contact invariant of Flow.Equality.Arm is applied directly
at object and physical-state nodes. A tone constant on the arm replaces
the original abstract lift walk.
-/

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

def region (f : I → Dart V) (p : P → State V) (S Z : Finset (Place V I P)) :=
  Dom (walkGraph f p) S Z

def touches (f : I → Dart V) (p : P → State V) (S Z A : Finset (Place V I P))
    (b : Place V I P) := ∃ u ∈ A, region f p S Z b (flip u)

structure Branch (f : I → Dart V) (p : P → State V) (S Z D : Finset (Place V I P))
    (w a : Place V I P) (A : Finset (Place V I P)) : Prop where
  dom : ∀ u ∈ A, region f p S Z w u
  last : a ∈ A
  tone_eq : ∀ (X : Finset V) (σ : V → Bool),
    (∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head) →
    (∀ u ∈ A, Signs.allowed X u) → tone f p X σ a = tone f p X σ w
  blocked : ∀ b, flip b ∉ A → touches f p S Z A b →
    ¬ Access (walkGraph f p) S (insert b Z) (flip a)
  unique : ∀ b ∈ topDom (walkGraph f p) S Z D,
    ∀ c ∈ topDom (walkGraph f p) S Z D, flip b ∉ A → flip c ∉ A →
    touches f p S Z A b → touches f p S Z A c → b = c

theorem flip_flip (a : Place V I P) : flip (flip a) = a := by
  cases a <;> simp [Signs.flip,mate_twice]

private theorem base_branch (h : region f p S Z w w) :
    Branch f p S Z D w w {w} := by
  refine ⟨fun u m ↦ (mem_singleton.mp m).symm ▸ h,
    mem_singleton_self _,fun _ _ _ _ ↦ rfl,?_,?_⟩
  · rintro b _ ⟨u,m,r⟩
    rw [mem_singleton.mp m] at r
    exact r.2
  rintro b mb c mc _ _ ⟨u,m,r⟩ ⟨v,n,t⟩
  rw [mem_singleton.mp m] at r
  rw [mem_singleton.mp n] at t
  exact topDom_unique mb mc r t

open private same_tone from GeneralDeltaIP.AstraWalks.Switching

private theorem extend_branch (stable : ∀ u, flip u ∈ Z → u ∈ Z)
    (h : Branch f p S Z D w u A) (hy : region f p S Z w v)
    (e : (walkGraph f p).Adj u v) : Branch f p S Z D w v (insert v A) := by
  have backward (b) (no : flip b ∉ A) (contact : touches f p S Z A b) :
      ¬Access (walkGraph f p) S (insert b Z) (flip v) := by
    intro a
    apply h.blocked b no contact
    refine .step a (dual.mp e) ?_
    intro m
    rcases mem_insert.mp m with eq|hit
    · exact no (by rw [← eq,flip_flip]; exact h.last)
    exact (h.dom _ h.last).1.out (stable _ hit)
  refine ⟨?_,mem_insert_self ..,?_,?_,?_⟩
  · intro t m
    rcases mem_insert.mp m with rfl|m
    · exact hy
    exact h.dom _ m
  · intro X σ pot ha
    have b := fun x hx ↦ ha x (mem_insert_of_mem hx)
    exact (same_tone pot (b _ h.last) (ha _ (mem_insert_self ..)) e).symm.trans
      (h.tone_eq _ _ pot b)
  · rintro b no ⟨t,m,r⟩
    rcases mem_insert.mp m with rfl|m
    · exact r.2
    exact backward b (mt mem_insert_of_mem no) ⟨t,m,r⟩
  rintro b mb c mc nb nc ⟨t,m,r⟩ ⟨z,n,k⟩
  have no : flip b ∉ A := mt mem_insert_of_mem nb
  have none : flip c ∉ A := mt mem_insert_of_mem nc
  rcases mem_insert.mp m with rfl|mu <;> rcases mem_insert.mp n with rfl|nv
  · exact topDom_unique mb mc r k
  · exact topDom_unique mb mc r ⟨r.1,backward c none ⟨_,nv,k⟩⟩
  · exact topDom_unique mb mc ⟨k.1,backward b no ⟨_,mu,r⟩⟩ k
  exact h.unique _ mb _ mc no none ⟨t,mu,r⟩ ⟨z,nv,k⟩

theorem branch (D : Finset (Place V I P)) (stable : ∀ u, flip u ∈ Z → u ∈ Z)
    (h : region f p S Z w u) : ∃ A, Branch f p S Z D w u A := by
  have t := h.1
  induction t with
  | @start x s out =>
    by_cases eq : x = w
    · subst x; exact ⟨_,base_branch h⟩
    exact (h.2 (.start s (by simp [eq,out]))).elim
  | @step x y v e _ ih =>
    by_cases eq : y = w
    · subst y; exact ⟨_,base_branch h⟩
    obtain ⟨A,hA⟩ := ih (Dom.prev h v e eq)
    exact ⟨_,extend_branch stable hA h e⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports