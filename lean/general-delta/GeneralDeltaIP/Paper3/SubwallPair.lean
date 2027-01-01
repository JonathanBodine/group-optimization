import GeneralDeltaIP.Paper3.SubwallSplit
import GeneralDeltaIP.WallGraphModel.Results

/-!
# Independent projections to two disjoint square-grid models
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

def inside (a b : E → V) (A : Set V) := {e | a e ∈ A ∧ b e ∈ A}

theorem independent {A B : Set V} (dis : Disjoint A B) :
    Independent (graph a b) (inside a b A) (inside a b B) := by
  refine ⟨Set.disjoint_left.mpr (fun e hs ht ↦ Set.disjoint_left.mp dis hs.1 ht.1),?_⟩
  rintro _ ⟨p,rfl⟩
  let q : Bits V := fun x ↦ if x ∈ A then 0 else p x
  refine ⟨_,⟨q,rfl⟩,?_,?_⟩
  · intro e he
    change q (a e) + q (b e) = 0
    simp [q,he.1,he.2]
  intro e he
  change q (a e) + q (b e) = p (a e) + p (b e)
  simp [q,Set.disjoint_right.mp dis he.1,Set.disjoint_right.mp dis he.2]

def move {d : ℕ} (fit : d+m ≤ n) (p : Vertex m) : Vertex n :=
  (⟨d+p.1.val,by omega⟩,⟨p.2.val,by omega⟩)

theorem move_inj {d : ℕ} (fit : d+m ≤ n) : Injective (move fit) := by
  intro p q eq
  have h := congrArg (fun z ↦ z.1.val) eq
  have k := congrArg (fun z ↦ z.2.val) eq
  simp only [move] at h k
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext k)

theorem move_edge {d : ℕ} (fit : d+m ≤ n) (e : Edge m) :
    ∃ j : Edge n, left j = move fit (left e) ∧ right j = move fit (right e) := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · refine ⟨.inl (⟨d+i.val,by omega⟩,⟨j.val,by omega⟩),rfl,?_⟩
    exact Prod.ext (Fin.ext (by simp [right,move,add_assoc])) rfl
  exact ⟨.inr (⟨d+i.val,by omega⟩,⟨j.val,by omega⟩),rfl,rfl⟩

variable {R : Vertex n → Set V}

def zone (R : Vertex n → Set V) {d : ℕ} (fit : d+m ≤ n) := ⋃ p, R (move fit p)

theorem local_model (G : Model a b Set.univ (left : Edge n → Vertex n) right R)
    {d : ℕ} (fit : d+m ≤ n) :
    Model a b (inside a b (zone R fit)) left right (R ∘ move fit) := by
  constructor
  · exact fun _ ↦ G.live _
  · exact fun _ _ _ h k ↦ move_inj fit (G.apart _ _ _ h k)
  · intro i g same
    apply G.tied (move fit i) g
    rintro x hx y hy ⟨e,_,edge⟩
    apply same x hx y hy
    refine ⟨e,?_,edge⟩
    have sx : x ∈ zone R fit := Set.mem_iUnion.mpr ⟨i,hx⟩
    have sy : y ∈ zone R fit := Set.mem_iUnion.mpr ⟨i,hy⟩
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨sx,sy⟩
    exact ⟨sy,sx⟩
  intro e
  obtain ⟨j,l,r⟩ := move_edge fit e
  obtain ⟨x,hx,y,hy,t,_,edge⟩ := G.crosses j
  rw [l] at hx
  rw [r] at hy
  refine ⟨x,hx,y,hy,t,?_,edge⟩
  have sx : x ∈ zone R fit := Set.mem_iUnion.mpr ⟨_,hx⟩
  have sy : y ∈ zone R fit := Set.mem_iUnion.mpr ⟨_,hy⟩
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨sx,sy⟩
  exact ⟨sy,sx⟩

theorem grid_model [Fintype E] [Fintype V]
    (minor : HasMinor (graph a b) (Grid.gradient (n+4))) :
    ∃ R, Model a b Set.univ (left : Edge n → Vertex n) right R := by
  apply gridModel
  let f : E → ↥(Set.univ : Set E) := fun e ↦ ⟨e,Set.mem_univ e⟩
  have inj : Injective f := fun _ _ eq ↦ congrArg Subtype.val eq
  have all : copies (project (graph a b) Set.univ) f = graph a b := by
    rw [project,← show copies (graph a b) (Subtype.val : ↥(Set.univ : Set E) → E) =
      (graph a b).map (restrictCoords (ZMod 2) Set.univ) from rfl,copies_comp]
    exact copies_id _
  rw [← all] at minor
  exact (Minor.refl.has.read_inj inj).trans minor

theorem pair [Fintype E] [Fintype V]
    (minor : HasMinor (graph a b) (Grid.gradient (2*m+1+4))) :
    ∃ S T, Independent (graph a b) S T ∧
      HasMinor (project (graph a b) S) (Grid.gradient m) ∧
      HasMinor (project (graph a b) T) (Grid.gradient m) := by
  obtain ⟨R,G⟩ := grid_model minor
  have l : 0+m ≤ 2*m+1 := by omega
  have r : m+1+m ≤ 2*m+1 := by omega
  refine ⟨_,_,independent ?_,Diamond.minor (local_model G l),Diamond.minor (local_model G r)⟩
  apply Set.disjoint_left.mpr
  intro v first second
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp first
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp second
  have eq := congrArg (fun p ↦ p.1.val) (G.apart _ _ v hx hy)
  simp [move] at eq
  omega

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
