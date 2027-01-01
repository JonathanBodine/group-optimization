import GeneralDeltaIP.AstraWalks.Tape

/-! # Menger and projection of a lifted linkage into a family for marking -/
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

variable [AddCommGroup G] {E : Set I} {g g' : G}

namespace Tape
open Mosaic
variable {U : Set (Cell r w)} {c : Above V G → Prop} {L : DirPath (cover f γ)}
  {t j k : ℕ}


variable [Fintype G]

def Ready (F : Mosaic D r w) (U : Set (Cell r w)) (f : I → Dart V) (γ : I → G)
    (c : Above V G → Prop) (n : ℕ) :=
  ∀ X : Finset V, X.card < n → ∃ x y g t,
    Stud F U x ∧ Stud F U y ∧ c (x,t) ∧ ¬c (y,t+g) ∧ Journey f γ Set.univ (X : Set V)ᶜ x y g

theorem linkage [Fintype V] (o : Ready F U f γ c n) :
    ∃ P : Linkage (cover f γ) n, ∀ i,
      Stud F U (P.paths i).start.1 ∧ c (P.paths i).start ∧
      Stud F U (P.paths i).finish.1 ∧ ¬c (P.paths i).finish := by
  let S := univ.filter (fun x : Above V G ↦ Stud F U x.1 ∧ c x)
  let T := univ.filter (fun y : Above V G ↦ Stud F U y.1 ∧ ¬c y)
  have v : ∀ Z : Finset (Above V G), Z.card < n →
      ∃ a ∈ S, ∃ b ∈ T, WalkAvoiding (cover f γ) a b Z := by
    intro Z k
    obtain ⟨x,y,g,t,i,j,m,u,h⟩ := o (Z.image (fun z ↦ z.1.1)) (card_image_le.trans_lt k)
    exact ⟨(x,t),mem_filter.mpr ⟨mem_univ _,i,m⟩,(y,t+g),mem_filter.mpr ⟨mem_univ _,j,u⟩,
      (h.lift t).walk (fun _ a z ↦ a (mem_image_of_mem _ z))⟩
  obtain ⟨P,b,d⟩ := (menger _ _ _ _).mpr v
  exact ⟨P,fun i ↦
    let k := (mem_filter.mp (b (mem_image_of_mem _ (mem_univ i)))).2
    ⟨k.1,k.2,(mem_filter.mp (d (mem_image_of_mem _ (mem_univ i)))).2⟩⟩

def paths (P : Linkage (cover f γ) n) := univ.image P.paths

omit [Fintype G] in
theorem uniquePath {P : Linkage (cover f γ) n} {K L : DirPath (cover f γ)}
    (a : K ∈ paths P) (b : L ∈ paths P) {x : Above V G} (m : x ∈ K.verts) (v : x ∈ L.verts) :
    K = L := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,rfl⟩ := mem_image.mp b
  exact congrArg P.paths (by by_contra e; exact P.disjoint e m v)

theorem traffic (P : Linkage (cover f γ) n) (F : Mosaic D r w) (U : Set (Cell r w)) (x : V) :
    ((paths P).filter (fun L ↦ (data F U f γ).hit L x)).card ≤ 2 * Fintype.card G := by
  let M (t : Bool × G) := (paths P).filter fun L ↦ ((x,t.1),t.2) ∈ L.verts
  have h (t) : (M t).card ≤ 1 := card_le_one.mpr fun _ i _ j ↦
    uniquePath (mem_filter.mp i).1 (mem_filter.mp j).1 (mem_filter.mp i).2 (mem_filter.mp j).2
  refine le_trans (card_le_card ?_) ((card_biUnion_le_card_mul univ M 1
    (fun t _ ↦ h t)).trans (by simp))
  intro L m
  obtain ⟨p,i,k,e⟩ := mem_filter.mp m
  change (read L i).1.1 = x at e
  subst x
  exact mem_biUnion.mpr ⟨((read L i).1.2,(read L i).2),mem_univ _,mem_filter.mpr ⟨p,member k⟩⟩

theorem clan [Fintype V] (o : Ready F U f γ c n) :
    ∃ C : Clan (data F U f γ) (Fintype.card G) n, ∀ L i j,
      C.Q L i j → c (read L i) ∧ ¬c (read L j) := by
  obtain ⟨P,k⟩ := linkage o
  refine ⟨⟨paths P,fun L i j ↦ c (read L i) ∧ ¬c (read L j),?_,traffic P F U,?_,?_⟩,fun _ _ _ h ↦ h⟩
  · have inj : Function.Injective P.paths := by
      intro i j e
      by_contra a
      exact P.disjoint a (List.head_mem (P.paths i).nonempty) (by rw [← e]; exact List.head_mem _)
    simp [paths,card_image_of_injective _ inj]
  · intro L m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨a,b,d,e⟩ := k i
    change 0 < len _ ∧ (data F U f γ).nail (read _ 0).1.1 ∧
      (data F U f γ).nail (read _ (len _)).1.1
    rw [beginRead,endRead]
    refine ⟨?_,stud a _ _,stud d _ _⟩
    by_contra! z
    have eq := endRead (P.paths i)
    rw [Nat.eq_zero_of_le_zero z,beginRead] at eq
    exact e (eq ▸ b)
  intro L m S a b _
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact changeSide (l := len (P.paths i)) (fun j ↦ c (read (P.paths i) j))
    (by simpa using (k i).2.1) (by simpa using (k i).2.2.2) _ a b

end Tape
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
