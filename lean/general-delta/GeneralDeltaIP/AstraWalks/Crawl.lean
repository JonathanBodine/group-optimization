import GeneralDeltaIP.AstraWalks.Mosaic
import GroupOptimization.Digraph.OrderedTraversalFence

/-! # Reading paths, including singleton segments, in a prescribed support -/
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

open Relation FenceTraversals
open private reachable_path arc_adj at_arc from GroupOptimization.Digraph.OrderedTraversalFence

section
variable {U : Type} {D : Digraph U} {x y z : U}

theorem is_arc {P : DirPath D} (h : P.toDirWalk.HasArc x y) :
    D.Adj x y ∧ x ∈ P.verts ∧ y ∈ P.verts := by
  refine ⟨arc_adj h,?_⟩
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  change i < (P.verts.zip P.verts.tail).length at hi
  simp only [List.length_zip,List.length_tail,lt_min_iff] at hi
  simp only [List.getElem_zip,List.getElem_tail,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨List.getElem_mem _,List.getElem_mem _⟩

theorem local_arc {P : DirPath D} (h : x ∈ P.verts) (n : x ≠ P.start) :
    ∃ y, P.toDirWalk.HasArc y x := by
  obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp h
  cases i with
  | zero => simp [DirPath.start,DirWalk.start,List.head_eq_getElem] at n
  | succ i => exact ⟨_,at_arc P.toDirWalk i t⟩

theorem chain_of_arcs {P : DirPath D} {R : U → U → Prop}
    (h : ∀ u v, P.toDirWalk.HasArc u v → R u v) : P.verts.IsChain R :=
  List.isChain_iff_getElem.mpr fun i hi ↦ h _ _ (at_arc _ i hi)

theorem subpath_exists (D : Digraph U) {R : U → U → Prop} (h : ReflTransGen R x y)
    (sub : ∀ a d, R a d → D.Adj a d) :
    ∃ P : DirPath D, P.start = x ∧ P.finish = y ∧ ∀ a d, P.toDirWalk.HasArc a d → R a d := by
  let G : Digraph U := ⟨R⟩
  obtain ⟨P,rfl,rfl⟩ := reachable_path (G := G) h
  refine ⟨⟨⟨P.verts,P.nonempty,P.chain.imp sub⟩,P.nodup⟩,rfl,rfl,?_⟩
  exact fun a d t ↦ arc_adj (P := P.toDirWalk) t

theorem from_arcs {P : DirPath D} {R : U → U → Prop}
    (h : ∀ u v, P.toDirWalk.HasArc u v → R u v) :
    ReflTransGen R P.start P.finish :=
  (chain_of_arcs h).induction (ReflTransGen R P.start) P.verts
    (fun _ _ e t ↦ t.tail e) (fun _ ↦ .refl) _ (List.getLast_mem _)

end

def Crawl (D : Digraph (State V)) (A : Set V) (x y : State V) :=
  x.1 ∈ A ∧ ReflTransGen (fun u v ↦ D.Adj u v ∧ v.1 ∈ A) x y

theorem Crawl.end_mem (h : Crawl D A x y) : y.1 ∈ A := by
  obtain ⟨a,p⟩ := h
  cases p with
  | refl => exact a
  | tail _ e => exact e.2

theorem Crawl.trans (h : Crawl D A x y) (g : Crawl D A y z) : Crawl D A x z :=
  ⟨h.1,h.2.trans g.2⟩

theorem Crawl.refl (h : x.1 ∈ A) : Crawl D A x x := ⟨h,.refl⟩

theorem Crawl.mono {E : Digraph (State V)} (h : Crawl D A x y) (le : D ≤ E) (sub : A ⊆ B) :
    Crawl E B x y := by
  obtain ⟨a,k⟩ := h
  induction k with
  | refl => exact .refl (sub a)
  | tail _ h ih => exact ⟨ih.1,ih.2.tail ⟨le h.1,sub h.2⟩⟩

theorem crawl_from {P : DirPath D} (h : ∀ t ∈ P.verts, t.1 ∈ A) (m : x ∈ P.verts) :
    Crawl D A P.start x :=
  (P.chain.imp_of_mem_imp (S := fun u v ↦ D.Adj u v ∧ v.1 ∈ A)
    fun _ _ _ hv e ↦ ⟨e,h _ hv⟩).induction (Crawl D A P.start) P.verts
    (fun _ _ a k ↦ ⟨k.1,k.2.tail a⟩)
    (fun _ ↦ .refl (h _ (List.head_mem _))) _ m

theorem crawl_to {P : DirPath D} (h : ∀ t ∈ P.verts, t.1 ∈ A) (m : x ∈ P.verts) :
    Crawl D A x P.finish := by
  have ch : P.verts.reverse.IsChain (fun u v ↦ D.Adj v u ∧ v.1 ∈ A) :=
    List.isChain_reverse.mpr (P.chain.imp_of_mem_imp fun _ _ hv _ e ↦ ⟨e,h _ hv⟩)
  exact ch.induction (fun v ↦ Crawl D A v P.finish) P.verts.reverse
    (fun _ _ e r ↦ ⟨e.2,r.2.head ⟨e.1,r.1⟩⟩)
    (fun _ ↦ by rw [List.head_reverse]; exact .refl (h _ (List.getLast_mem _)))
    x (List.mem_reverse.mpr m)

theorem crawl {P : DirPath D} (h : ∀ t ∈ P.verts, t.1 ∈ A) : Crawl D A P.start P.finish :=
  crawl_from h (List.getLast_mem _)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
