import GeneralDeltaIP.AstraDisk.SideEdges

/-! # Putting the drawn Jordan disks into the order of the given stack -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}
    {S : Set E} {U W C : Set Sphere} {n : ℕ} {t : ℝ}

open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings
variable {m n : ℕ} {p : Fin (m+1) → V} {r : Fin (m+1) → E}
    {y : Fin (n+1) → V} {t : Fin (n+1) → E} {D B : Set Sphere}

def Film (A : List (Port E)) (a b : E → V) (p : Fin (m+1) → V)
    (U : Set Sphere) (R X : Set V) (D : Set Sphere) :=
  ∃ (n : ℕ) (y : Fin (n+1) → V) (t : Fin (n+1) → E) (W : Set Sphere),
    0 < n ∧ Carve.Loop a b univ y t ∧ range y = R ∧ Disjoint (range p) (range y) ∧
    Jordan (curve A a b (range t)) ∧ Splits (curve A a b (range t))ᶜ D W ∧ closure U ⊆ W ∧
    ∀ z ∈ X, z ∈ active a b → (upper A a b z : Sphere) ∈ D

variable {R X Y Z : Set V}

lemma Film.circle (h : Film A a b p U R X D) : CircleInside a b p (bend A a b) U D := by
  obtain ⟨n,y,t,W,l,g,_,s,j,k,m,_⟩ := h
  exact ⟨n,y,t,l,g,s,j,W,k,m⟩

lemma Film.next (h : Fold a b A) (u : U.Nonempty)
    (g : Film A a b p U R X D) (k : Film A a b p U Y Z B)
    (sep : Disjoint R X) (inc : Y ⊆ X) : closure B ⊆ D := by
  obtain ⟨n,y,t,W,_,row,eq,_,j,s,r,v⟩ := g
  obtain ⟨l,w,e,N,_,row',e',_,j',s',r',_⟩ := k
  obtain ⟨x,m⟩ := u
  refine enclosed j j' s s' ?_ ⟨x,r (subset_closure m),r' (subset_closure m)⟩
  rw [←eq] at sep
  rw [←e'] at inc
  refine h.enclose row s.region row' (sep.symm.mono_left inc) ?_
  rintro _ ⟨i,rfl⟩
  exact v _ (inc (mem_range_self i)) (loop_live row' i)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
