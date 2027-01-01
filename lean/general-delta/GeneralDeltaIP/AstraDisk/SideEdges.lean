import GeneralDeltaIP.AstraDisk.CapDisk

/-! # A cycle contained in a side away from a common exterior encloses a disk there -/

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

lemma loop_port (g : Carve.Loop a b univ p r) (m : i.1 ∈ range r) : owner a b i ∈ range p := by
  obtain ⟨e,k⟩ := i
  obtain ⟨j,rfl⟩ := show e ∈ range r from m
  exact (loop_owner g j k).elim (fun h ↦ ⟨_,h.symm⟩) (fun h ↦ ⟨_,h.symm⟩)

lemma Fold.unhit (h : Fold a b A) (g : Carve.Loop a b univ p r) (m : owner a b i ∉ range p) :
    OnePoint.some '' bend A a b i ⊆ (curve A a b (range r))ᶜ := by
  rintro _ ⟨z,l,rfl⟩ k
  obtain ⟨j,v,n⟩ := inCurve.mp (OnePoint.coe_injective.mem_set_image.mp k)
  have off : i.1 ∉ range r := fun t ↦ m (loop_port g t)
  have ne : i ≠ j := by rintro rfl; exact off v
  rcases h.meet ne l n with ⟨e,_⟩|⟨e,_⟩
  · exact m (e.symm ▸ loop_port g v)
  exact off (e.symm ▸ v)

lemma Fold.half (h : Fold a b A) (g : Carve.Loop a b univ p r)
    (s : Region (curve A a b (range r))ᶜ U) (m : owner a b i ∉ range p) :
    ((Book.upper A a b (owner a b i) : Sphere) ∈ U ∨ (Book.lower A i.1 : Sphere) ∈ U) →
    OnePoint.some '' bend A a b i ⊆ U := by
  have arm := (bend_arm A a b i).2
  rintro (l|l)
  · exact s.include (Arc.connected arm) (h.unhit g m) ⟨_,l,Arc.left arm⟩
  exact s.include (Arc.connected arm) (h.unhit g m) ⟨_,l,Arc.right arm⟩

lemma Fold.enclose (h : Fold a b A) (g : Carve.Loop a b univ p r)
    (s : Region (curve A a b (range r))ᶜ U) (k : Carve.Loop a b univ y t)
    (off : Disjoint (range y) (range p))
    (inside : ∀ x ∈ range y, (Book.upper A a b x : Sphere) ∈ U) :
    curve A a b (range t) ⊆ U := by
  rintro _ ⟨z,m,rfl⟩
  obtain ⟨i,m,l⟩ := inCurve.mp m
  have mem := loop_port k (i := i) m
  exact h.half g s (i := i) (disjoint_left.mp off mem) (.inl (inside _ mem)) ⟨_,l,rfl⟩

lemma enclosed {A X : Set Sphere} (c : Jordan C) (a : Jordan A)
    (s : Splits Cᶜ U W) (t : Splits Aᶜ D X)
    (sub : A ⊆ U) (meet : (W ∩ X).Nonempty) : closure D ⊆ U := by
  obtain ⟨V,g,l⟩ := c.away a s fun _ m k ↦ disjoint_left.mp s.apart (sub k) m
  rw [a.closure t.region]
  apply union_subset _ sub
  rcases t.classify g with rfl|rfl
  · exact l
  obtain ⟨_,p,q⟩ := meet
  exact (disjoint_left.mp s.apart (l q) p).elim

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
