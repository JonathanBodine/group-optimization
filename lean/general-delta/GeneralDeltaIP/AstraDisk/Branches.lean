import GeneralDeltaIP.AstraDisk.ApexLevels
import GeneralDeltaChallenges.AstraDiskSheet

/-! # The retained grid branches lie strictly beyond the shared vertices -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}


variable {R : Option (Grid.Vertex n) → Set V} {H : Set E}
    {p : Fin (m+1) → V} {t : Fin (n+1) → V} {B : Set V}

def plain (R : Option (Grid.Vertex n) → Set V) := (⋃ j, R j)ᶜ

lemma branch_used (k : Model G.a G.b S Cylinder.src Cylinder.dst R) (i : Grid.Vertex n) :
    R (some i) ⊆ vertices G.a G.b S := by
  have live : ∃ e : Cylinder.Fan n, Cylinder.dst e = some i := by
    obtain ⟨x,y⟩ := i
    cases y using Fin.cases with
    | zero => exact ⟨.inl x,rfl⟩
    | succ y => exact ⟨.inr (.inr (x,y)),rfl⟩
  obtain ⟨e,eq⟩ := live
  obtain ⟨_,_,y,m,u,s,⟨_,b⟩|⟨a,_⟩⟩ := k.crosses e
  · rw [eq] at m
    exact (Terrace.spread _ _ _ _ (k.tied _)).elim
      (fun h z l ↦ .inr ⟨u,s,b.trans (h m l)⟩) id
  rw [eq] at m
  exact (Terrace.spread _ _ _ _ (k.tied _)).elim
    (fun h z l ↦ .inl ⟨u,s,a.trans (h m l)⟩) id

lemma plain_low (h : Terrace.Layered G S p H {o}ᶜ f o t R)
    (m : f x < 3*(n+1)) : x ∈ plain R := by
  intro k
  obtain ⟨j,l⟩ := mem_iUnion.mp k
  exact m.not_ge (h.inside _ x l)

lemma sky (h : Terrace.Layered G S p H {o}ᶜ f o t R)
    (bound : ∀ v, f v ≤ 3*(n+1)) (inG : S ⊆ G.graph)
    (rows : Terrace.Rows G.a G.b (G.graph \ S) {o}ᶜ f (3*(n+1)))
    (common : Paper.S3.common G S o ⊆ B) (apart : ∀ i, Disjoint B (R (some i)))
    (model : Model G.a G.b S Cylinder.src Cylinder.dst R) (apex : R none = {o}) :
    Outside G S (plain R) f o n := by
  have out : o ∉ plain R := fun v ↦ v (mem_iUnion.mpr ⟨_,h.apex⟩)
  have low (x) (v : x ∈ vertices G.a G.b (G.graph \ S)) : x ∈ insert o (plain R) := by
    by_cases eq : x = o
    · exact .inl eq
    right
    intro k
    obtain ⟨_|j,m⟩ := mem_iUnion.mp k
    · exact eq (apex.le m)
    exact disjoint_left.mp (apart j) (common ⟨⟨branch_used model _ m,v⟩,eq⟩) m
  refine ⟨inG,out,fun x m ↦ le_antisymm (bound _) (le_of_not_gt (mt (plain_low h) m)),?_,?_,?_,?_,?_⟩
  · intro x m
    rcases h.margin.border m with k|⟨_,k⟩
    · exact .inl k
    exact .inr ⟨plain_low h (by omega),k⟩
  · exact fun e m ↦ ⟨low _ (.inl ⟨e,m,rfl⟩),low _ (.inr ⟨e,m,rfl⟩)⟩
  · intro e m a b
    exact h.route.2 e ((h.margin.outer e ⟨m,by simp⟩).resolve_right (not_or.mpr ⟨a,b⟩))
  · intro i pos lt
    have eq : Terrace.slice (plain R) f i = Terrace.slice {o}ᶜ f i := by
      ext x
      exact ⟨fun l ↦ ⟨by rintro (e : x = o); exact out (e ▸ l.1),l.2⟩,
        fun l ↦ ⟨plain_low h (l.2.trans_lt lt),l.2⟩⟩
    rw [eq]
    exact rows i pos lt
  exact fun e m ↦ ⟨le_antisymm (bound _) (h.deep e m).1,le_antisymm (bound _) (h.deep e m).2⟩

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk
