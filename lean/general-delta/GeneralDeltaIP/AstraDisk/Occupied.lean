import GeneralDeltaIP.AstraDisk.Filled

/-! # Lifting the complete assignment to actual grid vertices -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Grid
open scoped Classical

namespace Clusters

variable {n m c v e k : ℕ} {X Y : Set (Vertex n)} {A B : Set (Vertex m)}
    {f : ℕ → ℕ} {g : Vertex n → GroupPair c} {p q : Vertex n}
    {i j : Vertex m} {a b : Fin e → Fin v}
    {M : Marking c v e} {d : Directions e} {cut : Fin e → ℕ}
    {L : Vertex n → Vertex m} {o : Bool × Bool}
    {s : Fin c → Fin (m+1)} {U : Fin v → Set (Vertex m)} {w : Fin e → Vertex m}

structure Scaled (a b : Fin e → Fin v) (M : Marking c v e) (d : Directions e)
    (s : Fin c → Fin (m+1)) (U : Fin v → Set (Vertex m)) (w : Fin e → Vertex m) : Prop where
  strict : StrictMono s
  separate : BoxGrid.Separate U
  tied : ∀ u, (U u).Nonempty ∧ Clusters.tied (U u)
  inject : Injective w
  unused : ∀ j u, w j ∉ U u
  joins : ∀ j, faces (U (a j)) (w j) (d j) ∧ faces (U (b j)) (w j) (turn (d j))
  marked : ∀ i u, center s i ∈ U u ↔ M (.inl u) = some i
  assigned : ∀ i j, center s i = w j ↔ M (.inr j) = some i

def occupy (L : Vertex n → Vertex m) (a b : Fin e → Fin v)
    (U : Fin v → Set (Vertex m)) (w : Fin e → Vertex m) (d : Directions e)
    (cut : Fin e → ℕ) (u : Fin v) :=
  {p | L p ∈ U u ∨ ∃ j, L p = w j ∧
    ((side d cut j p ∧ u = a j) ∨ (¬side d cut j p ∧ u = b j))}

lemma occupy.here (u : Fin v) : L ⁻¹' U u ⊆ occupy L a b U w d cut u :=
  fun _ h ↦ .inl h

lemma occupy.first (j : Fin e) : half L (w j) (d j) (cut j) ⊆ occupy L a b U w d cut (a j) :=
  fun _ h ↦ .inr ⟨j,h.1,.inl ⟨h.2,rfl⟩⟩

lemma occupy.last (j : Fin e) :
    half L (w j) (turn (d j)) (cut j) ⊆ occupy L a b U w d cut (b j) :=
  fun _ h ↦ .inr ⟨j,h.1,.inr ⟨low.turn.mp h.2,rfl⟩⟩

namespace Scaled
variable (h : Scaled a b M d s U w)
include h

lemma disjoint : BoxGrid.Separate (occupy L a b U w d cut) := by
  intro i j p x y
  rcases x with m|⟨u,m,k⟩ <;> rcases y with n|⟨z,n,l⟩
  · exact h.separate i j _ m n
  · exact (h.unused z i (n ▸ m)).elim
  · exact (h.unused u j (m ▸ n)).elim
  obtain rfl := h.inject (m.symm.trans n)
  rcases k with ⟨f,rfl⟩|⟨f,rfl⟩ <;> rcases l with ⟨g,rfl⟩|⟨g,rfl⟩ <;> tauto

lemma connected (l : Lift L) (u : Fin v) :
    (occupy L a b U w d cut u).Nonempty ∧ Clusters.tied (occupy L a b U w d cut u) := by
  obtain ⟨⟨j,m⟩,t⟩ := h.tied u
  obtain ⟨p,n⟩ := l.graph.1 j
  refine ⟨⟨p,.inl (n.symm ▸ m)⟩,?_⟩
  intro z f x hx y hy
  have all (p) (k : p ∈ occupy L a b U w d cut u) : ∃ q ∈ L ⁻¹' U u, z p = z q := by
    rcases k with m|⟨e,n,⟨v,rfl⟩|⟨v,rfl⟩⟩
    · exact ⟨p,m,rfl⟩
    · exact (h.joins e).1.join l (occupy.here _) (occupy.first e) ⟨n,v⟩ f
    exact (h.joins e).2.join l (occupy.here _) (occupy.last e) ⟨n,low.turn.mpr v⟩ f
  obtain ⟨p,hp,k⟩ := all _ hx
  obtain ⟨q,hq,w⟩ := all _ hy
  exact k.trans ((l.tied t z (fun i m n ↦ f i (.inl m) (.inl n)) p hp q hq).trans w.symm)

lemma bridge (l : Lift L) (j : Fin e) :
    Clusters.bridge (occupy L a b U w d cut (a j)) (occupy L a b U w d cut (b j)) :=
  (h.joins j).1.both (h.joins j).2 l (occupy.here _) (occupy.here _)
    (occupy.first j) (occupy.last j)

lemma agrees (eq : L p = center s (g p)) (u : Fin v) :
    p ∈ occupy L a b U w d cut u ↔ prescribed a b M d cut g p u := by
  simp only [occupy,mem_ofPred_eq,eq,h.marked,h.assigned,prescribed]

end Scaled

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
