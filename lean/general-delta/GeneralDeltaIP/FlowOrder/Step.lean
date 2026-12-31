import GeneralDeltaIP.FlowOrder.Frame

/-! # Advancing all streams that start inside the gate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def rest (T : Trace d) (B : Finset (Fin n)) (s : ℕ → Finset ℕ) (i : ℕ) :=
  (s i).filter fun j ↦ T.x j ∉ B

def update (T : Trace d) (B : Finset (Fin n)) (s : ℕ → Finset ℕ)
    (Z : ℕ → Finset (Fin n)) (a : ℚ) (i : ℕ) :=
  if (s i).Nonempty ∧ T.x (tip (s i)) ∈ B then
    if (T.rest B s i).Nonempty then B ∩ ball d false (T.x (tip (T.rest B s i))) a else B
  else Z i

variable {u : Fin n} {Z : ℕ → Finset (Fin n)}

theorem rest_sub (T : Trace d) (B : Finset (Fin n)) (s : ℕ → Finset ℕ) (i : ℕ) :
    T.rest B s i ⊆ s i := filter_subset ..

theorem rest_active (T : Trace d) (B : Finset (Fin n)) :
    active k (T.rest B s) ⊆ active k s := by
  intro i h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.mono (T.rest_sub ..)⟩

theorem Gate.drops (short : T.Short k a s) (g : T.Gate k a s B u) (i : ℕ) (hi : i ∈ active k s)
    (j : ℕ) (hj : j ∈ s i) (inside : T.x j ∈ B) :
    T.x j ∈ T.update B s Z a i := by
  have h := g.init i hi _ (tip_mem ⟨_,hj⟩) _ hj (tip_le hj) inside
  rw [update,ite_eq_left (And.intro (show (s i).Nonempty from ⟨_,hj⟩) h)]
  split
  · rename_i ne
    obtain ⟨hm,ho⟩ := mem_filter.mp (tip_mem ne)
    by_cases le : j ≤ tip (T.rest B s i)
    · refine mem_inter.mpr ⟨inside,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simp only [Bool.false_eq_true,ite_false]
      exact (T.cost j _ le).trans (short.span i hi _ hm j hj)
    exact (ho (g.init i hi _ hm j hj (le_of_not_ge le) inside)).elim
  exact inside

theorem Frame.substep (f : T.Frame k a A s Z) (g : T.Gate k a s B u) :
    T.view k a A (T.rest B s) (T.update B s Z a) ⊆ T.view k a A s Z := by
  intro v hv
  obtain ⟨c,exc⟩ := mem_sdiff.mp hv
  obtain ⟨j,hj,ha,hb⟩ := covered_info
    (fun i h ↦ (T.rest_sub B s i).trans (f.sub i h)) c
  have ne := (mem_filter.mp hj).2
  obtain ⟨p,out⟩ := mem_filter.mp (tip_mem ne)
  change tip (T.rest B s j) ∈ s j at p
  change T.x (tip (T.rest B s j)) ∉ B at out
  have old : v ∈ T.covered k a A s := by
    refine mem_inter.mpr ⟨(mem_inter.mp c).1,mem_biUnion.mpr
      ⟨j,T.rest_active B hj,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    simp only [ite_true]
    linarith [T.cost _ _ (tip_le p),d.tri (T.x (tip (s j))) (T.x (tip (T.rest B s j))) v]
  refine mem_sdiff.mpr ⟨old,?_⟩
  intro bad
  obtain ⟨i,hi,z⟩ := mem_biUnion.mp bad
  by_cases h : (s i).Nonempty ∧ T.x (tip (s i)) ∈ B
  · have ai : i ∈ active k s := mem_filter.mpr ⟨hi,h.1⟩
    exact out (g.slack i ai h.2 _ (by
      linarith [f.guard i ai v z,d.tri (T.x (tip (T.rest B s j))) v (T.x (tip (s i)))]))
  exact exc (mem_biUnion.mpr ⟨i,hi,by rwa [update,ite_eq_right h]⟩)

theorem Frame.advance (f : T.Frame k a A s Z) (g : T.Gate k a s B u)
    (small : T.Small A a) (all : ∀ j, j ≤ T.last → T.block j < k) :
    T.Frame k a A (T.rest B s) (T.update B s Z a) := by
  have sub (i) (hi : i < k) := (T.rest_sub B s i).trans (f.sub i hi)
  have live (i) (hi : i < k) (j) (hj : j ∈ T.stream A i) :
      j ∈ T.rest B s i ↔ T.x j ∈ T.view k a A (T.rest B s) (T.update B s Z a) := by
    constructor
    · intro h
      refine mem_sdiff.mpr ⟨in_covered small sub hi h,?_⟩
      obtain ⟨old,out⟩ := mem_filter.mp h
      have z := (mem_sdiff.mp ((f.live i hi j hj).mp old)).2
      intro bad
      obtain ⟨l,hl,u⟩ := mem_biUnion.mp bad
      unfold update at u
      split_ifs at u
      · exact out (mem_inter.mp u).1
      · exact out u
      exact z (mem_biUnion.mpr ⟨_,hl,u⟩)
    intro h
    have old := (f.live i hi j hj).mpr (f.substep g h)
    refine mem_filter.mpr ⟨old,fun b ↦ (mem_sdiff.mp h).2 ?_⟩
    have lt := mem_range.mpr hi
    exact mem_biUnion.mpr ⟨_,lt,g.drops f.short i (mem_filter.mpr ⟨lt,j,old⟩) j old b⟩
  refine ⟨⟨f.short.pos,f.short.mass,f.short.tiny,?_⟩,sub,live,?_,?_,?_⟩
  · intro i hi j hj l hl
    exact f.short.span i (T.rest_active B hi) j (T.rest_sub _ _ _ hj) l (T.rest_sub _ _ _ hl)
  · intro i j hj l hl le v
    have hi := all j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
    rw [(mem_filter.mp hj).2.2] at hi
    obtain ⟨p,out⟩ := mem_filter.mp ((live i hi j hj).mpr v)
    have q := (f.live i hi l hl).mpr (f.suffix i j hj l hl le (f.substep g v))
    refine (live i hi l hl).mp (mem_filter.mpr ⟨q,?_⟩)
    exact fun inside ↦ out (g.init i (mem_filter.mpr ⟨mem_range.mpr hi,j,p⟩) _ p _ q le inside)
  · intro i hi
    unfold update
    split_ifs
    · exact g.form.inter ((Form.disk ..).up (Nat.zero_le _))
    · exact g.form.up
    exact f.exp i hi
  intro i hi v z
  have ne := (mem_filter.mp hi).2
  have ai := T.rest_active B hi
  unfold update at z
  rw [ite_eq_left ne] at z
  split at z
  · simpa [ball] using (mem_inter.mp z).2
  rename_i hn
  have same : T.rest B s i = s i := by
    refine filter_true_of_mem fun j hj b ↦ hn ⟨(mem_filter.mp ai).2,?_⟩
    exact g.init i ai _ (tip_mem ⟨j,hj⟩) j hj (tip_le hj) b
  rw [same]
  exact f.guard i ai v z

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
