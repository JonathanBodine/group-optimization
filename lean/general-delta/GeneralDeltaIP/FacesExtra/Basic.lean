import GeneralDeltaChallenges.Faces

/-! # Choosing a face for a loop or a parallel edge -/

namespace GroupOptimization.GeneralDeltaIP.Faces.Addition

open Relations WallGraph Angular
open scoped Classical

variable {E V F : Type} {n : ℕ} {a b : E → V} {H : Set E} {p : Fin n → V}
    {c d : E → F} {q : Fin n → F} {e : E}

def Anchor (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) (v : V) (u : F) :=
  ∀ f : Bits F, (∀ i ∈ H, incident a b v i → f (c i) = f (d i)) →
    (∀ i ∈ H, incident a b v i → f (c i) = f u ∧ f (d i) = f u) ∧
      ∀ k, p k = v ∨ p (finRotate n k) = v → f (q k) = f u

theorem anchor [Nonempty F] (around : adjacent a b H p c d q) (v : V) :
    ∃ u, Anchor a b H p c d q v u := by
  by_cases hit : ∃ i ∈ H, incident a b v i
  · obtain ⟨i,hi,touch⟩ := hit
    refine ⟨c i,?_⟩
    intro f eq
    obtain ⟨z,edges,gaps⟩ := around v f eq
    rw [(edges i hi touch).1]
    exact ⟨edges,gaps⟩
  by_cases gap : ∃ k, p k = v ∨ p (finRotate n k) = v
  · obtain ⟨k,hk⟩ := gap
    refine ⟨q k,?_⟩
    intro f eq
    obtain ⟨z,edges,gaps⟩ := around v f eq
    rw [gaps k hk]
    exact ⟨edges,gaps⟩
  exact ⟨Classical.arbitrary F,fun _ _ ↦
    ⟨fun i hi h ↦ (hit ⟨i,hi,h⟩).elim,fun k hk ↦ (gap ⟨k,hk⟩).elim⟩⟩

structure Site (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) (e j : E) (u : F) : Prop where
  value : ∀ x : Bits V, Surface.word a b H x j = Clique.cuts a b x e
  split : j ∈ H → c j = u ∧ ∀ v, incident a b v j → incident a b v e
  base : ∀ v, incident a b v e → Anchor a b H p c d q v u

theorem site [Nonempty F] (around : adjacent a b H p c d q) (out : e ∉ H)
    (extra : a e = b e ∨ Adj a b H (a e) (b e)) :
    ∃ j u, Site a b H p c d q e j u := by
  rcases extra with loop|⟨j,hj,ends⟩
  · obtain ⟨u,ok⟩ := anchor around (a e)
    refine ⟨e,u,?_,fun h ↦ (out h).elim,?_⟩
    · intro x
      change H.indicator (Clique.cuts a b x) e = x (a e) + x (b e)
      rw [Set.indicator_of_notMem out,loop,CharTwo.add_self_eq_zero]
    intro v hv
    have eq := hv.elim id (loop.trans ·)
    exact eq ▸ ok
  have same (v) : incident a b v j ↔ incident a b v e := by
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [incident,l,r,or_comm]
  refine ⟨j,c j,?_,fun _ ↦ ⟨rfl,fun v ↦ (same v).mp⟩,?_⟩
  · intro x
    change H.indicator (Clique.cuts a b x) j = x (a e) + x (b e)
    rw [Set.indicator_of_mem hj]
    change x (a j) + x (b j) = _
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp only [l,r,add_comm]
  intro v hv f eq
  obtain ⟨z,edges,gaps⟩ := around v f eq
  rw [(edges j hj ((same v).mpr hv)).1]
  exact ⟨edges,gaps⟩

theorem cycle_iff [Fintype E] {j : E} {u : F} (site : Site a b H p c d q e j u)
    (out : e ∉ H) (z : Bits E) (s : Bits (Fin n)) :
    cycle a b (insert e H) p z s ↔ cycle a b H p (z + Pi.single j (z e)) s := by
  unfold cycle
  apply forall_congr'
  intro x
  have eq : Surface.word a b (insert e H) x =
      Surface.word a b H x + Pi.single e (Clique.cuts a b x e) := by
    funext i
    change (insert e H).indicator (Clique.cuts a b x) i =
      H.indicator (Clique.cuts a b x) i + (Pi.single e (Clique.cuts a b x e) : Bits E) i
    by_cases h : i = e
    · subst i
      simp [out]
    by_cases hi : i ∈ H <;> simp [h,hi]
  rw [eq,add_dotProduct,single_dotProduct,dotProduct_add,dotProduct_single,site.value]

end GroupOptimization.GeneralDeltaIP.Faces.Addition
