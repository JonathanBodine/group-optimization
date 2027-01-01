import GeneralDeltaIP.AstraWalks.Detours

/-! # Closing a detour and a return path inside a surviving window -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset GroupConstrainedIP roundingCycles_aux_Rounding
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G} {C : Fin t → SimpleCycle D}
  {w : Fin t → ℝ} {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)}
  {S T : Finset (Fin e)} {X : Finset (Fin n)}

omit [AddCommGroup G] in
theorem Free.mono {l} (h : Free D S X l) (le : S ⊆ T) : Free D T X l :=
  fun i hi ↦ ⟨le (h i hi).1,(h i hi).2⟩

omit [AddCommGroup G] in
theorem Free.join {l r} (h : Free D S X l) (g : Free D S X r) : Free D S X (l++r) :=
  fun i hi ↦ (List.mem_append.mp hi).elim (h i) (g i)

def Witness (D : GainMultidigraph (Fin n) (Fin e) G) (S : Finset (Fin e)) (X : Finset (Fin n)) :=
  ∃ C : SimpleCycle D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

private theorem zeroOutside (h : ¬ Witness D S X) {x l} (closed : Follows D x l x)
    (free : Free D S X l) : (l.map D.gain).sum = 0 := by
  by_contra nz
  have out : RationalWalks.Outside D ⊥ l := ⟨⟨x,closed⟩,by simpa using nz⟩
  obtain ⟨R,_,hg,sub⟩ := RationalWalks.extract_correct out
  refine h ⟨R,by simpa using hg,disjoint_left.mpr ?_,fun j hj ↦ (free j (sub.subset hj)).1⟩
  intro v hv
  simp only [SimpleCycle.verts,List.mem_toFinset,List.mem_map] at hv
  obtain ⟨j,hj,rfl⟩ := hv
  exact (free j (sub.subset hj)).2

namespace Contacts

variable (H : Contacts C U)

private theorem bridge (h : Supply C w d a) {l r : ℝ}
    (dis : Disjoint (H.band w l r) X) (sub : H.R.arcs.toFinset ⊆ S)
    {x y} (hx : x ∈ H.R.verts) (hy : y ∈ H.R.verts)
    (lo : l ≤ H.mark w x) (hi : H.mark w y < r) (lt : H.mark w x < H.mark w y) :
    Follows D x (segment H.R x y) y ∧ Free D S X (segment H.R x y) ∧
      ((segment H.R x y).map D.gain).sum = refGain H.R y - refGain H.R x := by
  have le : refIndex H.R x ≤ refIndex H.R y :=
    le_of_not_gt fun g ↦ lt.not_ge (H.mono h g.le)
  refine ⟨roundingCycles_aux_segment_follows _ hx hy le,?_,roundingCycles_aux_segment_gain _ le⟩
  intro j hj
  obtain ⟨mem,onRef,b,c⟩ := roundingCycles_aux_segment_pos H.R hj
  exact ⟨sub (List.mem_toFinset.mpr mem),disjoint_left.mp dis
    (mem_filter.mpr ⟨onRef,lo.trans (H.mono h b),(H.mono h c.le).trans_lt hi⟩)⟩

private theorem close (h : Supply C w d a) {l i j r : ℝ} (ij : i ≤ j)
    (dis : Disjoint (H.band w l r) X) (sub : H.R.arcs.toFinset ⊆ S)
    {P Q : Walk D} (hp : Free D S X P.arcs) (hq : Free D S X Q.arcs)
    (px : P.start ∈ H.band w j r) (py : P.finish ∈ H.band w l i)
    (qx : Q.start ∈ H.band w i j) (qy : Q.finish ∈ H.band w i j)
    (nz : Q.gain ≠ refGain H.R Q.finish - refGain H.R Q.start) : Witness D S X := by
  obtain ⟨a,b,c⟩ := mem_filter.mp px
  obtain ⟨a',b',c'⟩ := mem_filter.mp py
  obtain ⟨u,g,k⟩ := mem_filter.mp qx
  obtain ⟨v,g',k'⟩ := mem_filter.mp qy
  obtain ⟨f,wf,eq⟩ := H.bridge h dis sub a' a b' c (c'.trans_le (ij.trans b))
  obtain ⟨f₁,w₁,e₁⟩ := H.bridge h dis sub a' u b' (by linarith) (by linarith)
  obtain ⟨f₂,w₂,e₂⟩ := H.bridge h dis sub v a (by linarith) c (by linarith)
  by_contra bad
  have zero := zeroOutside bad ((follows_append ..).mpr ⟨_,f,P.follows⟩) (wf.join hp)
  have other := zeroOutside bad ((follows_append ..).mpr ⟨_,f₁,(follows_append ..).mpr
    ⟨_,Q.follows,(follows_append ..).mpr ⟨_,f₂,P.follows⟩⟩⟩) (w₁.join (hq.join (w₂.join hp)))
  simp only [List.map_append,List.sum_append,eq,e₁,e₂] at zero other
  apply nz
  unfold Walk.gain
  rw [← sub_eq_zero]
  calc
    _ = (refGain H.R Q.start - refGain H.R P.finish + ((Q.arcs.map D.gain).sum +
        (refGain H.R P.start - refGain H.R Q.finish + (P.arcs.map D.gain).sum))) -
        (refGain H.R P.start - refGain H.R P.finish + (P.arcs.map D.gain).sum) := by abel
    _ = 0 := by rw [other,zero,sub_self]

theorem patch (h : Supply C w d a) {p : ℝ} (link : Linked C w U p)
    {l i j r : ℝ} (ij : i ≤ j) {c k q : ℕ} (g : Fin q ≃ G) (big : c*q < k) (ck : c < k)
    (A : p + k ≤ ∑ u ∈ H.charged (H.band w l i), w u)
    (B : (k : ℝ) ≤ ∑ u ∈ H.charged (H.band w i j), w u)
    (E : p + k ≤ ∑ u ∈ H.charged (H.band w j r), w u) :
    ∃ S : Finset (Fin e), (∑ u ∈ S, d u) ≤ 3*k*a ∧ ∀ X : Finset (Fin n), X.card ≤ c →
      Disjoint (H.band w l r) X → Witness D (H.R.arcs.toFinset ∪ S) X := by
  have sep : Disjoint (H.band w j r) (H.band w l i) := by
    exact disjoint_left.mpr fun _ s t ↦ (mem_filter.mp t).2.2.not_ge (ij.trans (mem_filter.mp s).2.1)
  obtain ⟨S,b,s⟩ := H.returns h ck link sep E A
  obtain ⟨T,d',t⟩ := H.detours h g big B
  refine ⟨S ∪ T,(costUnion h.non S T).trans (by linarith),fun X hx dis ↦ ?_⟩
  obtain ⟨P,⟨px,py⟩,hp⟩ := s X hx
  obtain ⟨Q,⟨qx,qy,nz⟩,hq⟩ := t X hx
  exact H.close h ij dis subset_union_left
    (hp.mono (subset_union_left.trans subset_union_right))
    (hq.mono (subset_union_right.trans subset_union_right)) px py qx qy nz

end Contacts
end GroupOptimization.GeneralDeltaIP.AstraWalks
