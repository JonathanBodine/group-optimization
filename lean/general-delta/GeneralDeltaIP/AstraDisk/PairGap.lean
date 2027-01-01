import GeneralDeltaIP.AstraDisk.Scene

/-! # Compactness separates pixels except near shared marks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

def along (x d y : XY) := ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d

lemma opposite {d : XY} (l : along x d y) (k : along x (-d) z) :
    x ∈ segment ℝ y z := by
  obtain ⟨u,p,rfl⟩ := l
  obtain ⟨v,q,rfl⟩ := k
  rcases (add_nonneg p q).eq_or_lt with e|e
  · rw [show u = 0 from by linarith,zero_smul,add_zero]
    exact left_mem_segment ..
  refine ⟨v/(u+v),u/(u+v),div_nonneg q e.le,div_nonneg p e.le,
    by rw [← add_div,add_comm v,div_self e.ne'],?_⟩
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,← add_div,add_comm v,div_self e.ne',
    one_smul,smul_neg,smul_neg,smul_smul,smul_smul]
  rw [show v / (u+v) * u = u / (u+v) * v by ring]
  abel

def capture (Y : Set XY) (z : XY × XY) :=
  ∀ q : XY, ∀ h : ℝ, z.1 ∈ closedBall q h → z.2 ∈ closedBall q h →
    (Y ∩ closedBall q h).Nonempty

lemma LocalRay.cross {Y : Set XY} {d : XY} (l : LocalRay A x d)
    (k : LocalRay B x (-d)) (m : x ∈ Y) :
    ∀ᶠ z : XY × XY in 𝓝 (x,x), z ∈ A ×ˢ B → capture Y z := by
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually l.only,
    (continuous_snd.tendsto (x,x)).eventually k.only] with z u v hz q h a b
  exact ⟨_,m,(convex_closedBall q h).segment_subset a b (opposite (u hz.1) (v hz.2))⟩

lemma pairGap (ca : IsCompact A) (cb : IsCompact B) {Y : Set XY}
    (u : ∀ x ∈ A ∩ B, ∀ᶠ z : XY × XY in 𝓝 (x,x), z ∈ A ×ˢ B → capture Y z) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ q : XY,
      (A ∩ closedBall q (h/2)).Nonempty → (B ∩ closedBall q (h/2)).Nonempty →
      (Y ∩ closedBall q (h/2)).Nonempty := by
  let T := {z : XY × XY | z ∈ A ×ˢ B → capture Y z}
  let F := fun z : XY × XY ↦ dist z.1 z.2
  have k := (((ca.prod cb).diff (isOpen_interior (s:=T))).image
    (show Continuous F by unfold F; fun_prop)).isClosed
  have off : 0 ∉ F '' (A ×ˢ B \ interior T) := by
    rintro ⟨⟨x,y⟩,⟨⟨v,w⟩,no⟩,e⟩
    obtain rfl : x = y := dist_eq_zero.mp e
    exact no (mem_interior_iff_mem_nhds.mpr (u x ⟨v,w⟩))
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (k.isOpen_compl.mem_nhds off)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with h l q a b
  obtain ⟨x,m,r⟩ := a
  obtain ⟨y,n,t⟩ := b
  have z : (x,y) ∈ interior T := by
    by_contra no
    have lt : dist x y < ε := by
      linarith [mem_closedBall.mp r,mem_closedBall.mp t,dist_triangle_right x y q,show h < ε from l]
    exact sub (show dist x y ∈ ball (0 : ℝ) ε from by simpa using lt)
      ⟨_,⟨⟨m,n⟩,no⟩,rfl⟩
  exact (show (x,y) ∈ T from interior_subset z) ⟨m,n⟩ q _ r t

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
