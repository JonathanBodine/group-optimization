import TrimodularChallenges.Border
import TrimodularIP.Sites.ProjectionContract
import TrimodularIP.Linkage.Multi
import TrimodularIP.Linkage.Border

/-! # Bordered minors and marked triples on the public site system -/

namespace GroupOptimization.TrimodularIP
open Matrix Circuits Function Finset Sites Sites.Projection Linkage
open scoped Classical

namespace SiteSystem
variable {A : SiteSystem} {τ : Type}

theorem fiberMinimum_iff {c : Form A.n} {x : Fin A.n → ℝ} :
    A.FiberMinimum c x ↔ Optimal A.D A.I c x :=
  ⟨fun h y hy hz ↦ h y hy (mem_kernel.mp hz),fun h y hy hz ↦ h y hy (mem_kernel.mpr hz)⟩

/-- Different pivots force the indices in the inverse matrix to be distinct. -/
theorem Local.jointColumns (h : A.Local) {u : τ → Fin A.n → ℝ} (hu : Joint A.D u) :
    A.JointColumns u := by
  obtain ⟨f,j,hf,he⟩ := hu.inverse h.rows
  obtain ⟨p,hp,_⟩ := hu
  refine ⟨f,j,hf,?_,he⟩
  intro a b hab
  have eq : u a = u b := by rw [he a,he b,hab]
  by_contra hne
  have e := hp a a
  rw [eq,hp a b,ite_eq_right hne,ite_eq_left rfl] at e
  exact zero_ne_one e

theorem Local.jointWithDirection (h : A.Local) {u : τ → Fin A.n → ℝ} {d : Fin A.n → ℝ}
    (hu : Joint A.D (attachDir d u)) :
    A.JointColumns (fun o : Option τ ↦ o.elim d u) := by
  have he : (fun o : Option τ ↦ o.elim d u) = attachDir d u := by
    funext o
    cases o <;> rfl
  rw [he]
  exact h.jointColumns hu

end SiteSystem

theorem borderedMinors : BorderedMinors := by
  intro A τ _ p r K c u V L₀ trivialKernel h hp hm hr hc hk hn ht hcase
  have fam : LiftFamily A.D A.I p u :=
    ⟨hm,hp,fun t ↦ ⟨r t,(h.lift_iff (hm t) _).mp (hr t),rfl⟩⟩
  have tests : Tests A.D A.I c p u K := by
    refine ⟨fam,hc,fun s hs ↦ ?_⟩
    have he : ∑ t ∈ univ.erase s, u t = V - u s :=
      eq_sub_iff_add_eq.mpr (sum_erase_add _ _ (mem_univ s))
    rw [he]
    exact SiteSystem.fiberMinimum_iff.mp (ht s hs)
  have fixed (y) : L₀ y ↔ Fixed A.D (pinned A.D p u) y := by
    constructor
    · rintro ⟨hy,hz⟩ i (⟨t,rfl⟩ | hi)
      · exact hy t
      apply hz
      change position A.D i (∑ t, u t) = 0
      rw [map_sum]
      exact sum_eq_zero fun t _ ↦ hi t
    intro hy
    exact ⟨fun t ↦ hy _ (.inl ⟨t,rfl⟩),
      fun i hi ↦ hy i (.inr fun t ↦ fam.zero_sum h.localData hi (mem_univ t))⟩
  have vertex : trivialKernel ↔ Vertex A.D p u :=
    ⟨fun hv y hy ↦ hv y ((fixed y).mpr hy),fun hv y hy ↦ hv y ((fixed y).mp hy)⟩
  obtain ⟨z,hz,hd,hy,hb,hex,hj,hj'⟩ := Linkage.borderedMinors h.localData tests hk
    (fun e ↦ hn (SiteSystem.fiberMinimum_iff.mpr e)) (hcase.imp_left vertex.mp)
  refine ⟨z,mem_kernel.mp hz,hd,hy,hb,hex,
    fun hv ↦ h.jointWithDirection (hj (vertex.mp hv)),fun hv ↦ ?_⟩
  obtain ⟨hl,hj''⟩ := hj' (fun e ↦ hv (vertex.mpr e))
  exact ⟨fun y ↦ (fixed y).trans (hl y),fun s hs ↦ h.jointWithDirection (hj'' s hs)⟩

theorem multisiteMarkedTriple : MultisiteMarkedTriple := by
  intro A h hx r hr hk
  obtain ⟨T,hs,ht⟩ := markedTriple h.localData hx ((positionRay_iff h.rows.rounding).mpr hr) hk
  exact ⟨T,hs,(h.marked_iff T).mpr ht⟩

end GroupOptimization.TrimodularIP
