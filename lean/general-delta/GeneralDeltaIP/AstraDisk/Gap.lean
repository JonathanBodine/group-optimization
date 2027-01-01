import GeneralDeltaChallenges.AstraDiskSpokes
import GeneralDeltaIP.AstraDisk.Spans
import GeneralDeltaIP.AstraDisk.Glue

/-! # Subdividing a boundary at marked points -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma Gap.mono (h : Gap X A C) (sub : A ⊆ B) : Gap X B C :=
  ⟨h.1.trans sub,h.2⟩

lemma Gap.mid (h : Gap X A C) : (C \ X).Nonempty := by
  obtain ⟨_,_,_,_,_,arc,sub⟩ := h
  obtain ⟨z,hz,no⟩ := arc.middle
  exact ⟨z,hz,fun m ↦ no (sub ⟨hz,m⟩)⟩

lemma Gap.split (h : Gap X (A ∪ B) C) (ha : IsClosed A) (hb : IsClosed B)
    (hit : A ∩ B ⊆ X) : Gap X A C ∨ Gap X B C := by
  obtain ⟨sub,x,hx,y,hy,arc,ends⟩ := h
  have fit : C \ {x,y} ⊆ A ∨ C \ {x,y} ⊆ B := by
    by_contra! no
    obtain ⟨u,hu,hua⟩ := Set.not_subset.mp no.1
    obtain ⟨v,hv,hvb⟩ := Set.not_subset.mp no.2
    obtain ⟨w,hw,hw'⟩ := isPreconnected_closed_iff.mp arc.remove.1.2 A B ha hb
      (sdiff_subset.trans sub) ⟨v,hv,(sub hv.1).resolve_right hvb⟩
      ⟨u,hu,(sub hu.1).resolve_left hua⟩
    exact hw.2 (ends ⟨hw.1,hit hw'⟩)
  rcases fit with fit|fit
  · exact .inl ⟨arc.remove.2.ge.trans (closure_minimal fit ha),x,hx,y,hy,arc,ends⟩
  exact .inr ⟨arc.remove.2.ge.trans (closure_minimal fit hb),x,hx,y,hy,arc,ends⟩

lemma Gap.unique (h : Gap X A C) (arc : Arc x y A) (ends : A ∩ X ⊆ {x,y}) : C = A := by
  obtain ⟨sub,u,hu,v,hv,c',_⟩ := h
  have left := ends ⟨sub c'.left,hu⟩
  have right := ends ⟨sub c'.right,hv⟩
  simp only [mem_insert_iff,mem_singleton_iff] at left right
  rcases left with rfl|rfl <;> rcases right with l|l
  · exact (c'.ne l.symm).elim
  · exact c'.eq_of_subset (l.symm ▸ arc) sub
  · exact c'.eq_of_subset (l.symm ▸ arc.reverse) sub
  exact (c'.ne l.symm).elim

lemma fence_eq (p : Arc x y A) (hx : x ∈ X) (hy : y ∈ X) (ends : A ∩ X ⊆ {x,y}) :
    fence X Y A = A ∪ (Y x ∪ Y y) := by
  have eq : A ∩ X = {x,y} := Subset.antisymm ends
    (insert_subset ⟨p.left,hx⟩ (singleton_subset_iff.mpr ⟨p.right,hy⟩))
  simp [fence,eq]

lemma fence_congr (h : ∀ x ∈ A ∩ X, Y x = F x) : fence X Y A = fence X F A := by
  unfold fence
  exact congrArg (A ∪ ·) (iUnion₂_congr h)

lemma Fan.replace (fan : Fan X C c U Y G) (spokes : ∀ x ∈ C ∩ X, F x = Y x)
    (cells : ∀ A, Gap X C A → H A = G A) : Fan X C c U F H := by
  refine ⟨fan.rim,fun x hx ↦ ?_,fun x hx y hy ne ↦ ?_,fun A h ↦ ?_,
    fun A h x hx ↦ ?_,fun A B ha hb ne ↦ ?_,?_⟩
  · rw [spokes x hx]
    exact fan.spoke x hx
  · rw [spokes x hx,spokes y hy]
    exact fan.meet x hx y hy ne
  · rw [cells A h,fence_congr (Y := F) (F := Y) (fun x hx ↦ spokes x ⟨h.1 hx.1,hx.2⟩)]
    exact fan.disk A h
  · rw [cells A h,spokes x hx]
    exact fan.avoid A h x hx
  · rw [cells A ha,cells B hb]
    exact fan.apart A B ha hb ne
  rw [fan.cover]
  exact iUnion₂_congr fun A h ↦ congrArg closure (cells A h).symm

end GroupOptimization.GeneralDeltaIP.Astra.Disk
