import GeneralDeltaIP.PruneRead.Potentials

/-! # Reading the grid and the grounded cone on the sampled panel -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Binary Grid Relations Function

namespace LineRead

variable {n m : ℕ} {r s : Fin (m+1) ↪o Fin (n+1)}
    {a b : Fin m → Fin n} {p q : Fin (n+1) → Fin (m+1)}

def label (r s : Fin (m+1) ↪o Fin (n+1)) (a b : Fin m → Fin n) : Cone m → Cone n :=
  Sum.map (edge r s a b) (vertex r s)

theorem label_inj (hr : Axis r a p) (hs : Axis s b q) : Injective (label r s a b) := by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (edge_inj hr hs (Sum.inl.inj eq))
  · cases eq
  · cases eq
  exact congrArg Sum.inr (vertex_inj (r := r) (s := s) (Sum.inr.inj eq))

theorem align_rays (hr : Axis r a p) (hs : Axis s b q) (u : Bits (Vertex n))
    (zero : ∀ e ∈ pins r s a b, difference n u e = 0) :
    rays n u ∘ label r s a b = rays m (u ∘ vertex r s) := by
  funext i
  cases i with
  | inl e => exact congrFun (align hr hs u zero) e
  | inr v => rfl

theorem grounded (hr : Axis r a p) (hs : Axis s b q) :
    HasMinor (project (cone n) (panel r s)) (cone m) := by
  refine retained (P := Sum.inl '' pins r s a b) (label_inj hr hs) ?_ ?_ ?_ ?_
  · rintro _ ⟨e,he,rfl⟩
    exact sub he
  · rintro (e|v)
    · exact inside e
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro (e|v) ⟨j,hj,eq⟩
    · exact off e ((Sum.inl.inj eq) ▸ hj)
    cases eq
  ext y
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨_,(align_rays hr hs u (fun i hi ↦ zero _ ⟨i,hi,rfl⟩)).symm⟩
  rintro ⟨z,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift hr hs z
  refine ⟨_,⟨u,rfl⟩,?_,align_rays hr hs u zero⟩
  rintro _ ⟨e,he,rfl⟩
  exact zero e he

end LineRead

theorem readLines_of_axis (make : MakeAxis) : ReadLines := by
  intro n m r s
  obtain ⟨a,p,hr⟩ := make r
  obtain ⟨b,q,hs⟩ := make s
  exact ⟨LineRead.grid hr hs,LineRead.grounded hr hs⟩

end GroupOptimization.GeneralDeltaIP.Prune
