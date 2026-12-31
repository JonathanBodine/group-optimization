import GeneralDeltaIP.MosaicExpand.Square
import GeneralDeltaIP.GridRead.Results

/-! # Grid and cone minors with interchangeable copies of every label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic.Expand

open Grid Prune Relations Function Replication

variable {m d : ℕ}

theorem grid (m d : ℕ) : HasMinor (gradient (size m d)) (expansion (gradient m) d) := by
  refine (readMinor _ _).mpr ⟨pins m d,edge,edge_inj,edge_out,?_⟩
  ext x
  rw [mem_pinRead,expansion,mem_copies]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨_,⟨sample u,rfl⟩,funext fun t ↦ (agree zero t.1 t.2).symm⟩
  rintro ⟨_,⟨z,rfl⟩,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift d z
  exact ⟨_,⟨u,rfl⟩,zero,funext fun t ↦ agree zero t.1 t.2⟩

def label : Cone m × Fin d → Cone (size m d)
  | (.inl e,a) => .inl (edge (e,a))
  | (.inr v,a) => .inr (spoke (v,a))

theorem label_inj : Injective (label (m := m) (d := d)) := by
  rintro ⟨e|v,a⟩ ⟨f|w,b⟩ eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (edge_inj (Sum.inl.inj eq))
    rfl
  · cases eq
  · cases eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (spoke_inj (Sum.inr.inj eq))
  rfl

theorem read_label {u : Bits (Vertex (size m d))}
    (zero : ∀ e ∈ pins m d, difference _ u e = 0) (t : Cone m × Fin d) :
    rays _ u (label t) = rays m (sample u) t.1 := by
  rcases t with ⟨e|v,a⟩
  · exact agree zero e a
  exact constant zero v.1 v.2 (lane a) 0

theorem grounded (m d : ℕ) : HasMinor (cone (size m d)) (expansion (cone m) d) := by
  refine (readMinor _ _).mpr ⟨Sum.inl '' pins m d,label,label_inj,?_,?_⟩
  · rintro ⟨e|v,a⟩ ⟨i,hi,eq⟩
    · exact edge_out (e,a) ((Sum.inl.inj eq) ▸ hi)
    cases eq
  ext x
  rw [mem_pinRead,expansion,mem_copies]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    have flat : ∀ e ∈ pins m d, difference _ u e = 0 := fun e he ↦ zero _ ⟨e,he,rfl⟩
    exact ⟨_,⟨sample u,rfl⟩,funext fun t ↦ (read_label flat t).symm⟩
  rintro ⟨_,⟨z,rfl⟩,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift d z
  refine ⟨_,⟨u,rfl⟩,?_,funext (read_label zero)⟩
  rintro _ ⟨e,he,rfl⟩
  exact zero e he

end GroupOptimization.GeneralDeltaIP.Mosaic.Expand

namespace GroupOptimization.GeneralDeltaIP.Mosaic

theorem expandGrids : ExpandGrids := by
  intro m d
  exact ⟨Expand.size m d,by unfold Expand.size; omega,Expand.grid m d,Expand.grounded m d⟩

end GroupOptimization.GeneralDeltaIP.Mosaic
