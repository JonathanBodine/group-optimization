import GeneralDeltaIP.MosaicExpand.Axis

/-! # Parallel edge and spoke representatives after contracting grid squares -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic.Expand

open Grid Prune Relations Function Replication

variable {m d : ℕ}

def pins (m d : ℕ) : Set (Edge (size m d)) :=
  {e | Sum.elim (fun x ↦ block x.1.castSucc = block x.1.succ)
    (fun x ↦ block x.2.castSucc = block x.2.succ) e}

def lane (a : Fin d) : Fin (d+101) := ⟨a.val,by omega⟩

def edge : Edge m × Fin d → Edge (size m d)
  | (.inl (i,j),a) => .inl (seam d i,pt j (lane a))
  | (.inr (i,j),a) => .inr (pt i (lane a),seam d j)

def spoke (t : Vertex m × Fin d) : Vertex (size m d) :=
  (pt t.1.1 (lane t.2),pt t.1.2 0)

theorem lane_inj : Injective (lane (d := d)) :=
  fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (d+101)) h)

theorem edge_inj : Injective (edge (m := m) (d := d)) := by
  rintro ⟨⟨i,j⟩|⟨i,j⟩,a⟩ ⟨⟨k,l⟩|⟨k,l⟩,b⟩ eq
  · obtain ⟨h,g⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact Prod.ext (congrArg Sum.inl (Prod.ext (seam_inj h) (pt_inj g).1))
      (lane_inj (pt_inj g).2)
  · cases eq
  · cases eq
  obtain ⟨h,g⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact Prod.ext (congrArg Sum.inr (Prod.ext (pt_inj h).1 (seam_inj g)))
    (lane_inj (pt_inj h).2)

theorem spoke_inj : Injective (spoke (m := m) (d := d)) := by
  intro x y eq
  obtain ⟨h,g⟩ := Prod.mk.inj eq
  exact Prod.ext (Prod.ext (pt_inj h).1 (pt_inj g).1) (lane_inj (pt_inj h).2)

theorem edge_out (t : Edge m × Fin d) : edge t ∉ pins m d := by
  rcases t with ⟨⟨i,j⟩|⟨i,j⟩,a⟩
  · exact seam_out i
  exact seam_out j

def sample (u : Bits (Vertex (size m d))) : Bits (Vertex m) :=
  fun v ↦ u (pt v.1 0,pt v.2 0)

variable {u : Bits (Vertex (size m d))}

theorem constant (zero : ∀ e ∈ pins m d, difference _ u e = 0)
    (i j : Fin (m+1)) (a b : Fin (d+101)) :
    u (pt i a,pt j b) = sample u (i,j) := by
  have x := flat (fun t ↦ u (t,pt j b))
    (fun k hk ↦ sub_eq_zero.mp (zero (.inl (k,pt j b)) hk)) i a
  have y := flat (fun t ↦ u (pt i 0,t))
    (fun k hk ↦ sub_eq_zero.mp (zero (.inr (pt i 0,k)) hk)) j b
  exact x.trans y

theorem agree (zero : ∀ e ∈ pins m d, difference _ u e = 0) (e : Edge m) (a : Fin d) :
    difference _ u (edge (e,a)) = difference m (sample u) e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · change u ((seam d i).castSucc,pt j (lane a)) - u ((seam d i).succ,pt j (lane a)) = _
    rw [left,right,constant zero,constant zero]
    rfl
  change u (pt i (lane a),(seam d j).castSucc) - u (pt i (lane a),(seam d j).succ) = _
  rw [left,right,constant zero,constant zero]
  rfl

theorem lift (d : ℕ) (z : Bits (Vertex m)) :
    ∃ u : Bits (Vertex (size m d)), (∀ e ∈ pins m d, difference _ u e = 0) ∧ sample u = z := by
  refine ⟨fun v ↦ z (block v.1,block v.2),?_,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩) h
    · exact sub_eq_zero.mpr (congrArg (fun t ↦ z (t,block j))
        (show block i.castSucc = block i.succ from h))
    exact sub_eq_zero.mpr (congrArg (fun t ↦ z (block i,t))
      (show block j.castSucc = block j.succ from h))
  funext v
  simp [sample]

end GroupOptimization.GeneralDeltaIP.Mosaic.Expand
