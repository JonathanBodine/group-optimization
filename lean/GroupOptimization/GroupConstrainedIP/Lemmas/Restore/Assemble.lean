import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Bags

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore.Layout

open Polyhedra Matrix StarRefinement Assembly Signed Finset
open scoped Classical

variable {m n p v k l : ℕ} {A : Mat ℤ p n} {K : Graph v n}
  {f : Fin m → Fin n} {T : Fin k → Fin 3 ↪ Fin m} (L : Layout l A K f T)

def baseKey : L.Label ↪ Fin m ⊕ (Fin l × Fin 3) where
  toFun := Sum.elim (fun a ↦ .inl (L.all (.inl a))) .inr
  inj' := by
    rintro (a|b) (c|d) h <;> simp at h ⊢ <;> exact h

def sideKey (z : Fin l) : L.Pairs z ↪ Fin m ⊕ (Fin l × Fin 3) where
  toFun a := match a.1 with
    | none => .inr (z,a.2)
    | some i => .inl (L.all (.inr (i.val,a.2)))
  inj' := by
    rintro ⟨_|i,a⟩ ⟨_|j,b⟩ h <;> simp at h ⊢
    · exact h
    exact ⟨Subtype.ext h.1,h.2⟩

def base (B : L.Main) : Bag m l :=
  ⟨L.r, .cographic B.w B.D, L.root.symm.toEmbedding.trans L.baseKey,
    fun j ↦ .triple (L.fresh j)⟩

def side (z : Fin l) : Bag m l :=
  ⟨L.s z, .graphic 3 (Triples.graph (L.leaf z)), (L.leaf z).symm.toEmbedding.trans (L.sideKey z),
    fun j ↦ if j = z then .triple (Triples.arm (L.leaf z) none) else .empty⟩

variable (B : L.Main)

def bags : Fin (l+1) → Bag m l := Fin.cases (L.base B) L.side

theorem baseAt (a : L.Label) : (L.base B).addr (L.root a) = L.baseKey a := by
  change L.baseKey (L.root.symm (L.root a)) = _
  rw [Equiv.symm_apply_apply]

theorem sideAt (z) (a : L.Pairs z) :
    (L.side z).addr (L.leaf z a) = L.sideKey z a := by
  change L.sideKey z ((L.leaf z).symm (L.leaf z a)) = _
  rw [Equiv.symm_apply_apply]

theorem baseActive (j : Fin l) : (L.base B).Active j := by
  obtain ⟨_,star⟩ := B.markers j
  refine ⟨L.fresh j,rfl,fun t ↦ ?_,star.form,star.extendsAll⟩
  exact L.baseAt B (.inr (j,t))

theorem sideActive (j : Fin l) : (L.side j).Active j := by
  obtain ⟨i,hi⟩ := L.used j
  refine ⟨Triples.arm (L.leaf j) none,?_,fun t ↦ ?_,Triples.form ..,?_⟩
  · simp [side]; rfl
  · exact L.sideAt j (none,t)
  exact Triples.extend _ none (some ⟨i,hi⟩) (by simp)

theorem sideVacant (j u : Fin l) (h : j ≠ u) : (L.side u).Vacant j := by
  refine ⟨by simp [side,h],fun i t ↦ ?_⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (L.leaf u).surjective i
  rw [sideAt]
  cases a with
  | none => exact fun e ↦ h ((Prod.mk.inj (Sum.inr.inj e)).1.symm)
  | some => exact Sum.inl_ne_inr

def owner (a : Fin m) : Fin (l+1) :=
  Sum.elim (fun _ ↦ 0) (fun b ↦ (L.node b.1).succ) (L.all.symm a)

theorem hasOwner (a) : ((L.bags B (L.owner a)).pos a).isSome := by
  obtain ⟨a,rfl⟩ := L.all.surjective a
  rw [Bag.owned,owner,Equiv.symm_apply_apply]
  rcases a with i|⟨i,t⟩
  · exact ⟨_,L.baseAt B (.inl i)⟩
  exact ⟨_,L.sideAt (L.node i) (some ⟨i,rfl⟩,t)⟩

theorem uniqueOwner (a u) (h : ((L.bags B u).pos a).isSome) : u = L.owner a := by
  obtain ⟨i,hi⟩ := ((L.bags B u).owned a).mp h
  cases u using Fin.cases with
  | zero =>
    change Fin L.r at i
    change (L.base B).addr i = _ at hi
    obtain ⟨i,rfl⟩ := L.root.surjective i
    rw [L.baseAt] at hi
    rcases i with i|i
    · have he : L.all (.inl i) = a := Sum.inl.inj hi
      rw [← he,owner,Equiv.symm_apply_apply]; rfl
    exact (Sum.inr_ne_inl hi).elim
  | succ z =>
    change Fin (L.s z) at i
    change (L.side z).addr i = _ at hi
    obtain ⟨⟨b,t⟩,rfl⟩ := (L.leaf z).surjective i
    rw [sideAt] at hi
    cases b with
    | none => exact (Sum.inr_ne_inl hi).elim
    | some j =>
      have he : L.all (.inr (j.val,t)) = a := Sum.inl.inj hi
      rw [← he,owner,Equiv.symm_apply_apply]
      exact congrArg Fin.succ j.property.symm

theorem valid : Valid (L.bags B) := by
  refine ⟨fun a ↦ ⟨_,L.hasOwner B a,L.uniqueOwner B a⟩,?_,?_⟩
  · intro u j h
    change 0 = u ∨ j.succ = u at h
    rcases h with rfl|rfl
    · exact L.baseActive B j
    exact L.sideActive j
  · intro u j h
    change ¬(0 = u ∨ j.succ = u) at h
    cases u using Fin.cases with
    | zero => exact (h (.inl rfl)).elim
    | succ u => exact L.sideVacant j u fun he ↦ h (.inr (congrArg Fin.succ he))

theorem forms : GraphForms (join (L.bags B)) := by
  refine ⟨⟨_,_,rfl,B.con,B.simple⟩,?_,fun u j ↦
    (L.bags B u).shapes j ((L.valid B).either _ u j)⟩
  intro u hn
  cases u using Fin.cases with
  | zero => exact (hn rfl).elim
  | succ z => exact ⟨_,_,rfl,Triples.loopless (L.leaf z)⟩

theorem realized (i : Fin k) : RealizedMarker (join (L.bags B)) (T i) := by
  let z := L.node i
  let b : Option (L.Batch z) := some ⟨i,rfl⟩
  let g := Triples.arm (L.leaf z) b
  let π := (L.reorder i).symm
  refine ⟨z.succ,π.toEmbedding.trans g,fun j ↦ ?_,?_,fun w ↦ ?_⟩
  · apply ((L.side z).atPos).mpr
    change (L.side z).addr (L.leaf z (b,π j)) = _
    rw [sideAt]
    change Sum.inl (T i (L.reorder i ((L.reorder i).symm j))) = _
    rw [Equiv.apply_symm_apply]
  · have he : Set.range (π.toEmbedding.trans g) = Set.range g :=
      π.surjective.range_comp (⇑g)
    change MarkerForm (Set.range (π.toEmbedding.trans g)) (L.side z).D
    rw [he]
    exact Triples.form (L.leaf z) b
  · obtain ⟨y,hy,he⟩ := Triples.extend (L.leaf z) b none (by simp [b]) (w ∘ L.reorder i)
    refine ⟨y,hy,funext fun j ↦ ?_⟩
    change (y ∘ g) (π j) = _
    rw [show y ∘ g = _ from he]
    simp [π]

end GroupOptimization.GroupConstrainedIP.Restore.Layout
