import TrimodularIP.Caps.Remove

/-! # Site relabeling of cap and graph properties -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' T' S' : Finset ι'} {μ : Fin n → ℝ}
  {h : LocalData D F γ I} {h' : LocalData D' F' γ' I'}
  {m : SitesMap D F D' F' d I I'} {U : Finset ι} {U' : Finset ι'}


theorem preimageSite (hs : m.Correspond S S') {j : ι'} (hj : j ∈ S') :
    ∃ i : I, i.val ∈ S ∧ (m.e i).val = j := by
  obtain ⟨i,hi⟩ := m.e.surjective (⟨j,hs.2.1 hj⟩ : I')
  exact ⟨i,(hs.2.2 i).mp (by rw [hi];exact hj),congrArg Subtype.val hi⟩

theorem sameSubset (hs : m.Correspond S S') (ht : m.Correspond T T') :
    S ⊆ T ↔ S' ⊆ T' := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := preimageSite hs hi
    exact (ht.2.2 j).mpr (h hj)
  intro h i hi
  let t : I := ⟨i,hs.1 hi⟩
  exact (ht.2.2 t).mp (h ((hs.2.2 t).mpr hi))

theorem sameTargets (hs : m.Correspond S S') (ht : m.Correspond S T') : S' = T' :=
  Subset.antisymm ((sameSubset hs ht).mp Subset.rfl) ((sameSubset ht hs).mp Subset.rfl)

theorem allSites (m : SitesMap D F D' F' d I I') : m.Correspond I I' :=
  ⟨Subset.rfl,Subset.rfl,fun i ↦ iff_of_true (m.e i).property i.property⟩

theorem samePair (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (m : SitesMap D F D' F' d I I') (i j : I) :
    Hit h {i.val,j.val} ↔ Hit h' {(m.e i).val,(m.e j).val} := by
  simpa only [singleton_union] using ((SitesMap.Correspond.single m i).union
    (SitesMap.Correspond.single m j)).hit h h'

theorem sameTriple (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (m : SitesMap D F D' F' d I I') (i j k : I) :
    Hit h {i.val,j.val,k.val} ↔ Hit h' {(m.e i).val,(m.e j).val,(m.e k).val} := by
  simpa only [singleton_union] using ((SitesMap.Correspond.single m i).union
    ((SitesMap.Correspond.single m j).union (SitesMap.Correspond.single m k))).hit h h'

theorem neSites (m : SitesMap D F D' F' d I I') {i j : I} :
    (m.e i).val ≠ (m.e j).val ↔ i.val ≠ j.val := by simp

theorem Complete.transfer (hc : Complete h) (h' : LocalData D' F' γ' I')
    (m : SitesMap D F D' F' d I I') : Complete h' := by
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := preimageSite (allSites m) hi
  obtain ⟨b,hb,rfl⟩ := preimageSite (allSites m) hj
  exact (samePair h h' m a b).mp (hc _ ha _ hb ((neSites m).mp hij))

theorem Cap.transfer (hc : Cap h S) (h' : LocalData D' F' γ' I')
    (hs : m.Correspond S S') : Cap h' S' := by
  refine ⟨hs.2.1,?_,?_⟩
  · intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := preimageSite hs hi
    obtain ⟨b,hb,rfl⟩ := preimageSite hs hj
    exact (samePair h h' m a b).mp (hc.pair _ ha _ hb ((neSites m).mp hij))
  intro i hi j hj k hk hij hik hjk
  obtain ⟨a,ha,rfl⟩ := preimageSite hs hi
  obtain ⟨b,hb,rfl⟩ := preimageSite hs hj
  obtain ⟨e,he,rfl⟩ := preimageSite hs hk
  exact mt (sameTriple h h' m a b e).mpr (hc.triple _ ha _ hb _ he
    ((neSites m).mp hij) ((neSites m).mp hik) ((neSites m).mp hjk))

theorem returnLeaves (h : LocalData D F γ I) (hs : m.Correspond S S') (l : I)
    (hc : Cap h' (insert (m.e l).val S') ∨ FullStar h' S' (m.e l).val) :
    Cap h (insert l.val S) ∨ FullStar h S l.val := by
  rcases hc with hc|⟨i,hi,he⟩
  · have hd : m.Correspond (insert l.val S) (insert (m.e l).val S') := by
      simpa using (SitesMap.Correspond.single m l).union hs
    exact .inl (hc.transfer h hd.symm)
  obtain ⟨i',hi',rfl⟩ := preimageSite hs hi
  refine .inr ⟨_,hi',fun j hj k hk hjk ↦ ?_⟩
  let a : I := ⟨j,hs.1 hj⟩
  let b : I := ⟨k,hs.1 hk⟩
  have htest := he _ ((hs.2.2 a).mpr hj) _ ((hs.2.2 b).mpr hk) ((neSites m).mpr hjk)
  change Hit h {l.val,a.val,b.val} ↔ a.val = i'.val ∨ b.val = i'.val
  rw [sameTriple h h' m l a b,htest]
  simp

end GroupOptimization.TrimodularIP.Caps
