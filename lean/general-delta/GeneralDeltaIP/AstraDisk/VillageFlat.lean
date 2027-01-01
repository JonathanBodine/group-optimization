import GeneralDeltaIP.AstraDisk.Yard

/-! # The topological incidence drawing forbids a cross in the compass -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}
    {L : Set E} {A : Set V} {h : ℕ} {g : WallGraph.Drawing a b L h}

lemma Field.flat [Finite V] (f : Field a b A p)
    (len : 3 ≤ h) (odd : h%2 = 1) (corners : ∀ i, endPoint g i (p i))
    (data : RuralDivision a b (insideEdges a b A) p t) : ¬ Cross g A := by
  have equal (i x) (m : endPoint g i x) : p i = x := by
    obtain ⟨u,k,rfl⟩ := m
    obtain ⟨w,l,e⟩ := corners i
    rw [←e,(shortCorners h len odd).1 i |>.unique l k]
  obtain ⟨_,_,_,_,net⟩ := data.drawing
  have d := f.divides t data.pieces
  have c (i) := d.corners_nodes (mem_range_self i)
  rintro ⟨X,m,Y,n,sep,⟨k,⟨x,l,j⟩,y,r,s⟩,u,⟨z,b,a⟩,w,q,v⟩
  have x0 : p 0 ∈ X := (equal _ _ j).symm ▸ l
  have x2 : p 2 ∈ X := (equal _ _ s).symm ▸ r
  have y1 : p 1 ∈ Y := (equal _ _ a).symm ▸ b
  have y3 : p 3 ∈ Y := (equal _ _ v).symm ▸ q
  have left := d.project (m.trans f.all.ge) (stay _ _ m k) ⟨_,x0,c 0⟩
  have right := d.project (n.trans f.all.ge) (stay _ _ n u) ⟨_,y1,c 1⟩
  exact net.forbid (fun _ h ↦ (data.pieces _ h).2.1)
    (sep.mono inter_subset_left inter_subset_left) left right ⟨x0,c 0⟩ ⟨x2,c 2⟩ ⟨y1,c 1⟩ ⟨y3,c 3⟩

lemma apexField (len : 3 ≤ h) (odd : h%2 = 1)
    {g : WallGraph.Drawing a b (insideEdges a b A) h} (corners : ∀ i, endPoint g i (p i))
    (inj : Injective p) (link : Tied a b univ (A \ outline g)) : Field a b A p := by
  refine field len odd corners inj ?_ link
  intro x m
  rcases endsInside a b _ h g (by omega) m with ⟨e,k,rfl⟩|⟨e,k,rfl⟩
  · exact k.1
  exact k.2

lemma yardField (len : 3 ≤ h) (odd : h%2 = 1)
    {g : WallGraph.Drawing a b univ h} (corners : ∀ i, endPoint g i (p i))
    (inj : Injective p) : Field a b (yard g ∅) p := by
  have q := shortGround a b _ h g ∅ len odd (by simp)
  apply field len odd corners inj q.sub
  rw [q.diff]
  exact q.comp.tied

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
