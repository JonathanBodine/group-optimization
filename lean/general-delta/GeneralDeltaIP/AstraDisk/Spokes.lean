import GeneralDeltaIP.AstraDisk.Bisect

/-! # A full polygonal fan for arbitrary cyclic boundary marks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma CutData.slice (cut : CutData U R A B V W) (mx : x ∈ X) (my : y ∈ X)
    (a : Arc x y A) (p : Arc x c P) (q : Arc y c Q)
    (cover : P ∪ Q = R) (hit : P ∩ Q = {c}) (meet : A ∩ R ⊆ {x,y}) :
    Slice X A c x y P Q V := by
  have pn : y ∉ P := fun m ↦ q.ne (hit.le ⟨m,q.left⟩)
  have qn : x ∉ Q := fun m ↦ p.ne (hit.le ⟨p.left,m⟩)
  refine ⟨mx,my,a,p.reverse,q.reverse,?_,?_,hit,?_,?_,?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨p.left,a.left⟩)
    rintro z ⟨zp,za⟩
    rcases meet ⟨za,cover.le (.inl zp)⟩ with e|e
    · exact e
    exact (pn ((mem_singleton_iff.mp e) ▸ zp)).elim
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨q.left,a.right⟩)
    rintro z ⟨zq,za⟩
    rcases meet ⟨za,cover.le (.inr zq)⟩ with e|e
    · exact (qn (e ▸ zq)).elim
    exact e
  · rw [cover,union_comm]; exact cut.bpoly
  · rw [cover,union_comm]; exact cut.bj
  rw [cover,union_comm]; exact cut.br

theorem spokes : Spokes := by
  intro C poly j U u X sub fin many
  obtain ⟨x,mx,y,my,ne⟩ := many
  obtain ⟨A,B,a,b,cover,meet⟩ := j.twoArcs (sub mx) (sub my) ne
  obtain ⟨R,pr,r,inc⟩ := poly.crosscut j u (sub mx) (sub my) ne
  obtain ⟨c,hc⟩ := r.middle
  obtain ⟨P,Q,p,q,union,hit⟩ := r.split hc
  have side : Region (A ∪ B)ᶜ U := by rw [cover]; exact u
  have tr : PTrace (A ∪ B) := by rw [cover]; exact poly
  obtain ⟨V,W,cut⟩ := CutData.make tr pr r a b meet side inc
  have sep : (A ∪ B) ∩ R ⊆ {x,y} := by
    rintro z ⟨hz,hr⟩
    exact by_contra fun no ↦ side.2.1 (inc ⟨hr,no⟩) hz
  have l := cut.slice mx my a p q union hit ((inter_subset_inter_left _ subset_union_left).trans sep)
  have m := cut.swap.slice mx my b p q union hit
    ((inter_subset_inter_left _ subset_union_right).trans sep)
  obtain ⟨Y,G,g,yp,yq⟩ := l.realize fin
  obtain ⟨F,H,h,fp,fq⟩ := m.realize fin
  have seam : Seam X A B V W U Y := by
    apply cut.seam a.closed b.closed
    · rw [meet]
      exact insert_subset mx (singleton_subset_iff.mpr my)
    rw [meet]
    simp [yp,yq,union]
  have agree : ∀ p ∈ A ∩ B, Y p = F p := by
    rw [meet]
    simp [yp,yq,fp,fq]
  obtain ⟨Z,K,f,_,_⟩ := g.merge h seam agree
  rw [cover] at f
  obtain ⟨w,rfl⟩ := pr.plane hc.1
  refine ⟨w,inc hc,Z,K,f,?_⟩
  intro t ht z hz
  obtain ⟨_,_,cl,avoid⟩ := f.spoke t ⟨sub ht,ht⟩
  have mem := cl hz.1
  rw [j.closure u] at mem
  exact mem.resolve_right (fun h ↦ hz.2 (avoid ⟨hz.1,h⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
