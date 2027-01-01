import GeneralDeltaIP.AstraDisk.Slice

/-! # The face information produced by a crosscut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

structure CutData (U R B D V W : Set Sphere) : Prop where
  split : Splits (U \ R) V W
  closed : closure V ∪ closure W = closure U
  overlap : closure V ∩ closure W = R
  bpoly : PTrace (R ∪ B)
  dpoly : PTrace (R ∪ D)
  bj : Jordan (R ∪ B)
  dj : Jordan (R ∪ D)
  br : Region (R ∪ B)ᶜ V
  dr : Region (R ∪ D)ᶜ W

lemma CutData.make (tr : PTrace (B ∪ D)) (pr : PTrace R)
    (p : Arc x y R) (b : Arc x y B) (d : Arc x y D)
    (meet : B ∩ D = {x,y}) (side : Region (B ∪ D)ᶜ U)
    (sub : R \ {x,y} ⊆ U) :
    ∃ V W, CutData U R B D V W := by
  obtain ⟨V,W,split,j,k,v,w,cl,hit⟩ := crosscuts p.ne p b d meet side sub
  have fin : (B ∩ D).Finite := by rw [meet]; simp
  have flip : PTrace (D ∪ B) := by rw [union_comm]; exact tr
  exact ⟨V,W,split,cl,hit,pr.union (tr.clip b.closed d.closed fin),
    pr.union (flip.clip d.closed b.closed (by rw [inter_comm]; exact fin)),
    j,k,v.1,w.1⟩

lemma CutData.swap (h : CutData U R B D V W) : CutData U R D B W V :=
  ⟨h.split.symm,(union_comm _ _).trans h.closed,(inter_comm _ _).trans h.overlap,
    h.dpoly,h.bpoly,h.dj,h.bj,h.dr,h.br⟩

lemma CutData.avoid (h : CutData U R B D V W) : Disjoint V (closure W) := by
  apply Set.disjoint_left.mpr
  intro z hv hw
  exact (h.split.region.2.1 hv).2 (h.overlap.le ⟨subset_closure hv,hw⟩)

lemma CutData.seam {L M : Set Sphere} (h : CutData U R B D V W)
    (l : IsClosed L) (m : IsClosed M) (sub : L ∩ M ⊆ X)
    (join : R ⊆ ⋃ p ∈ L ∩ M, Y p) : Seam X L M V W U Y :=
  ⟨l,m,sub,h.split.cover.le.trans sdiff_subset,h.avoid,h.swap.avoid,
    h.closed,h.overlap.le.trans join⟩

lemma Slice.bisect (h : Slice X A c x y P Q U) (b : Arc x z B) (d : Arc y z D)
    (cover : B ∪ D = A) (meet : B ∩ D = {z}) :
    ∃ R, Arc c z R ∧ R \ {c,z} ⊆ U ∧ ∃ V W, CutData U R (P ∪ B) (Q ∪ D) V W := by
  have eq : (P ∪ B) ∪ (Q ∪ D) = A ∪ (P ∪ Q) := by rw [← cover]; ac_rfl
  have poly : PTrace ((P ∪ B) ∪ (Q ∪ D)) := eq.symm ▸ h.poly
  have side : Region ((P ∪ B) ∪ (Q ∪ D))ᶜ U := by rw [eq]; exact h.side
  have ba : B ⊆ A := subset_union_left.trans cover.le
  have da : D ⊆ A := subset_union_right.trans cover.le
  have left := h.left.concatenate b (fun w hw hb ↦ h.lp.le ⟨hw,ba hb⟩)
    (by obtain ⟨p,hp⟩ := poly.omit; exact ⟨p,fun m ↦ hp (.inl m)⟩)
  have right := h.right.concatenate d (fun w hw hd ↦ h.rq.le ⟨hw,da hd⟩)
    (by obtain ⟨p,hp⟩ := poly.omit; exact ⟨p,fun m ↦ hp (.inr m)⟩)
  have hit : (P ∪ B) ∩ (Q ∪ D) = {c,z} := by
    refine Subset.antisymm ?_ (subset_inter left.ends right.ends)
    rintro u ⟨hp|hb,hq|hd⟩
    · exact .inl (h.hit.le ⟨hp,hq⟩)
    · have e : u = x := h.lp.le ⟨hp,da hd⟩
      exact .inr (meet.le ⟨e.symm ▸ b.left,hd⟩)
    · have e : u = y := h.rq.le ⟨hq,ba hb⟩
      exact .inr (meet.le ⟨hb,e.symm ▸ d.left⟩)
    exact .inr (meet.le ⟨hb,hd⟩)
  obtain ⟨R,pr,r,sub⟩ := h.poly.crosscut h.circle h.side (.inr (.inl h.left.left))
    (.inl (ba b.right)) left.ne
  exact ⟨R,r,sub,CutData.make poly pr r left right hit side sub⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
