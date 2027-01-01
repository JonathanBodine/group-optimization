import GeneralDeltaIP.AstraDisk.CutData

/-! # Recursing on the number of remaining marks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma Slice.child (h : Slice X A c x y P Q U) (hz : z ∈ X) (b : Arc x z B)
    (ba : B ⊆ A) (r : Arc c z R) (sub : R \ {c,z} ⊆ U)
    (cut : CutData U R (P ∪ B) D V W) : Slice X B c x z P R V := by
  have eq : B ∪ (P ∪ R) = R ∪ (P ∪ B) := by ac_rfl
  have out : ∀ u ∈ P ∪ A, u ∈ R → u ∈ ({c,z} : Set Sphere) := by
    intro u hu hr
    by_contra no
    apply h.side.2.1 (sub ⟨hr,no⟩)
    exact hu.elim (fun hp ↦ .inr (.inl hp)) Or.inl
  refine ⟨h.mark,hz,b,h.left,r,?_,?_,?_,?_,?_,?_⟩
  · exact Subset.antisymm ((inter_subset_inter_right P ba).trans h.lp.le)
      (singleton_subset_iff.mpr ⟨h.left.right,b.left⟩)
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨r.right,b.right⟩)
    rintro u ⟨hr,hb⟩
    rcases out _ (.inr (ba hb)) hr with e|e
    · subst u
      exact (h.left.ne (h.lp.le ⟨h.left.left,ba hb⟩)).elim
    exact e
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨h.left.left,r.left⟩)
    rintro u ⟨hp,hr⟩
    rcases out _ (.inl hp) hr with e|e
    · exact e
    have hz' : z ∈ P := (mem_singleton_iff.mp e) ▸ hp
    exact (b.ne (mem_singleton_iff.mp (h.lp.le ⟨hz',ba b.right⟩)).symm).elim
  · rw [eq]; exact cut.bpoly
  · rw [eq]; exact cut.bj
  rw [eq]; exact cut.br

lemma Slice.smaller (h : Slice X A c x y P Q U) (fin : X.Finite)
    (_b : Arc x z B) (d : Arc y z D)
    (cover : B ∪ D = A) (meet : B ∩ D = {z}) :
    (B ∩ X).ncard < (A ∩ X).ncard := by
  apply Set.ncard_lt_ncard _ (fin.inter_of_right _)
  refine ⟨inter_subset_inter_left _ (subset_union_left.trans cover.le),fun bad ↦ ?_⟩
  have hy := bad ⟨h.arc.right,h.mark'⟩
  exact d.ne (meet.le ⟨hy.1,d.left⟩)

lemma Slice.realize (fin : X.Finite) (s : Slice X A c x y P Q U) :
    ∃ Y G, Fan X A c U Y G ∧ Y x = P ∧ Y y = Q := by
  suffices aux : ∀ n : ℕ, ∀ {A x y P Q U}, Slice X A c x y P Q U → (A ∩ X).ncard < n →
      ∃ Y G, Fan X A c U Y G ∧ Y x = P ∧ Y y = Q from aux _ s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro A x y P Q U h lim
    by_cases ends : A ∩ X ⊆ {x,y}
    · exact h.base ends
    obtain ⟨z,⟨za,zx⟩,off⟩ := Set.not_subset.mp ends
    obtain ⟨B,D,b,d,cover,meet⟩ := h.arc.split ⟨za,off⟩
    obtain ⟨R,r,sub,V,W,cut⟩ := h.bisect b d cover meet
    have h₁ := h.child zx b (subset_union_left.trans cover.le) r sub cut
    have h₂ := h.swap.child zx d (subset_union_right.trans cover.le) r sub cut.swap
    obtain ⟨Y,G,fan,xp,zr⟩ := ih h₁ ((h.smaller fin b d cover meet).trans_le (Nat.le_of_lt_succ lim))
    have lt := h.swap.smaller fin d b ((union_comm _ _).trans cover) ((inter_comm _ _).trans meet)
    obtain ⟨F,H,fan',yq,zr'⟩ := ih h₂ (lt.trans_le (Nat.le_of_lt_succ lim))
    have seam : Seam X B D V W U Y := by
      apply cut.seam b.closed d.closed
      · rw [meet]
        exact singleton_subset_iff.mpr zx
      rw [meet]
      simp [zr]
    have agree : ∀ p ∈ B ∩ D, Y p = F p := by
      rw [meet]
      simp [zr,zr']
    obtain ⟨Z,K,f,l,m⟩ := fan.merge fan' seam agree
    rw [cover] at f
    exact ⟨Z,K,f,(l _ ⟨b.left,h.mark⟩).trans xp,(m _ ⟨d.left,h.mark'⟩).trans yq⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
