module

public import GroupOptimization.Wall.Localization
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Majority components from small sides of separations

Paper II, Appendix C. A variable bound on a small side serves both
the exact 4h endpoint in the cycle theorem (`wall:sets`) and the arbitrary-intersection
returns in Lemma C.1. This generalizes RootedWall.component_at_cut.
-/

namespace GroupOptimization.WallBridge

open DirectedPaths LinkageWall BrambleWall RootedWall Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {T Z : Finset V} {r : ℕ} {g : ℕ → ℕ}

/-- Count the separator on both sides. -/
@[expose] public def SmallSide (D : Digraph V) (T : Finset V) (r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ A B : Finset V, DirectedSeparation D A B →
    (A ∩ B).card < r →
      (T ∩ A).card ≤ g (A ∩ B).card ∨ (T ∩ B).card ≤ g (A ∩ B).card

private theorem heavy {n : ℕ} (large : 4*n < T.card) (size : Z.card ≤ n)
    (sep : ∀ A B : Finset V, DirectedSeparation D A B → A ∩ B = Z →
      (T ∩ A).card ≤ n ∨ (T ∩ B).card ≤ n) :
    ∃ C, IsSCCAfter D Z C ∧ T.card < 2*(T ∩ C).card ∧ (T \ C).card ≤ 2*n := by
  classical
  obtain ⟨b,order⟩ := exists_sccOrder (cut D Z)
  let L (k : ℤ) := Finset.univ.filter fun x ↦ x ∈ Z ∨ b x ≤ k
  let R (k : ℤ) := Finset.univ.filter fun x ↦ x ∈ Z ∨ k < b x
  have ml (k : ℤ) (x : V) : x ∈ L k ↔ x ∈ Z ∨ b x ≤ k := by simp [L]
  have mr (k : ℤ) (x : V) : x ∈ R k ↔ x ∈ Z ∨ k < b x := by simp [R]
  have sides (k : ℤ) : (T ∩ L k).card ≤ n ∨ (T ∩ R k).card ≤ n := by
    have inter : L k ∩ R k = Z := by
      ext x
      by_cases hx : x ∈ Z <;> simp [ml,mr,hx]
    have ds : DirectedSeparation D (L k) (R k) := by
      constructor
      · ext x
        simp only [Finset.mem_union,ml,mr,Finset.mem_univ,iff_true]
        omega
      · intro x hx y hy arc
        obtain ⟨lx,rx⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨ry,ly⟩ := Finset.mem_sdiff.mp hy
        rw [ml] at lx ly
        rw [mr] at rx ry
        have mono := order.2 x y ⟨arc,fun h ↦ rx (.inl h),fun h ↦ ly (.inl h)⟩
        omega
    exact sep (L k) (R k) ds inter
  have neT : T.Nonempty := Finset.card_pos.mp (by omega)
  have allne : (Finset.univ : Finset V).Nonempty := neT.mono (Finset.subset_univ _)
  let F := Finset.univ.filter fun v ↦ n < (T ∩ L (b v)).card
  have mf (x : V) : x ∈ F ↔ n < (T ∩ L (b x)).card := by simp [F]
  have fne : F.Nonempty := by
    obtain ⟨v,_,hi⟩ := Finset.univ.exists_max_image b allne
    have cover : L (b v) = Finset.univ := Finset.eq_univ_of_forall
      fun w ↦ (ml _ _).mpr (.inr (hi w (Finset.mem_univ w)))
    exact ⟨v,(mf v).mpr (by rw [cover,Finset.inter_univ]; omega)⟩
  obtain ⟨v,vf,least⟩ := F.exists_min_image b fne
  let k := b v
  have high : n < (T ∩ L k).card := (mf v).mp vf
  have right := (sides k).resolve_left (Nat.not_le_of_lt high)
  have left : (T ∩ L (k-1)).card ≤ n := by
    by_contra! h
    let S := Finset.univ.filter fun w ↦ b w ≤ k-1
    by_cases ne : S.Nonempty
    · obtain ⟨w,hw,top⟩ := S.exists_max_image b ne
      have sub : L (k-1) ⊆ L (b w) := by
        intro x hx
        exact (ml _ _).mpr (((ml _ _).mp hx).imp_right
          (fun le ↦ top x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)))
      have minle := least w ((mf w).mpr (h.trans_le (Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl T) sub))))
      have bound : b w ≤ k-1 := (Finset.mem_filter.mp hw).2
      change k ≤ b w at minle
      omega
    · apply h.not_ge
      apply le_trans _ size
      apply Finset.card_le_card
      intro x hx
      exact ((ml _ _).mp (Finset.mem_inter.mp hx).2).resolve_right
        (fun le ↦ ne ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩⟩)
  let C := Finset.univ.filter fun x ↦ x ∉ Z ∧ b x = k
  have mc (x : V) : x ∈ C ↔ x ∉ Z ∧ b x = k := by simp [C]
  have sub : T \ C ⊆ (T ∩ L (k-1)) ∪ (T ∩ R k) := by
    intro x hx
    obtain ⟨ht,hc⟩ := Finset.mem_sdiff.mp hx
    rw [mc] at hc
    by_cases hz : x ∈ Z
    · simp [ml,mr,ht,hz]
    · simp [ml,mr,ht,hz] at hc ⊢
      omega
  have outside := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add left right))
  have total := Finset.card_sdiff_add_card_inter T C
  have heavy : T.card < 2*(T ∩ C).card := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (T ∩ C).card by omega)
  obtain ⟨zw,bw⟩ := (mc _).mp (Finset.mem_inter.mp hw).2
  refine ⟨C,⟨w,zw,fun x ↦ ?_⟩,heavy,by omega⟩
  rw [mc,avoid_iff,avoid_iff]
  constructor
  · rintro ⟨nx,eq⟩
    obtain ⟨f,g⟩ := (order.1 w x).mp (bw.trans eq.symm)
    exact ⟨⟨zw,f⟩,nx,g⟩
  · rintro ⟨⟨_,f⟩,nx,g⟩
    exact ⟨nx,((order.1 w x).mpr ⟨f,g⟩).symm.trans bw⟩

public theorem majority (large : ∀ n < r, n ≤ g n ∧ 4*g n < T.card)
    (sep : SmallSide D T r g) :
    ∃ ℬ, SimpleIsIntersectingBramble D ℬ ∧ SimpleHittingNumberGe ℬ r ∧
      ∀ B ∈ ℬ, (T ∩ B).Nonempty := by
  classical
  have pick (X : Finset V) (hx : X.card < r) := heavy (D := D) (Z := X)
    (large _ hx).2 (large _ hx).1 (fun A B hs hi ↦ by
      simpa [hi] using sep A B hs (hi ▸ hx))
  choose! Q hQ hm _ using pick
  let ℬ := (univ.filter fun X : Finset V ↦ X.card < r).image Q
  have mem {B} : B ∈ ℬ ↔ ∃ X : Finset V, X.card < r ∧ Q X = B := by simp [ℬ]
  refine ⟨ℬ,⟨?_,?_⟩,?_,?_⟩
  · intro B hb
    obtain ⟨X,hx,rfl⟩ := mem.mp hb
    exact scc_strong (hQ X hx)
  · intro B hb C hc
    obtain ⟨X,hx,rfl⟩ := mem.mp hb
    obtain ⟨Y,hy,rfl⟩ := mem.mp hc
    exact majority_meet (hm X hx) (hm Y hy)
  · intro X hit
    by_contra! hx
    obtain ⟨v,hv⟩ := hit _ (mem.mpr ⟨X,hx,rfl⟩)
    exact (scc_mem (hQ X hx) (mem_inter.mp hv).1).1 (mem_inter.mp hv).2
  intro B hb
  obtain ⟨X,hx,rfl⟩ := mem.mp hb
  exact card_pos.mp (by have := hm X hx; omega)

public theorem blocked {A B : Finset V} (sep : DirectedSeparation D A B)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) : ¬ WalkAvoiding D x y (A ∩ B) := by
  rintro ⟨W,rfl,rfl,ha⟩
  have keep {u} (h : u ∈ W.verts) (hu : u ∈ A) : u ∈ A \ B :=
    mem_sdiff.mpr ⟨hu,fun h' ↦ ha u h (mem_inter.mpr ⟨hu,h'⟩)⟩
  have all : ∀ v ∈ W.verts, v ∈ A \ B := by
    have ch : W.verts.IsChain (fun u v ↦ D.Adj u v ∧ v ∈ W.verts) :=
      W.chain.imp_of_mem_imp (fun _ _ _ hv e ↦ ⟨e,hv⟩)
    refine ch.induction (· ∈ A \ B) _ (fun {u v} e hu ↦ keep e.2 ?_) (fun _ ↦ keep (List.head_mem _) hx)
    by_contra hv
    have hm := mem_union.mp (show v ∈ A ∪ B from sep.1.symm ▸ mem_univ v)
    exact sep.2 u hu v (mem_sdiff.mpr ⟨hm.resolve_left hv,hv⟩) e.1
  exact (mem_sdiff.mp (all _ (List.getLast_mem _))).2 hy

/-- For a fully flexible input-to-output system, more than x terminals
on the first side force at most x outputs on the other side. -/
public theorem flexible {I O A B : Finset V} (sep : DirectedSeparation D A B)
    (link : ∀ U W : Finset V, U ⊆ I → W ⊆ O → U.card = W.card →
      ∃ L : Linkage D U.card, L.starts = U ∧ L.ends = W) :
    (I ∩ A).card ≤ (A ∩ B).card ∨ (O ∩ B).card ≤ (A ∩ B).card := by
  by_contra! hn
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hn.1)
  obtain ⟨T,ht,hc'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hn.2)
  obtain ⟨L,hl,hr⟩ := link S T (hs.trans inter_subset_left)
    (ht.trans inter_subset_left) (hc.trans hc'.symm)
  obtain ⟨x,hx,y,hy,p⟩ := (setMenger D A B S.card).mp ⟨L,
    hl.symm ▸ hs.trans inter_subset_right,hr.symm ▸ ht.trans inter_subset_right⟩
      (A ∩ B) (by omega)
  exact blocked sep hx hy p

end GroupOptimization.WallBridge
