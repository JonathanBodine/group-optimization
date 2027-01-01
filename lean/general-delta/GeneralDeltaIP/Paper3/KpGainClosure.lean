import GeneralDeltaIP.Paper3.KpGainReserve

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical


variable {I V : Type} {G : Net V} {C : I → Set V} {r : I → V}
  {H B W A D S : Set V} {i j l : I} {x y : V} {a : ZMod 2} {d : ℕ}

theorem untouch [Fintype I] [Fintype V] (C : I → Set V)
    (apart : Pairwise fun i j ↦ Disjoint (C i) (C j)) (H : Set V) :
    Fintype.card I ≤ H.ncard + {i | Disjoint (C i) H}.ncard := by
  have h := touched C apart H
  have eq := Set.ncard_add_ncard_compl {i | Disjoint (C i) H}
  rw [Nat.card_eq_fintype_card] at eq
  change {i | Disjoint (C i) H}ᶜ.ncard ≤ H.ncard at h
  omega

theorem two_free [Fintype I] [Fintype V] (C : I → Set V)
    (apart : Pairwise fun i j ↦ Disjoint (C i) (C j)) (H : Set V)
    (size : H.ncard + 2 ≤ Fintype.card I) :
    ∃ i j, i ≠ j ∧ Disjoint (C i) H ∧ Disjoint (C j) H := by
  have many := untouch C apart H
  obtain ⟨Z,sub,num⟩ := Set.exists_subset_card_eq
    (show 2 ≤ {i | Disjoint (C i) H}.ncard by omega)
  obtain ⟨a,b,ne,rfl⟩ := Set.ncard_eq_two.mp num
  exact ⟨a,b,ne,sub (Set.mem_insert _ _),sub (Set.mem_insert_of_mem _ rfl)⟩

theorem through (root : Rooted G C r) (closed : Closed G W B)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (iw : C i ⊆ W) (js : C j ⊆ W) (ls : C l ⊆ W)
    (jb : r j ∈ B) (lb : r l ∈ B) : r i ∈ B := by
  obtain ⟨x,y,S,path,sub,hit,⟨u,hu,first⟩,v,hv,last⟩ := root.cross i j l ij il jl
  have conn (t) := forget (root.tree t)
  have xb := (closed.link (conn j) ((conn i).join (conn l) (root.link _ _ il))
    (Set.disjoint_union_right.mpr ⟨root.apart ij.symm,root.apart jl⟩) js (Set.union_subset iw ls)
    ⟨_,root.root _,jb⟩ ⟨_,.inr (root.root _),lb⟩ hu (.inl (sub path.left)) first).2
  have yb := (closed.link ((conn j).join (conn i) (root.link _ _ ij.symm)) (conn l)
    (Set.disjoint_union_left.mpr ⟨root.apart jl,root.apart il⟩) (Set.union_subset js iw) ls
    ⟨_,.inl (root.root _),jb⟩ ⟨_,root.root _,lb⟩ (.inr (sub path.right)) hv last).1
  exact closed _ xb _ yb _ _ path (sub.trans iw) hit

/-- If a connected set links two disjoint connected sets hitting a closed
region, it must itself hit the region, even when the sets overlap. -/
theorem bridge (closed : Closed G W B) (ca : Signed.Connected G A) (cd : Signed.Connected G D)
    (dis : Disjoint A D) (asub : A ⊆ W) (dsub : D ⊆ W)
    (ab : (A ∩ B).Nonempty) (db : (D ∩ B).Nonempty)
    (conn : Signed.Connected G S) (sub : S ⊆ W)
    (left : ∃ a, Joins G A S a) (right : ∃ b, Joins G S D b) : (S ∩ B).Nonempty := by
  obtain ⟨b,u,hu,x,hx,e⟩ := left
  obtain ⟨c,y,hy,v,hv,f⟩ := right
  by_contra bad
  have go {Z : Set V} (cz : Signed.Connected G Z) (zw : Z ⊆ W)
      (zb : (Z ∩ B).Nonempty) (apart : Disjoint Z D) {s t a}
      (sz : s ∈ Z) (ts : t ∈ S) (edge : G.adj s t a) :
      ∃ Z', Signed.Connected G Z' ∧ Z' ⊆ W ∧ (Z' ∩ B).Nonempty ∧ Disjoint Z' D ∧ t ∈ Z' := by
    have nt : t ∉ D := fun td ↦ bad ⟨t,ts,
      (closed.link cz cd apart zw dsub zb db sz td edge).2⟩
    have ct : Signed.Connected G {t} := by
      rintro _ rfl _ rfl
      exact Signed.Joined.refl rfl
    obtain ⟨w,wz,wb⟩ := zb
    exact ⟨Z ∪ {t},cz.join ct ⟨_,sz,_,rfl,edge⟩,
      Set.union_subset zw (Set.singleton_subset_iff.mpr (sub ts)),
      ⟨w,.inl wz,wb⟩,
      Set.disjoint_union_left.mpr ⟨apart,Set.disjoint_singleton_left.mpr nt⟩,.inr rfl⟩
  have step : ∃ Z, Signed.Connected G Z ∧ Z ⊆ W ∧ (Z ∩ B).Nonempty ∧ Disjoint Z D ∧ y ∈ Z := by
    have reach := (conn _ hx _ hy).reaches
    clear hy f
    induction reach with
    | refl => exact go ca asub ab dis hu hx e
    | tail _ step ih =>
      obtain ⟨Z,cz,zw,zb,apart,sz⟩ := ih
      obtain ⟨⟨_,edge⟩,ts⟩ := step
      exact go cz zw zb apart sz ts edge
  obtain ⟨Z,cz,zw,zb,apart,yz⟩ := step
  exact bad ⟨y,hy,(closed.link cz cd apart zw dsub zb db yz hv f).1⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
