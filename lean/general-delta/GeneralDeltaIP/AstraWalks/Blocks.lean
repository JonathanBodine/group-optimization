import GeneralDeltaIP.AstraWalks.Simultaneous
import GeneralDeltaIP.MarkedSegments.Results
import GeneralDeltaIP.ForcedBoard.Exterior
import GeneralDeltaIP.PlainReturn.Results

/-! # Forward intervals as references and simultaneous requests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open MarkedSegments

private def point (D : Digraph (State V)) (x : State V) : DirPath D :=
  ⟨⟨[x],by simp,by simp⟩,by simp⟩

variable [Fintype V]

theorem all_graph (f : I → Dart V) : inside f univ = directed f := by
  ext x y
  simp [inside]

theorem displayed (f : I → Dart V) : Displays f (directed f) := by
  simpa only [all_graph] using inside_display f univ

theorem blocks (M : Marked f L A Ω d) (t : ℕ) (pos : 0 < n) (room : t*n ≤ d) :
    ∃ (Q : Linkage (directed f) t) (S : Fin t → Finset (State V)),
      References f A Q ∧ Sheet (forward (fun i ↦ (Q.paths i).verts)) ∧
      ∀ i, S i ⊆ (Q.paths i).verts.toFinset ∧ sites (S i) ⊆ A ∧ n ≤ (S i).card := by
  obtain ⟨K,h,dis⟩ := intervals t pos M.path (room.trans (M.card.symm.trans_le (length_marks M.marks)))
  have phy : PhysicalPaths (directed f) K :=
    ⟨fun i ↦ ⟨(h i).1.ne,(h i).2.1.1,(h i).2.1.2.1⟩,dis⟩
  obtain ⟨Q,eq⟩ := linkage phy
  have simple : PhysicalPaths (directed f) (fun i ↦ (Q.paths i).verts) := by rwa [funext eq]
  have one := spread simple
  refine ⟨Q,fun i ↦ (marks A (K i)).toFinset,⟨simple,
    fun i ↦ point _ (Q.paths i).start,fun i ↦ point _ (Q.paths i).finish,?_,?_,?_⟩,?_,?_⟩
  · have small : Load (fun i ↦ point (directed f) (Q.paths i).start) 1 :=
      restrict one (Function.Embedding.refl _) (fun _ _ hx ↦
        List.mem_singleton.mp hx ▸ List.head_mem _)
    exact fun v ↦ (small v).trans (by decide)
  · have small : Load (fun i ↦ point (directed f) (Q.paths i).finish) 1 :=
      restrict one (Function.Embedding.refl _) (fun _ _ hx ↦
        List.mem_singleton.mp hx ▸ List.getLast_mem _)
    exact fun v ↦ (small v).trans (by decide)
  · intro i
    refine ⟨?_,rfl,rfl,?_⟩
    · change (Q.paths i).start.1 ∈ A
      simpa [DirPath.start,DirWalk.start,eq] using (h i).1.start
    change (Q.paths i).finish.1 ∈ A
    simpa [DirPath.finish,DirWalk.finish,eq] using (h i).1.stop
  · rw [funext eq]
    have inc (x) (hx : x ∈ forward K) : x ∈ L := by
      obtain ⟨i,_,mem⟩ := mem_biUnion.mp hx
      exact (h i).2.2 x (List.mem_toFinset.mp mem)
    intro x hx hm
    exact mate_distinct x (List.inj_on_of_nodup_map M.path.2.1 (inc _ hm) (inc _ hx) rfl)
  intro i
  rw [eq]
  refine ⟨fun _ hx ↦ List.mem_toFinset.mpr (mem_marks.mp (List.mem_toFinset.mp hx)).1,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_marks.mp (List.mem_toFinset.mp hx)).2
  have nd : (K i).Nodup := List.Nodup.of_map _ (h i).2.1.2.1
  exact (h i).1.many.trans_eq (List.toFinset_card_of_nodup (show (marks A (K i)).Nodup from nd.filter _)).symm

omit [Fintype V] in
theorem independent {t c : ℕ} (F : Fin t → Finset (Fin t)) (bound : ∀ i, (F i).card ≤ b)
    (room : 1+c+c^2*b ≤ t) : ∃ e : Fin c ↪ Fin t, ∀ i j, i ≠ j → e j ∉ F (e i) := by
  by_cases sm : c ≤ 1
  · exact ⟨Fin.castLEEmb (by omega),fun i j ne ↦ (ne (by omega)).elim⟩
  have size : c * (2*b+1) ≤ (univ : Finset (Fin t)).card := by
    rw [card_univ,Fintype.card_fin]
    have le := Nat.mul_le_mul_right b (show 2*c ≤ c^2 by nlinarith)
    nlinarith
  obtain ⟨Z,_,eq,h⟩ := IndependentSet.select bound c univ size
  let e := Z.orderEmbOfFin eq
  exact ⟨e.toEmbedding,fun i j ne ↦ h _ (Z.orderEmbOfFin_mem eq i) _
    (Z.orderEmbOfFin_mem eq j) (e.injective.ne ne)⟩

omit [Fintype V] in
theorem spare (P : Linkage D n) (K : Fin r → List (State V)) (i : Fin r)
    (pos : 0 < r)
    (light : ∀ j, i ≠ j → ((univ.filter fun a ↦ ¬ Disjoint (used (P.paths a).verts)
      (used (K j))).card : ℝ) < 1/(2*(r : ℝ))*n) (size : 2*k ≤ n) :
    ∃ e : Fin k ↪ Fin n, ∀ j, i ≠ j → ∀ a, Disjoint (used (P.paths (e a)).verts) (used (K j)) := by
  let hit (j : Fin r) := univ.filter fun a ↦ ¬ Disjoint (used (P.paths a).verts) (used (K j))
  let J := univ.erase i
  let bad := J.biUnion hit
  have cost : (bad.card : ℝ) ≤ (n : ℝ)/2 := calc
    _ ≤ ∑ j ∈ J, ((hit j).card : ℝ) := by exact_mod_cast (card_biUnion_le : bad.card ≤ ∑ j ∈ J, (hit j).card)
    _ ≤ ∑ _j ∈ J, 1/(2*(r : ℝ))*n :=
      sum_le_sum fun j h ↦ (light _ (mem_erase.mp h).1.symm).le
    _ = (J.card : ℝ) * (1/(2*(r : ℝ))*n) := by simp
    _ ≤ (r : ℝ) * (1/(2*(r : ℝ))*n) := by
      gcongr
      simpa using card_le_univ J
    _ = _ := by field_simp
  have bd : 2*bad.card ≤ n := by exact_mod_cast (show 2*(bad.card : ℝ) ≤ n by linarith)
  have count : k ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨Y,sub,eq⟩ := exists_subset_card_eq count
  refine ⟨(Y.orderEmbOfFin eq).toEmbedding,?_⟩
  intro j ne a
  exact by_contra fun h ↦ (mem_sdiff.mp (sub (Y.orderEmbOfFin_mem eq a))).2
    (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
