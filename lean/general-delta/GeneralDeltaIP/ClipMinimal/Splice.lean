import GeneralDeltaIP.ClipMinimal.Lists

/-! # Replacing suffixes without touching the prefixes

Only the initial vertex of a replacement needs to be matched to a
specific original path. The final vertices may be permuted.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Clip

open DirectedPaths Finset

variable {U : Type} {D G H : Digraph U} {n k : ℕ} {A : Set U}
    {P : Linkage D n} {C : Linkage D k} {e : Fin k ↪ Fin n}

theorem splice (p c : DirPath D) (q : DirPath G) (cut : Suffix A p c)
    (start : q.start = c.start) (inside : ∀ x ∈ q.verts, x ∈ A)
    (chain : p.verts.IsChain H.Adj) (safe : ∀ x y, H.Adj x y → x ∉ A → G.Adj x y) :
    ∃ r : DirPath G, r.start = p.start ∧ r.finish = q.finish ∧
      ∀ x ∈ r.verts, (x ∈ p.verts ∧ x ∉ A) ∨ x ∈ q.verts := by
  obtain ⟨F, eq, out⟩ := cut.split
  rw [eq] at chain
  have nd := p.nodup
  rw [eq] at nd
  have join : (F ++ q.verts).IsChain G.Adj := by
    refine List.IsChain.append ?_ q.chain ?_
    · refine chain_iff.mpr fun x y h ↦ safe x y ?_ (out _ (List.of_mem_zip h).1)
      exact chain_iff.mp chain.left_of_append _ _ h
    intro x hx y hy
    by_cases hf : F = []
    · simp [hf] at hx
    have hl : F.getLast hf = x := by simpa [List.getLast?_eq_some_getLast hf] using hx
    have hr : q.start = y := by
      simpa [DirPath.start, DirWalk.start, List.head?_eq_some_head q.nonempty] using hy
    rw [← hl, ← hr, start]
    exact safe _ _ (chain.rel_getLast_head_of_append hf c.nonempty)
      (out _ (List.getLast_mem _))
  have ne : F ++ q.verts ≠ [] := by simp [q.nonempty]
  have nodup : (F ++ q.verts).Nodup :=
    List.nodup_append'.mpr ⟨(List.nodup_append'.mp nd).1, q.nodup,
      fun _ hF hq ↦ out _ hF (inside _ hq)⟩
  refine ⟨⟨⟨_, ne, join⟩, nodup⟩, ?_, List.getLast_append_of_ne_nil ne q.nonempty, ?_⟩
  · change (F ++ q.verts).head ne = p.verts.head _
    by_cases hf : F = []
    · simpa [eq, hf, DirPath.start, DirWalk.start] using start
    simp only [eq, List.head_append_of_ne_nil hf]
  intro x hx
  rw [eq]
  rcases List.mem_append.mp hx with h | h
  · exact Or.inl ⟨List.mem_append_left _ h, out _ h⟩
  exact Or.inr h

variable [DecidableEq U]

theorem restore (cut : ∀ i, Suffix A (P.paths (e i)) (C.paths i))
    (cover : ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i)
    (L : Linkage G k) (starts : L.starts = C.starts) (ends : L.ends = C.ends)
    (inside : ∀ j x, x ∈ (L.paths j).verts → x ∈ A)
    (safe : ∀ x y, P.arcGraph.Adj x y → x ∉ A → G.Adj x y) :
    ∃ R : Linkage G n, R.starts = P.starts ∧ R.ends = P.ends := by
  have path (i) : ∃ r : DirPath G, r.start = (P.paths i).start ∧ r.finish ∈ P.ends ∧
      ∀ x ∈ r.verts, (x ∈ (P.paths i).verts ∧ x ∉ A) ∨
        ∃ j, x ∈ (L.paths j).verts ∧ (L.paths j).start ∈ (P.paths i).verts := by
    by_cases hit : ∃ x ∈ (P.paths i).verts, x ∈ A
    · obtain ⟨t, rfl⟩ := cover i hit
      have hs : (C.paths t).start ∈ L.starts := by rw [starts]; exact mem_image_of_mem _ (mem_univ t)
      obtain ⟨j, _, eq⟩ := mem_image.mp hs
      obtain ⟨r, st, fin, mem⟩ := splice _ _ (L.paths j) (cut t) eq (inside j)
        (self_chain P _) safe
      refine ⟨r, st, ?_, fun x hx ↦ (mem x hx).imp_right fun h ↦ ⟨j, h, ?_⟩⟩
      · have hf : (L.paths j).finish ∈ C.ends := by rw [← ends]; exact mem_image_of_mem _ (mem_univ j)
        obtain ⟨t', _, eq'⟩ := mem_image.mp hf
        exact mem_image.mpr ⟨e t', mem_univ _, (cut t').finish.trans (eq'.trans fin.symm)⟩
      rw [eq]
      exact (cut t).sub.subset (List.head_mem _)
    have out (x) (hx : x ∈ (P.paths i).verts) : x ∉ A := fun h ↦ hit ⟨x, hx, h⟩
    have chain : (P.paths i).verts.IsChain G.Adj := chain_iff.mpr fun x y h ↦
      safe _ _ ⟨i, h⟩ (out _ (List.of_mem_zip h).1)
    exact ⟨⟨⟨_, (P.paths i).nonempty, chain⟩, (P.paths i).nodup⟩, rfl,
      mem_image_of_mem _ (mem_univ i), fun _ h ↦ Or.inl ⟨h, out _ h⟩⟩
  choose r start finish mem using path
  have apart : Pairwise (fun i j ↦ (r i).verts.Disjoint (r j).verts) := by
    intro i j ne x hi hj
    rcases mem i x hi with ⟨hx, out⟩ | ⟨s, hs, ps⟩ <;>
      rcases mem j x hj with ⟨hy, off⟩ | ⟨t, ht, pt⟩
    · exact P.disjoint ne hx hy
    · exact out (inside _ _ ht)
    · exact off (inside _ _ hs)
    by_cases eq : s = t
    · subst t
      exact P.disjoint ne ps pt
    exact L.disjoint eq hs ht
  let R : Linkage G n := ⟨r, apart⟩
  refine ⟨R, ?_, eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ ↦ finish i) ?_⟩
  · exact image_congr (fun i _ ↦ start i)
  simp

end GroupOptimization.GeneralDeltaIP.Flow.Clip
