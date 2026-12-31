import GeneralDeltaChallenges.PortMatching
import GroupOptimization.Digraph.Basic

/-! # Cutting a path at entry into a forward-closed set -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Clip

open DirectedPaths Finset

variable {U : Type} {D : Digraph U} {n : ℕ} {A : Set U} {L : List U}

theorem chain_iff {R : U → U → Prop} :
    L.IsChain R ↔ ∀ x y, (x, y) ∈ L.zip L.tail → R x y := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => simp
    | cons y L =>
      rw [List.isChain_cons_cons, ih]
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      grind

theorem self_chain (P : Linkage D n) (i : Fin n) : (P.paths i).verts.IsChain P.arcGraph.Adj :=
  chain_iff.mpr fun _ _ h ↦ ⟨i, h⟩

theorem propagate {R : U → U → Prop} (chain : L.IsChain R)
    (step : ∀ ⦃x y⦄, R x y → x ∈ A → y ∈ A)
    (ne : L ≠ []) (start : L.head ne ∈ A) : ∀ x ∈ L, x ∈ A := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact start
    cases L with
    | nil => contradiction
    | cons y L =>
      obtain ⟨xy, tail⟩ := List.isChain_cons_cons.mp chain
      exact ih tail (by simp) (step xy start) v h

theorem cut_list (closed : L.IsChain (fun x y ↦ x ∈ A → y ∈ A))
    (hit : ∃ x ∈ L, x ∈ A) :
    ∃ F R, L = F ++ R ∧ (∀ x ∈ F, x ∉ A) ∧ (∀ x ∈ R, x ∈ A) ∧ R ≠ [] := by
  induction L with
  | nil => simp at hit
  | cons x L ih =>
    by_cases mem : x ∈ A
    · exact ⟨[], _, rfl, by simp, propagate closed (fun _ _ h ↦ h) (by simp) mem, by simp⟩
    obtain ⟨y, hy, inA⟩ := hit
    have tail : y ∈ L := (List.mem_cons.mp hy).resolve_left (fun e ↦ mem (e ▸ inA))
    obtain ⟨F, R, eq, left, right, ne⟩ := ih closed.tail ⟨y, tail, inA⟩
    refine ⟨x :: F, R, by rw [eq]; rfl, ?_, right, ne⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact mem
    exact left _ hv

structure Suffix (A : Set U) (p c : DirPath D) : Prop where
  split : ∃ F, p.verts = F ++ c.verts ∧ ∀ x ∈ F, x ∉ A
  inside : ∀ x ∈ c.verts, x ∈ A

theorem Suffix.sub {p c : DirPath D} (h : Suffix A p c) : c.verts <:+ p.verts := by
  obtain ⟨F, eq, _⟩ := h.split
  exact ⟨F, eq.symm⟩

theorem Suffix.mem {p c : DirPath D} (h : Suffix A p c) (x : U) :
    x ∈ c.verts ↔ x ∈ p.verts ∧ x ∈ A := by
  refine ⟨fun m ↦ ⟨h.sub.subset m, h.inside _ m⟩, ?_⟩
  obtain ⟨F, eq, out⟩ := h.split
  rw [eq]
  exact fun m ↦ (List.mem_append.mp m.1).resolve_left (fun hm ↦ out _ hm m.2)

theorem Suffix.finish {p c : DirPath D} (h : Suffix A p c) : p.finish = c.finish := by
  obtain ⟨F, eq, _⟩ := h.split
  unfold DirPath.finish DirWalk.finish
  simp only [eq, List.getLast_append_of_ne_nil _ c.nonempty]

theorem extract (P : Linkage D n) (A : Set U)
    (closed : ∀ ⦃x y⦄, P.arcGraph.Adj x y → x ∈ A → y ∈ A) :
    ∃ (k : ℕ) (C : Linkage D k) (e : Fin k ↪ Fin n),
      (∀ i, Suffix A (P.paths (e i)) (C.paths i)) ∧
      ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i := by
  classical
  let T := univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∈ A
  let e : Fin T.card ↪ Fin n := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have pieces (i) : ∃ c, Suffix A (P.paths (e i)) c := by
    have hit : e i ∈ T := (T.equivFin.symm i).property
    obtain ⟨F, R, eq, out, inA, ne⟩ := cut_list ((self_chain P (e i)).imp closed)
      (mem_filter.mp hit).2
    have sub : R <:+ (P.paths (e i)).verts := ⟨F, eq.symm⟩
    exact ⟨⟨⟨R, ne, (P.paths _).chain.suffix sub⟩, sub.nodup (P.paths _).nodup⟩,
      ⟨F, eq, out⟩, inA⟩
  choose c hc using pieces
  refine ⟨T.card, ⟨c, fun i j ne _ hi hj ↦ P.disjoint (e.injective.ne ne)
    ((hc i).sub.subset hi) ((hc j).sub.subset hj)⟩, e, hc, ?_⟩
  intro i hit
  let t : T := ⟨i, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
  exact ⟨T.equivFin t, congrArg Subtype.val (T.equivFin.symm_apply_apply t)⟩

end GroupOptimization.GeneralDeltaIP.Flow.Clip
