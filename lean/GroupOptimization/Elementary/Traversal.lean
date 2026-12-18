module

public import GroupOptimization.Elementary.Ramsey
public import GroupOptimization.Statements.FenceTraversals
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Explicit FenceTraversals thresholds

An adaptation of the two fan selections, interval count and final
pigeonhole step in GroupOptimization.Digraph.OrderedTraversalFence. Reuse the trace
routing, path and assembly lemmas unchanged. The shared Ramsey bound
records both thinnings instead of making an existential selection.
-/

namespace GroupOptimization.FenceTraversals

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.Elementary

universe u

private theorem sizedFan (m : ℕ) : ∃ N, N = thin m (thin m m) ∧ ∀ {n h : ℕ} (G : Digraph (Fin n)),
    N ≤ h → ∀ (root : Fin n) (v : Fin h ↪ Fin n),
      (∀ i, Reach G root (v i) ∧ Reach G (v i) root) → MarkedRoute G m := by
  classical
  let B := thin m m
  have hB := Elementary.thin_family m m
  let N := thin m B
  have hN := Elementary.thin_family m B
  refine ⟨N, rfl, ?_⟩
  intro n h G hsize root v hreach
  choose out os oe using fun i => reachable_path (hreach i).1
  choose back bs be using fun i => reachable_path (hreach i).2
  rcases hN h hsize (fun i j => v j ∈ (out i).verts) with ⟨z,f,hf⟩ | ⟨b,hfree⟩
  · exact route_on_path (out z) (f.trans v) (fun i => (hf i).2)
  rcases hB B le_rfl (fun i j => v (b j) ∈ (back (b i)).verts) with ⟨z,f,hf⟩ | ⟨c,hfree'⟩
  · exact route_on_path (back (b z)) ((f.trans b).trans v) (fun i => (hf i).2)
  let s := (c.trans b).trans v
  refine ⟨s,?_⟩
  intro i j _
  let F (x : Fin n) := ∀ k, s k = x → k = i ∨ k = j
  have backOk (x) (hx : x ∈ (back (b (c i))).verts) : F x := by
    intro k hk
    by_contra! hn
    exact hfree' i k hn.1.symm (hk ▸ hx)
  have outOk (x) (hx : x ∈ (out (b (c j))).verts) : F x := by
    intro k hk
    by_contra! hn
    exact hfree (c j) (c k) (c.injective.ne hn.2.symm) (hk ▸ hx)
  have h₁ := path_within _ F backOk
  have h₂ := path_within _ F outOk
  rw [bs,be] at h₁
  rw [os,oe] at h₂
  obtain ⟨W,hs,ht,hw⟩ := path_of_within (h₁.trans h₂) (show F (s i) from fun k hk => Or.inl (s.injective hk))
  exact ⟨W,hs,ht,fun k hk => hw _ hk k rfl⟩

private theorem sizedRows (m : ℕ) : ∃ n, n = m*(thin m (thin m m)+1)+1 ∧ 0 < n ∧ ∀ (α : Type u) (D : Digraph α)
    (A : Linkage D n) (Q : DirPath D),
    (∀ i, ∃ x ∈ (A.paths i).verts, x ∈ Q.verts) → MarkedRoute (traceGraph A Q) m := by
  classical
  obtain ⟨B,hBeq,hB⟩ := sizedFan m
  let n := m*(B+1)+1
  refine ⟨n,by rw [← hBeq],Nat.zero_lt_succ _,?_⟩
  intro α D A Q meet
  let T := contacts A Q meet
  let lo (i : Fin n) : ℤ := (T.first i).val
  let hi (i : Fin n) : ℤ := (T.last i).val
  let tm (i : Fin n) := (T.first i).val
  have inj : Function.Injective tm := by
    intro i j he
    have hh : T.first i = T.first j := Fin.ext he
    exact unique_row A (T.atFirst i) (hh ▸ T.atFirst j)
  have hle i : lo i ≤ hi i := Int.ofNat_le.mpr (T.bounds i _ (T.atLast i)).1
  obtain ⟨S,hcard,hdis⟩ | ⟨x,hx⟩ :=
    DirectedPaths.main.{0}.2.2.2 n m (B+1) lo hi hle (Nat.lt_succ_self _)
  · let b := S.orderEmbOfCardLe hcard.le
    obtain ⟨e,horder⟩ := sortFn (fun i => tm (b i)) (inj.comp b.injective)
    let s := e.toEmbedding.trans b.toEmbedding
    have mono : StrictMono (fun i => tm (s i)) := horder
    have sep {i j : Fin m} (h : i < j) : T.last (s i) < T.first (s j) := by
      by_contra! bad
      have hd := hdis _ (S.orderEmbOfCardLe_mem _ _) _ (S.orderEmbOfCardLe_mem _ _) (s.injective.ne h.ne)
      exact Set.disjoint_left.mp hd ⟨Int.ofNat_le.mpr (mono h).le, Int.ofNat_le.mpr bad⟩ ⟨le_rfl,hle _⟩
    refine ⟨s,?_⟩
    intro i j hij
    let F (v : Fin n) := ∀ k, s k = v → k = i ∨ k = j
    have ltij : i < j := by omega
    obtain ⟨P,h₁,h₂,hw⟩ := trace_reach A Q (T.atLast (s i)) (T.atFirst (s j)) (sep ltij).le F (by
      intro a h₁ h₂ r hr k hk
      subst r
      have hb := T.bounds (s k) a hr
      by_contra! hn
      rcases show k < i ∨ j < k by omega with h | h
      · exact (sep h).not_ge ((T.bounds _ _ (T.atLast _)).1.trans (h₁.trans hb.2))
      · exact (sep h).not_ge (hb.1.trans (h₂.trans (T.bounds _ _ (T.atLast _)).1)))
    exact ⟨P,h₁,h₂,fun k hk => hw _ hk k rfl⟩
  · let S := Finset.univ.filter (fun i : Fin n => lo i ≤ x ∧ x ≤ hi i)
    have hc : B + 1 < S.card := hx
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let e := S.orderEmbOfCardLe (show B ≤ S.card by omega)
    have mem i : e i ∈ S := S.orderEmbOfCardLe_mem _ _
    have reach {i j} (hi' : i ∈ S) (hj' : j ∈ S) : Reach (traceGraph A Q) i j := by
      have order : T.first i ≤ T.last j := Int.ofNat_le.mp ((Finset.mem_filter.mp hi').2.1.trans
        (Finset.mem_filter.mp hj').2.2 : lo i ≤ hi j)
      obtain ⟨P,hs,ht,_⟩ := trace_reach A Q (T.atFirst i) (T.atLast j) order (fun _ => True) (by simp)
      exact hs ▸ ht ▸ path_reach P
    exact hB _ le_rfl r e.toEmbedding (fun i => ⟨reach hr (mem i), reach (mem i) hr⟩)

end GroupOptimization.FenceTraversals

namespace GroupOptimization.Elementary

@[expose] public section

def traverseRows (s : ℕ) :=
  let t := (s+1)*(s+1)
  t*(thin t (thin t t)+1)+1

def traverseCols (s : ℕ) :=
  let t := (s+1)*(s+1)
  let n := traverseRows s
  (2^n)^n * ((t*(t+1))*(2*n+1)) + 1

variable {α : Type*} {s x : α → ℕ}

theorem Small.traverseRows (h : Small s x) : Small s (fun i ↦ traverseRows (x i)) := by
  have t := (h.add (.const 1)).mul (h.add (.const 1))
  exact (t.mul ((t.thin (t.thin t)).add (.const 1))).add (.const 1)

theorem Small.traverseCols (h : Small s x) : Small s (fun i ↦ traverseCols (x i)) := by
  have t := (h.add (.const 1)).mul (h.add (.const 1))
  have n := h.traverseRows
  exact ((((const 2).pow n).pow n).mul
    ((t.mul (t.add (.const 1))).mul (((const 2).mul n).add (.const 1)))).add (.const 1)

end

end GroupOptimization.Elementary

namespace GroupOptimization.FenceTraversals

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.Elementary

universe u

public theorem explicit :
  ∀ s : ℕ, 2 ≤ s → ∃ k w : ℕ, k = traverseRows s ∧ w = traverseCols s ∧ 0 < k ∧ 0 < w ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V)
      (L : Linkage D k) (C : Linkage D w), OrderedTraversals L C →
      ∃ H : Linkage D k, IsContactHullFamily L C H ∧
        ∃ F : AlternatingFence D (2 * s) s,
          F.arcGraph ≤ H.arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → H.UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ H.starts ∧ F.cols.ends ⊆ H.ends := by
  classical
  intro s hs
  let t := side s
  have ht : 0 < t := Nat.mul_pos (Nat.zero_lt_succ s) (Nat.zero_lt_succ s)
  obtain ⟨n,hnEq,hn,trace⟩ := sizedRows.{u} t
  let w := Fintype.card (Record n) * ((t*(t+1))*(2*n+1)) + 1
  have hn' : n = traverseRows s := hnEq
  have hw' : w = traverseCols s := by
    simp only [w, traverseCols, t, side, Record, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, hn']
  refine ⟨n,w,hn',hw',hn,Nat.zero_lt_succ _,?_⟩
  intro V _ _ D L C sel
  obtain ⟨H,hull,ord⟩ := hulls (Nat.zero_lt_succ _) sel
  let G := H.arcGraph ⊔ C.arcGraph
  let P := castLink H (G := G) le_sup_left
  let Q := castLink C (G := G) le_sup_right
  have meet : Meets P Q := ord.1
  have ho : Ordered P Q := fun j i k hik _ hx hxc _ hy hyc =>
    ordered_pos (ord.2 j i k hik) hx hy hxc hyc
  obtain ⟨A,pick,whole⟩ := realize_record ht P Q ho meet (Nat.le_succ _) (fun j =>
    trace V G P (Q.paths j) (fun i => meet i j))
  obtain ⟨E,bottom,top,ends⟩ := stair A hs
  let F := liftFence E (sup_le (arcs_le H) (arcs_le C))
  refine ⟨H,hull,F,sup_le (arcs_le E.rows) (arcs_le E.cols),?_,?_,?_⟩
  · intro x hx
    rcases fence_incident E hs hx with ⟨y,edge⟩ | ⟨y,edge⟩
    · exact edge.elim (fun h => Or.inl (arc_members H h).1) (fun h => Or.inr (arc_members C h).1)
    · exact edge.elim (fun h => Or.inl (arc_members H h).2) (fun h => Or.inr (arc_members C h).2)
  · rintro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨pick (top j),Finset.mem_univ _,
      ((ends j).2.trans (congrArg DirPath.start (whole _))).symm⟩
  · rintro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨pick (bottom j),Finset.mem_univ _,
      ((ends j).1.trans (congrArg DirPath.finish (whole _))).symm⟩

end GroupOptimization.FenceTraversals
