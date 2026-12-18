module

public import GroupOptimization.Elementary.Ramsey
public import GroupOptimization.Statements.GridRows
import all GroupOptimization.Digraph.WholeRowGrid

/-!
# Explicit GridRows thresholds

An adaptation of the two fan selections, interval count and final
pigeonhole step in GroupOptimization.Digraph.WholeRowGrid. Reuse the trace
routing, path and assembly lemmas unchanged. The shared Ramsey bound
records both thinnings instead of making an existential selection.
-/

namespace GroupOptimization.GridRows

open GroupOptimization.DirectedPaths  GroupOptimization.Elementary

universe u

private theorem sizedFan (m : ℕ) : ∃ N, N = thin m (thin m (m+1)) ∧ ∀ {n h : ℕ} (G : Digraph (Fin n)) (time : Fin n → ℕ),
    Function.Injective time → N ≤ h → ∀ (root : Fin n) (v : Fin h ↪ Fin n),
    (∀ i, v i ≠ root) → (∀ i, time root ≤ time (v i)) →
    (∀ i, Reach G root (v i) ∧ Reach G (v i) root) → Route G time (Nat.zero_lt_succ m) := by
  classical
  let B := thin m (m+1)
  have hB := Elementary.thin_family m (m+1)
  let N := thin m B
  have hN := Elementary.thin_family m B
  refine ⟨N, rfl, ?_⟩
  intro n h G time htime hsize root v hroot htime₀ hreach
  choose out os oe using fun i => reachable_path (hreach i).1
  choose back bs be using fun i => reachable_path (hreach i).2
  rcases hN h hsize (fun i j => v j ∈ (out i).verts) with ⟨z,f,hf⟩ | ⟨b,hfree⟩
  · apply route_on_path G time root (f.trans v) (fun i => hroot _) (fun i => htime₀ _)
      (out z) (fun i => (hf i).2) (fun _ => Or.inl (os z).symm)
    intro F _ _ _
    rw [os z]
  rcases hB B le_rfl (fun i j => v (b j) ∈ (back (b i)).verts) with ⟨z,f,hf⟩ | ⟨c,hfree'⟩
  · apply route_on_path G time root ((f.trans b).trans v) (fun i => hroot _) (fun i => htime₀ _)
      (back (b z)) (fun i => (hf i).2) (fun _ => Or.inr (be _).symm)
    intro F hr hs others
    rw [bs, ← os (b z), ← oe (b z)]
    apply path_within
    intro x hx
    apply others x
    intro i he
    exact hfree z (f i) (hf i).1.symm (he ▸ hx)
  let v' := (c.trans b).trans v
  obtain ⟨σ,hsort⟩ := sortFn (fun i => time (v' i)) (htime.comp v'.injective)
  let s := σ.toEmbedding.trans v'
  refine ⟨s, (fun i => hsort.monotone (show (0 : Fin (m+1)) ≤ i from Nat.zero_le _)), ?_⟩
  intro i j hij
  let F (x : Fin n) := ∀ k, s k = x → k = i ∨ k = j
  have backOk (x) (hx : x ∈ (back (b (c (σ i)))).verts) : F x := by
    intro k hk
    by_contra! hn
    exact hfree' (σ i) (σ k) (σ.injective.ne hn.1.symm) (hk ▸ hx)
  have outOk (x) (hx : x ∈ (out (b (c (σ j)))).verts) : F x := by
    intro k hk
    by_contra! hn
    exact hfree (c (σ j)) (c (σ k)) (c.injective.ne (σ.injective.ne hn.2.symm)) (hk ▸ hx)
  have h₁ := path_within _ F backOk
  have h₂ := path_within _ F outOk
  rw [bs,be] at h₁
  rw [os,oe] at h₂
  obtain ⟨W,hs,ht,hw⟩ := path_of_within (h₁.trans h₂) (show F (s i) from fun k hk => Or.inl (s.injective hk))
  exact ⟨W,hs,ht,fun k hk => hw _ hk k rfl⟩

private theorem sizedRows (m : ℕ) : ∃ n, n = (m+1)*(thin m (thin m (m+1))+1)+1 ∧ 0 < n ∧ ∀ (α : Type u) (D : Digraph α)
    (A : Linkage D n) (Q : DirPath D) (T : Contacts A Q),
    Route (traceGraph A Q) (fun i => (T.first i).val) (Nat.zero_lt_succ m) := by
  classical
  obtain ⟨B,hBeq,hB⟩ := sizedFan m
  let n := (m+1)*(B+1)+1
  refine ⟨n,by rw [← hBeq],Nat.zero_lt_succ _,?_⟩
  intro α D A Q T
  let lo (i : Fin n) : ℤ := (T.first i).val
  let hi (i : Fin n) : ℤ := (T.last i).val
  let tm (i : Fin n) := (T.first i).val
  have inj : Function.Injective tm := by
    intro i j he
    have hh : T.first i = T.first j := Fin.ext he
    exact unique_row A (T.atFirst i) (hh ▸ T.atFirst j)
  have hle i : lo i ≤ hi i := Int.ofNat_le.mpr (T.bounds i _ (T.atLast i)).1
  obtain ⟨S,hcard,hdis⟩ | ⟨x,hx⟩ :=
    DirectedPaths.main.{0}.2.2.2 n (m+1) (B+1) lo hi hle (Nat.lt_succ_self _)
  · let b := S.orderEmbOfCardLe hcard.le
    obtain ⟨e,horder⟩ := sortFn (fun i => tm (b i)) (inj.comp b.injective)
    let s := e.toEmbedding.trans b.toEmbedding
    have mono : StrictMono (fun i => tm (s i)) := horder
    have sep {i j : Fin (m+1)} (h : i < j) : T.last (s i) < T.first (s j) := by
      by_contra! bad
      have hd := hdis _ (S.orderEmbOfCardLe_mem _ _) _ (S.orderEmbOfCardLe_mem _ _) (s.injective.ne h.ne)
      exact Set.disjoint_left.mp hd ⟨Int.ofNat_le.mpr (mono h).le, Int.ofNat_le.mpr bad⟩ ⟨le_rfl,hle _⟩
    refine ⟨s, fun i => mono.monotone (Nat.zero_le i.val), ?_⟩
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
    obtain ⟨r,hr,early⟩ := S.exists_min_image tm (Finset.card_pos.mp (by omega))
    have hb : B ≤ (S.erase r).card := by rw [Finset.card_erase_of_mem hr]; omega
    let e := (S.erase r).orderEmbOfCardLe hb
    have mem i := Finset.mem_erase.mp ((S.erase r).orderEmbOfCardLe_mem hb i)
    have reach {i j} (hi' : i ∈ S) (hj' : j ∈ S) : Reach (traceGraph A Q) i j := by
      have order : T.first i ≤ T.last j := Int.ofNat_le.mp ((Finset.mem_filter.mp hi').2.1.trans
        (Finset.mem_filter.mp hj').2.2 : lo i ≤ hi j)
      obtain ⟨P,hs,ht,_⟩ := trace_reach A Q (T.atFirst i) (T.atLast j) order (fun _ => True) (by simp)
      exact hs ▸ ht ▸ path_reach P
    exact hB _ tm inj le_rfl r e.toEmbedding (fun i => (mem i).1) (fun i => early _ (mem i).2)
      (fun i => ⟨reach hr (mem i).2,reach (mem i).2 hr⟩)

end GroupOptimization.GridRows

namespace GroupOptimization.Elementary

@[expose] public section

def gridSample (t : ℕ) := t * (thin (t-1) (thin (t-1) t) + 1) + 1

def gridCols (t : ℕ) :=
  let n := gridSample t
  (n^t * (2^n)^n) * ((t*(t+1))*(2*n+1)) + 2

def gridRows (t : ℕ) := (gridCols t).factorial * gridSample t + 2

variable {α : Type*} {s t : α → ℕ}

theorem Small.gridSample (h : Small s t) : Small s (fun i ↦ gridSample (t i)) := by
  have g := h.sub (fun _ ↦ 1)
  exact (h.mul ((g.thin (g.thin h)).add (.const 1))).add (.const 1)

theorem Small.gridCols (h : Small s t) : Small s (fun i ↦ gridCols (t i)) := by
  have n := h.gridSample
  exact (((n.pow h).mul (((const 2).pow n).pow n)).mul
    ((h.mul (h.add (.const 1))).mul (((const 2).mul n).add (.const 1)))).add (.const 2)

theorem Small.gridRows (h : Small s t) : Small s (fun i ↦ gridRows (t i)) :=
  (h.gridCols.factorial.mul h.gridSample).add (.const 2)

end

end GroupOptimization.Elementary

namespace GroupOptimization.GridRows

open GroupOptimization.DirectedPaths  GroupOptimization.Elementary

universe u

public theorem explicit :
  ∀ (t : ℕ) (ht : 0 < t), ∃ r q : ℕ, r = gridRows t ∧ q = gridCols t ∧ 2 ≤ r ∧ 2 ≤ q ∧
    ∀ (α : Type u) [Fintype α] [DecidableEq α] (D : Digraph α)
      (p c : ℕ) (P : Linkage D p) (Q : Linkage D c),
      r ≤ p → q ≤ c → IsSegmentation P Q → HasWholeRowGrid P Q ht := by
  classical
  rintro (_ | m) ht
  · omega
  obtain ⟨n,hnEq,hn,hN⟩ := sizedRows.{u} m
  let t := m+1
  let q := Fintype.card (Record n t) * ((t*(t+1))*(2*n+1)) + 2
  let r := Fintype.card (Equiv.Perm (Fin q)) * n + 2
  have hqc : q = gridCols t := by
    simp only [q, gridCols, gridSample, Record, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, t, Nat.add_sub_cancel, hnEq]
  have hrc : r = gridRows t := by
    rw [gridRows, ← hqc, ← show n = gridSample t by simpa [gridSample,t] using hnEq]
    simp [r, Fintype.card_perm]
  refine ⟨r,q,hrc,hqc,by dsimp [r]; omega,by dsimp [q]; omega,?_⟩
  intro α _ _ D p c P Q hp hc h
  obtain ⟨rows,cols,ho,meet⟩ := choose_ordered P Q h (show Fintype.card (Equiv.Perm (Fin q)) * n ≤ p by
    dsimp [r] at hp; omega) hc
  apply expand_grid P Q rows cols
  exact realize_record ht hn _ _ ho meet (by dsimp [q,t]; omega)
    (fun j => hN α D _ ((restrictL Q cols).paths j))

end GroupOptimization.GridRows
