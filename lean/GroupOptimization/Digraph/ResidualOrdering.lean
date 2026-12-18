module

public import GroupOptimization.Digraph.Menger
import GroupOptimization.Combinatorics.PairRamsey
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup

public section

namespace GroupOptimization.DirectedPaths

open Relation

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {D H : Digraph V} {r : ℕ} {U : Linkage D r}

private theorem walk_arc_at {α : Type*} (l : List α) (i : ℕ) (h : i + 1 < l.length) :
    (l[i], l[i+1]) ∈ l.zip l.tail := by
  have hz : i < (l.zip l.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [List.getElem_zip, List.getElem_tail] using List.getElem_mem hz

/-- The inclusive/strict cutoff can straddle at most one vertex arc of each member. -/
private theorem residual_cutoff (b : V ⊕ V → ℤ)
    (hb : IsSCCOrder (residualDigraph U H) b) (a : ℤ) :
    let X := residualCut b a
    X.card ≤ r ∧ (∀ v ∈ X, U.UsesVertex v) ∧
      (∀ i, ((U.paths i).verts.toFinset ∩ X).card ≤ 1) ∧
      SublevelIsSuffix H (residualTime b) a X := by
  classical
  let X := residualCut b a
  have memX (v : V) : v ∈ X ↔ b (.inl v) ≤ a ∧ a < residualTime b v := by
    simp [X, residualCut]
  have used (v : V) (hv : v ∈ X) : U.UsesVertex v := by
    by_contra hn
    have h := hb.2 (.inl v) (.inr v) (Or.inl ⟨rfl, hn⟩)
    exact ((memX v).1 hv).2.not_ge (h.trans ((memX v).1 hv).1)
  have leg (v : V) (hv : U.UsesVertex v) : b (.inl v) ≤ residualTime b v :=
    hb.2 (.inr v) (.inl v) (Or.inl ⟨rfl, hv⟩)
  have arc (v w : V) (h : U.arcGraph.Adj v w) : residualTime b v ≤ b (.inl w) :=
    hb.2 (.inl w) (.inr v) (Or.inr h)
  have one (i : Fin r) : ((U.paths i).verts.toFinset ∩ X).card ≤ 1 := by
    let l := (U.paths i).verts
    have mono (s t : ℕ) (hs : s < l.length) (ht : t < l.length) (hst : s < t) :
        residualTime b l[s] ≤ b (.inl l[t]) := by
      induction t with
      | zero => omega
      | succ t ih =>
        have ht' : t < l.length := by omega
        have hadj := arc _ _ ⟨i, walk_arc_at l t ht⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hst) with h | h
        · exact ((ih ht' h).trans (leg _ ⟨i, List.getElem_mem ht'⟩)).trans hadj
        · subst t
          exact hadj
    apply Finset.card_le_one.mpr
    intro v hv w hw
    obtain ⟨hv, hXv⟩ := Finset.mem_inter.mp hv
    obtain ⟨hw, hXw⟩ := Finset.mem_inter.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
    rcases lt_trichotomy s t with h | rfl | h
    · exact False.elim (((memX _).1 hXv).2.not_ge ((mono s t hs ht h).trans ((memX _).1 hXw).1))
    · rfl
    · exact False.elim (((memX _).1 hXw).2.not_ge ((mono t s ht hs h).trans ((memX _).1 hXv).1))
  let idx (x : X) : Fin r := (used x x.property).choose
  have bound := Fintype.card_le_of_injective idx (by
    intro x y h
    apply Subtype.ext
    apply Finset.card_le_one.mp (one (idx y)) x
    · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (h ▸ (used x x.property).choose_spec), x.property⟩
    · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (used y y.property).choose_spec, y.property⟩)
  refine ⟨by simpa using bound, used, one, ?_⟩
  intro P hav i j hij hi
  let l := P.verts
  have go (s t : ℕ) (hs : s < l.length) (ht : t < l.length) (hst : s ≤ t)
      (hlo : residualTime b l[s] ≤ a) : residualTime b l[t] ≤ a := by
    induction t with
    | zero =>
      obtain rfl : s = 0 := by omega
      exact hlo
    | succ t ih =>
      rcases Nat.lt_or_eq_of_le hst with h | h
      · have ht' : t < l.length := by omega
        have hprev := ih ht' (by omega)
        have hadj := (List.isChain_iff_getElem.mp P.chain) t ht
        have low := (hb.2 (.inr l[t]) (.inl l[t+1]) (Or.inr hadj)).trans hprev
        exact le_of_not_gt fun bad => hav _ (List.getElem_mem ht) ((memX _).2 ⟨low,bad⟩)
      · subst s
        exact hlo
  exact go i j i.isLt j.isLt hij hi

private theorem split_at_zip_arc {α : Type*} (l : List α) {x y : α}
    (h : (x,y) ∈ l.zip l.tail) : ∃ a c, l = a ++ x :: y :: c := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    cases l with
    | nil => simp at h
    | cons d l =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | h
      · exact ⟨[], l, rfl⟩
      · obtain ⟨a,c,ha⟩ := ih h
        exact ⟨b::a,c,congrArg (b :: ·) ha⟩

omit [Fintype V] in
/-- A full linkage saturates the cut after a single indispensable arc is deleted.
Its members use all available crossing positions, including the deleted arc itself. -/
private theorem residual_strict_of_cut (u v : V) (b : V ⊕ V → ℤ)
    (hb : IsSCCOrder (residualDigraph U H) b)
    (A B : Finset V) (hAB : A ⊆ B) (hS : U.starts ⊆ B) (hT : Disjoint A U.ends)
    (hclose : ∀ x ∈ A, ∀ y, (deleteArc (H ⊔ U.arcGraph) u v).Adj x y → y ∈ B)
    (hsize : (B \ A).card < r) (huv : U.arcGraph.Adj u v) (hH : ¬ H.Adj u v) :
    residualTime b u < b (.inl v) := by
  classical
  let X := B \ A
  let vert : Option X → V
    | none => u
    | some z => z.val
  let good : Option X → Prop
    | none => u ∈ A ∧ v ∉ B
    | some _ => True
  have hit (l : List V) (hn : l ≠ []) (hc : l.IsChain U.arcGraph.Adj)
      (hs : l.head hn ∈ B) (ht : l.getLast hn ∉ A) :
      ∃ z, vert z ∈ l ∧ good z := by
    induction l with
    | nil => contradiction
    | cons x l ih =>
      change x ∈ B at hs
      by_cases hx : x ∈ A
      · cases l with
        | nil => exact False.elim (ht hx)
        | cons y l =>
          obtain ⟨hxy,hc'⟩ := List.isChain_cons_cons.mp hc
          by_cases hy : y ∈ B
          · obtain ⟨z,hz,hg⟩ := ih (by simp) hc' hy ht
            exact ⟨z, List.mem_cons_of_mem _ hz, hg⟩
          · have he : (x,y) = (u,v) := by
              by_contra hne
              exact hy (hclose x hx y ⟨Or.inr hxy,hne⟩)
            cases he
            exact ⟨none, List.mem_cons_self, hx,hy⟩
      · exact ⟨some ⟨x, Finset.mem_sdiff.mpr ⟨hs,hx⟩⟩, List.mem_cons_self, trivial⟩
  have chain (i : Fin r) : (U.paths i).verts.IsChain U.arcGraph.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    exact ⟨i,walk_arc_at _ j hj⟩
  have start (i : Fin r) : (U.paths i).start ∈ B := hS (by simp [Linkage.starts])
  have finish (i : Fin r) : (U.paths i).finish ∉ A := fun h =>
    Finset.disjoint_left.mp hT h (by simp [Linkage.ends])
  choose slot hmem hgood using fun i : Fin r =>
    hit _ (U.paths i).nonempty (chain i) (start i) (finish i)
  have only {i j : Fin r} {x : V} (hi : x ∈ (U.paths i).verts) (hj : x ∈ (U.paths j).verts) :
      i = j := by
    by_contra hne
    exact List.disjoint_left.mp (U.disjoint hne) hi hj
  have hinj : Function.Injective slot := fun i j eq => only (eq ▸ hmem i) (hmem j)
  have hle := Fintype.card_le_of_injective slot hinj
  have hcard : Fintype.card (Option X) = X.card + 1 := by simp
  have hbij := (Fintype.bijective_iff_injective_and_card slot).mpr
    ⟨hinj, le_antisymm hle (by rw [hcard, Fintype.card_fin]; exact hsize)⟩
  have uniq {i : Fin r} {z : Option X} (hz : vert z ∈ (U.paths i).verts) : slot i = z := by
    obtain ⟨j,rfl⟩ := hbij.2 z
    rw [only hz (hmem j)]
  obtain ⟨i0,hi0⟩ := hbij.2 none
  have hev : u ∈ A ∧ v ∉ B := by simpa only [hi0] using hgood i0
  have cover {x : V} (hB : x ∈ B) (hA : x ∉ A) : U.UsesVertex x := by
    obtain ⟨i,hi⟩ := hbij.2 (some ⟨x, Finset.mem_sdiff.mpr ⟨hB,hA⟩⟩)
    have hm := hmem i
    rw [hi] at hm
    exact ⟨i,hm⟩
  -- A reverse linkage arc leaving the split cut would produce two crossing positions
  -- on disjoint portions of the same simple path.
  have back {x y : V} (harc : U.arcGraph.Adj x y) (hy : y ∈ B) : x ∈ A := by
    by_contra hx
    obtain ⟨i,hi⟩ := harc
    obtain ⟨l,t,hlt⟩ := split_at_zip_arc _ hi
    have hsplit : (U.paths i).verts = (l ++ [x]) ++ (y :: t) := by simpa using hlt
    have hc := List.isChain_append.mp (hsplit ▸ chain i)
    have hl : l ++ [x] ≠ [] := by simp
    have hstart := start i
    change (U.paths i).verts.head _ ∈ B at hstart
    simp only [hsplit, List.head_append_of_ne_nil hl] at hstart
    have hend := finish i
    change (U.paths i).verts.getLast _ ∉ A at hend
    simp only [hsplit, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y t)] at hend
    obtain ⟨z,hz,_⟩ := hit _ hl hc.1 hstart (by simpa using hx)
    obtain ⟨w,hw,_⟩ := hit (y :: t) (by simp) hc.2.1 hy hend
    have hz' := uniq (i:=i) (z:=z) (hsplit.symm ▸ List.mem_append_left _ hz)
    have hw' := uniq (i:=i) (z:=w) (hsplit.symm ▸ List.mem_append_right _ hw)
    obtain rfl : z = w := hz'.symm.trans hw'
    exact (List.nodup_append.mp (hsplit ▸ (U.paths i).nodup)).2.2 _ hz _ hw rfl
  let inside : V ⊕ V → Prop := Sum.elim (· ∈ B) (· ∈ A)
  have closed {s t : V ⊕ V} (h : (residualDigraph U H).Adj s t) : inside s → inside t := by
    cases s with
    | inl x =>
      cases t with
      | inl y => contradiction
      | inr y =>
        rcases h with ⟨rfl,hn⟩ | harc
        · exact fun hB => by_contra fun hA => hn (cover hB hA)
        · exact back harc
    | inr x =>
      cases t with
      | inr y => contradiction
      | inl y =>
        rcases h with ⟨rfl,_⟩ | hHxy
        · exact fun hA => hAB hA
        · intro hA
          apply hclose x hA y
          refine ⟨Or.inl hHxy, ?_⟩
          rintro ⟨⟩
          exact hH hHxy
  have closed' {s t} (h : ReflTransGen (residualDigraph U H).Adj s t) : inside s → inside t := by
    induction h with
    | refl => exact id
    | tail _ h ih => exact (closed h) ∘ ih
  apply lt_of_le_of_ne (hb.2 (.inl v) (.inr u) (Or.inr huv))
  intro heq
  exact hev.2 (closed' (((hb.1 (.inr u) (.inl v)).mp heq).1) hev.1)

theorem residualOrdering (D : Digraph V) : ResidualOrdering D := by
  intro r U H _ hmin
  obtain ⟨b, hb⟩ := exists_sccOrder (residualDigraph U H)
  refine ⟨b, hb, ?_, residual_cutoff b hb⟩
  intro u v huv
  obtain ⟨i, hi⟩ := huv
  obtain ⟨l, t, split⟩ := split_at_zip_arc _ hi
  have usedU : U.UsesVertex u := ⟨i, by simp [split]⟩
  have usedV : U.UsesVertex v := ⟨i, by simp [split]⟩
  have arc : U.arcGraph.Adj u v := ⟨i, hi⟩
  refine ⟨hb.2 (.inr u) (.inl u) (Or.inl ⟨rfl, usedU⟩),
    hb.2 (.inl v) (.inr u) (Or.inr arc), hb.2 (.inr v) (.inl v) (Or.inl ⟨rfl, usedV⟩), ?_⟩
  intro hH
  rcases linkage_or_barrier (deleteArc (H ⊔ U.arcGraph) u v) U.starts U.ends r with
    ⟨L, hS, hT⟩ | ⟨A, B, hS, hT, hAB, hc, hsize⟩
  · exact (hmin u v arc hH ⟨L, Finset.eq_of_subset_of_card_le hS (by simp),
      Finset.eq_of_subset_of_card_le hT (by simp)⟩).elim
  · exact residual_strict_of_cut u v b hb A B hAB hS hT hc hsize arc hH

theorem main : Statement.{u} :=
  ⟨fun _ _ _ D => ⟨exists_sccOrder D.val, terminalMenger D.val, setMenger D.val,
    residualOrdering D.val⟩, pairRamsey, erdosSzekeres, intervalDichotomy⟩

end GroupOptimization.DirectedPaths
