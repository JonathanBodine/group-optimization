import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GeelenGerardsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

/-! Nonzero paths for Theorem 2.5 and Corollary 2.6. -/
namespace geelenGerards_aux_Paths

variable {Γ V : Type} [AddCommGroup Γ]

private instance : Zero (Cost Γ V) := ⟨⟨fun _ _ _ ↦ 0,fun _ _ _ ↦ rfl⟩⟩

private inductive Trip (G : Net Γ V) (w : Cost Γ V) : V → V → Γ → Set V → ℕ → Prop
  | nil (x : V) : Trip G w x x 0 {x} 0
  | step {x y z b c S d} (adj : G.adj x y b) (away : x ∉ S)
      (tail : Trip G w y z c S d) : Trip G w x z (b+c) (insert x S) (w.fee x y b + d)

variable {G : Net Γ V} {w : Cost Γ V} {x y z : V}
  {b c : Γ} {S T : Set V} {d e : ℕ}

namespace Trip

private theorem left (h : Trip G w x y b S d) : x ∈ S := by
  cases h <;> simp

private theorem right (h : Trip G w x y b S d) : y ∈ S := by
  induction h with
  | nil => simp
  | step _ _ _ ih => exact Set.mem_insert_of_mem _ ih

private theorem same (h : Trip G w x y b S d) (eq : x = y) : b = 0 ∧ S = {x} ∧ d = 0 := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | step _ away tail => exact False.elim (away (eq.symm ▸ tail.right))

/-- Concatenation preserves simplicity when only the meeting vertex can be shared. -/
private theorem merge (h : Trip G w x y b S d) (k : Trip G w y z c T e)
    (sub : S ∩ T ⊆ {y}) : Trip G w x z (b+c) (S ∪ T) (d+e) := by
  induction h with
  | nil =>
    rw [zero_add, zero_add, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr k.left)]
    exact k
  | @step x u y a b S d adj away tail ih =>
    have out : x ∉ T := by
      intro hx
      have eq : x = y := sub ⟨Set.mem_insert _ _, hx⟩
      exact away (eq.symm ▸ tail.right)
    rw [add_assoc, add_assoc, Set.insert_union]
    exact step adj (fun hx ↦ hx.elim away out)
      (ih k (fun _ hv ↦ sub ⟨Set.mem_insert_of_mem _ hv.1, hv.2⟩))

private theorem edge (w : Cost Γ V) (h : G.adj x y b) : Trip G w x y b {x,y} (w.fee x y b) := by
  simpa using step h (show x ∉ ({y} : Set V) from G.ne h) (nil (G := G) (w := w) y)

private theorem reverse (h : Trip G w x y b S d) :
    Trip G w y x (-b) S d := by
  induction h with
  | nil x => simpa using (nil (G := G) (w := w) x)
  | @step x u y a b S d adj away tail ih =>
    have m := ih.merge (edge w (G.symm adj)) (by
      intro v hv
      rcases hv.2 with h | h
      · exact h
      · have hx : v = x := h
        exact False.elim (away (hx ▸ hv.1)))
    have sets : S ∪ {u,x} = insert x S := by
      have := tail.left
      grind
    rw [sets, w.symm, Nat.add_comm d] at m
    rwa [neg_add_rev]

/-- Cutting at the first vertex contributes the trivial initial path. -/
private theorem splitFirst (h : Trip G w x y b S d) :
    ∃ a c L R l r, Trip G w x x a L l ∧ Trip G w x y c R r ∧
      L ∪ R = S ∧ L ∩ R = {x} ∧ a+c = b ∧ l+r = d := by
  have sub := Set.singleton_subset_iff.mpr h.left
  exact ⟨0, b, {x}, S, 0, d, nil _, h, Set.union_eq_self_of_subset_left sub,
    Set.inter_eq_self_of_subset_left sub, zero_add _, zero_add _⟩

private theorem split (h : Trip G w x y b S d) (hz : z ∈ S) :
    ∃ a c L R l r, Trip G w x z a L l ∧ Trip G w z y c R r ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b ∧ l+r = d := by
  induction h with
  | nil x =>
    have eq : z = x := hz
    subst z
    exact splitFirst (nil _)
  | @step x u y a b S d adj away tail ih =>
    rcases hz with eq | hz
    · subst z
      exact splitFirst (step adj away tail)
    obtain ⟨p,q,L,R,l,r,hL,hR,union,meet,rfl,rfl⟩ := ih hz
    rw [← union] at away
    refine ⟨a+p,q,insert x L,R,w.fee x u a+l,r,step adj (fun hx ↦ away (.inl hx)) hL,
      hR, ?_, ?_, add_assoc _ _ _, add_assoc _ _ _⟩
    · rw [Set.insert_union, union]
    · rw [← meet]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      grind

private theorem path (h : Trip G w x y b S d) : Trip G 0 x y b S 0 := by
  induction h with
  | nil => exact nil _
  | step adj away _ ih => exact step adj away ih

private theorem recost (h : Trip G w x y b S d) (v : Cost Γ V) : ∃ e, Trip G v x y b S e := by
  induction h with
  | nil => exact ⟨_, nil _⟩
  | step adj away _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, step adj away tail⟩

end Trip

variable {A D : Set V} {p : V → Γ} {B C : Set (V × Γ)} {u : V × Γ}

/-- One member of an A-collection, with its set of loose ends. The terminal
potential p allows the set A to be enlarged without changing old gains. -/
private inductive Piece (G : Net Γ V) (w : Cost Γ V) (A : Set V) (p : V → Γ) :
    Set V → Set (V × Γ) → ℕ → Prop
  | loose {x y a S d} (h : Trip G w x y a S d) (hx : x ∈ A)
      (ends : ∀ z ∈ S, z ∈ A → z = x) : Piece G w A p S {(y,p x + a)} d
  | paired {x y a S d} (h : Trip G w x y a S d) (hx : x ∈ A) (hy : y ∈ A)
      (nz : p x + a ≠ p y) (ends : ∀ z ∈ S, z ∈ A → z = x ∨ z = y) :
      Piece G w A p S ∅ d

private inductive Family (G : Net Γ V) (w : Cost Γ V) (A : Set V) (p : V → Γ) :
    Set V → Set (V × Γ) → ℕ → Prop
  | empty : Family G w A p ∅ ∅ 0
  | one {S : Set V} {B : Set (V × Γ)} {d : ℕ} (h : Piece G w A p S B d) : Family G w A p S B d
  | join {S T : Set V} {B C : Set (V × Γ)} {d e : ℕ} (h : Family G w A p S B d) (k : Family G w A p T C e)
      (dis : Disjoint S T) : Family G w A p (S ∪ T) (B ∪ C) (d+e)

private theorem Trip.distinct (h : Trip G w x y b S d) (nz : p x + b ≠ p y) : x ≠ y := by
  intro eq
  exact nz (by rw [(h.same eq).1,add_zero,eq])

private theorem Piece.trivial (G : Net Γ V) (w : Cost Γ V) (p : V → Γ) (hx : x ∈ A) :
    Piece G w A p {x} {(x,p x)} 0 := by
  simpa only [add_zero] using
    (Piece.loose (p := p) (Trip.nil (G := G) (w := w) x) hx (fun _ h _ ↦ h))

private theorem Piece.mem (h : Piece G w A p S B d) (hu : u ∈ B) : u.1 ∈ S := by
  cases h with
  | paired => exact hu.elim
  | loose h => rw [Set.mem_singleton_iff] at hu; rw [hu]; exact h.right

private theorem Family.mem (h : Family G w A p S B d) (hu : u ∈ B) : u.1 ∈ S := by
  induction h with
  | empty => exact hu.elim
  | one h => exact h.mem hu
  | join _ _ _ ih ik => exact hu.imp ih ik

private theorem Family.disjoint (h : Family G w A p S B d) (k : Family G w A p T C e)
    (dis : Disjoint S T) : Disjoint B C :=
  Set.disjoint_left.mpr fun _ hu hv ↦ Set.disjoint_left.mp dis (h.mem hu) (k.mem hv)

private theorem Family.unique (h : Family G w A p S B d) {v : V × Γ}
    (hu : u ∈ B) (hv : v ∈ B) (eq : u.1 = v.1) : u = v := by
  induction h with
  | empty => exact hu.elim
  | one h =>
    cases h with
    | paired => exact hu.elim
    | loose => exact (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm
  | join h k dis ih ik =>
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact ih hu hv
    · exact (Set.disjoint_left.mp dis (eq ▸ h.mem hu) (k.mem hv)).elim
    · exact (Set.disjoint_left.mp dis (eq.symm ▸ h.mem hv) (k.mem hu)).elim
    exact ik hu hv

private theorem Family.recost (h : Family G w A p S B d) (v : Cost Γ V) :
    ∃ e, Family G v A p S B e := by
  induction h with
  | empty => exact ⟨0,.empty⟩
  | one h =>
    cases h with
    | loose t hx ends =>
      obtain ⟨_,q⟩ := t.recost v
      exact ⟨_,.one (.loose q hx ends)⟩
    | paired t hx hy nz ends =>
      obtain ⟨_,q⟩ := t.recost v
      exact ⟨_,.one (.paired q hx hy nz ends)⟩
  | join _ _ dis ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.join k dis⟩

private theorem Family.take (h : Family G w A p S B d) (hx : x ∈ S) :
    ∃ L R P Q l r, Piece G w A p L P l ∧ Family G w A p R Q r ∧
      x ∈ L ∧ Disjoint L R ∧ L ∪ R = S ∧ P ∪ Q = B ∧ l+r = d := by
  induction h with
  | empty => exact hx.elim
  | one h =>
    exact ⟨_,_,_,_,_,_,h,.empty,hx,by simp,Set.union_empty _,Set.union_empty _,Nat.add_zero _⟩
  | join h k dis ih ik =>
    rcases hx with hx|hx
    · obtain ⟨L,R,P,Q,l,r,f,g,hit,off,rfl,rfl,rfl⟩ := ih hx
      obtain ⟨left,right⟩ := Set.disjoint_union_left.mp dis
      exact ⟨_,_,_,_,_,_,f,g.join k right,hit,off.union_right left,(Set.union_assoc ..).symm,
        (Set.union_assoc ..).symm,(Nat.add_assoc ..).symm⟩
    obtain ⟨L,R,P,Q,l,r,f,g,hit,off,rfl,rfl,rfl⟩ := ik hx
    obtain ⟨left,right⟩ := Set.disjoint_union_right.mp dis
    exact ⟨_,_,_,_,_,_,f,h.join g right,hit,left.symm.union_right off,Set.union_left_comm ..,
      Set.union_left_comm ..,Nat.add_left_comm ..⟩

/-- Charge a unit for an edge outside a fixed part or inconsistent with
the chosen potential on that part. -/
private def toll (l : V → V) (r : V → Γ) : Cost Γ V where
  fee x y a := if l x = l y ∧ r x + a = r y then 0 else 1
  symm := by
    intro x y b
    have h : l y = l x ∧ r y + -b = r x ↔ l x = l y ∧ r x + b = r y := by
      rw [← sub_eq_add_neg,sub_eq_iff_eq_add]
      exact and_congr eq_comm eq_comm
    simp only [h]

private theorem Trip.free {l : V → V} {r : V → Γ}
    (h : Trip G (toll l r) x y b S d) (hd : d = 0) : l x = l y ∧ r x + b = r y := by
  induction h with
  | nil => simp
  | @step x y z a b S d adj _ _ ih =>
    have cost := Nat.add_eq_zero_iff.mp hd
    obtain ⟨eq,val⟩ := ih cost.2
    have cheap : l x = l y ∧ r x + a = r y := by
      by_contra no
      have c := cost.1
      simp [toll,no] at c
    exact ⟨cheap.1.trans eq,by rw [← add_assoc,cheap.2,val]⟩

private theorem Trip.paint (h : Trip G w x y b S d) : ∃ r : V → Γ,
    r x + b = r y ∧ ∀ (l : V → V) (q : V → Γ),
      (∀ z ∈ S, l z = l x) → (∀ z ∈ S, q z = r z) → Trip G (toll l q) x y b S 0 := by
  induction h with
  | nil x => exact ⟨0,by simp,fun _ _ _ _ ↦ .nil _⟩
  | @step x y z a b S d adj away tail ih =>
    obtain ⟨r,eq,ok⟩ := ih
    let q := update r x (r y - a)
    have off (u) (hu : u ∈ S) : q u = r u :=
      update_of_ne (show u ≠ x from fun e ↦ away (e ▸ hu)) _ _
    have value : q x + a = q y := by
      rw [off y tail.left,show q x = _ from update_self ..,sub_add_cancel]
    refine ⟨q,?_,fun l t hl ht ↦ ?_⟩
    · rw [← add_assoc,value,off y tail.left,off z tail.right,eq]
    have hy := hl y (.inr tail.left)
    have hq := ok l t (fun u hu ↦ (hl u (.inr hu)).trans hy.symm)
      (fun u hu ↦ (ht u (.inr hu)).trans (off u hu))
    have hz : (toll l t).fee x y a = 0 := by
      simp only [toll,hy,ht x (.inl rfl),ht y (.inr tail.left),value,and_self,ite_true]
    simpa only [hz,zero_add] using Trip.step adj away hq

private theorem Trip.repaint {l m : V → V} {r q : V → Γ}
    (h : Trip G (toll l r) x y b S d)
    (hl : ∀ z ∈ S, m z = l z) (hr : ∀ z ∈ S, q z = r z) :
    Trip G (toll m q) x y b S d := by
  induction h with
  | nil => exact .nil _
  | @step x y z a b S d adj away tail ih =>
    have eq : (toll l r).fee x y a = (toll m q).fee x y a := by
      simp [toll,hl x (.inl rfl),hl y (.inr tail.left),hr x (.inl rfl),hr y (.inr tail.left)]
    rw [eq]
    exact .step adj away (ih (fun u hu ↦ hl u (.inr hu)) (fun u hu ↦ hr u (.inr hu)))

private theorem Family.repaint {l m : V → V} {r q : V → Γ}
    (h : Family G (toll l r) A p S B d)
    (hl : ∀ z ∈ S, m z = l z) (hr : ∀ z ∈ S, q z = r z) :
    Family G (toll m q) A p S B d := by
  induction h with
  | empty => exact .empty
  | one h =>
    cases h with
    | loose t hx ends => exact .one (.loose (t.repaint hl hr) hx ends)
    | paired t hx hy nz ends => exact .one (.paired (t.repaint hl hr) hx hy nz ends)
  | join _ _ dis ih ik =>
    exact .join (ih (fun u hu ↦ hl u (.inl hu)) (fun u hu ↦ hr u (.inl hu)))
      (ik (fun u hu ↦ hl u (.inr hu)) (fun u hu ↦ hr u (.inr hu))) dis

private def Valid (A S : Set V) (p : V → Γ) (l : V → V) (r : V → Γ) :=
  (∀ x ∈ S, l x ∈ S) ∧
  ∀ x ∈ S ∩ A, ∀ y ∈ S ∩ A, x ≠ y → l x = l y →
    p x - r x ≠ p y - r y ∧ ∀ z ∈ S ∩ A, l x = l z → z = x ∨ z = y

private theorem Family.paint (h : Family G w A p S B d) :
    ∃ l r, Valid A S p l r ∧ Family G (toll l r) A p S B 0 := by
  induction h with
  | empty => exact ⟨id,0,⟨by simp,by simp⟩,.empty⟩
  | one h =>
    cases h with
    | @loose x y a S d t hx ends =>
      obtain ⟨r,_,ok⟩ := t.paint
      refine ⟨fun _ ↦ x,r,⟨fun _ _ ↦ t.left,?_⟩,.one (.loose
        (ok _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) hx ends)⟩
      exact fun u hu v hv ne _ ↦ (ne ((ends u hu.1 hu.2).trans (ends v hv.1 hv.2).symm)).elim
    | @paired x y a S d t hx hy nz ends =>
      obtain ⟨r,val,ok⟩ := t.paint
      refine ⟨fun _ ↦ x,r,⟨fun _ _ ↦ t.left,?_⟩,.one (.paired
        (ok _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) hx hy nz ends)⟩
      have diff : p x - r x ≠ p y - r y := by
        intro eq
        apply nz
        calc
          p x + a = (p x - r x) + (r x + a) := by abel
          _ = p y := by rw [val,eq,sub_add_cancel]
      intro u hu v hv ne _
      rcases ends u hu.1 hu.2 with rfl|rfl <;> rcases ends v hv.1 hv.2 with h|h <;>
        subst v <;> first | exact (ne rfl).elim | exact ⟨diff,fun z hz _ ↦ ends z hz.1 hz.2⟩ |
          exact ⟨diff.symm,fun z hz _ ↦ (ends z hz.1 hz.2).symm⟩
  | @join S T B C d e h k dis ih ik =>
    obtain ⟨l,r,⟨lhs,vl⟩,f⟩ := ih
    obtain ⟨m,q,⟨rhs,vr⟩,g⟩ := ik
    let i (x : V) := if x ∈ S then l x else m x
    let a (x : V) := if x ∈ S then r x else q x
    have ls (x) (hx : x ∈ S) : i x = l x := ite_eq_left hx
    have lt (x) (hx : x ∈ T) : i x = m x := ite_eq_right (Set.disjoint_right.mp dis hx)
    have rs (x) (hx : x ∈ S) : a x = r x := ite_eq_left hx
    have rt (x) (hx : x ∈ T) : a x = q x := ite_eq_right (Set.disjoint_right.mp dis hx)
    refine ⟨i,a,⟨?_,?_⟩,(f.repaint ls rs).join (g.repaint lt rt) dis⟩
    · rintro x (hx|hx)
      · exact .inl ((ls x hx).symm ▸ lhs x hx)
      exact .inr ((lt x hx).symm ▸ rhs x hx)
    have sep (x) (hx : x ∈ S) (y) (hy : y ∈ T) : i x ≠ i y := by
      rw [ls x hx,lt y hy]
      exact fun eq ↦ Set.disjoint_left.mp dis (eq ▸ lhs x hx) (rhs y hy)
    rintro x ⟨hx,ax⟩ y ⟨hy,ay⟩ ne eq
    rcases hx with hx|hx
    · have lft (z) (hz : z ∈ S ∪ T) (e : i x = i z) : z ∈ S :=
        hz.resolve_right (fun h ↦ sep x hx z h e)
      have h := lft _ hy eq
      obtain ⟨diff,other⟩ := vl x ⟨hx,ax⟩ y ⟨h,ay⟩ ne
        ((ls x hx).symm.trans (eq.trans (ls y h)))
      rw [rs x hx,rs y h]
      exact ⟨diff,fun z hz e ↦ other z ⟨lft _ hz.1 e,hz.2⟩
        ((ls x hx).symm.trans (e.trans (ls z (lft _ hz.1 e))))⟩
    have rgt (z) (hz : z ∈ S ∪ T) (e : i x = i z) : z ∈ T :=
      hz.resolve_left (fun h ↦ sep z h x hx e.symm)
    have h := rgt _ hy eq
    obtain ⟨diff,other⟩ := vr x ⟨hx,ax⟩ y ⟨h,ay⟩ ne
      ((lt x hx).symm.trans (eq.trans (lt y h)))
    rw [rt x hx,rt y h]
    exact ⟨diff,fun z hz e ↦ other z ⟨rgt _ hz.1 e,hz.2⟩
      ((lt x hx).symm.trans (e.trans (lt z (rgt _ hz.1 e))))⟩

private theorem Family.remove (h : Family G w A p S B d) (hu : u ∈ B) :
    ∃ x ∈ A, ∃ L R b l r, Trip G w x u.1 b L l ∧ p x + b = u.2 ∧
      (∀ z ∈ L, z ∈ A → z = x) ∧ Family G w A p R (B \ {u}) r ∧
      Disjoint L R ∧ L ∪ R = S ∧ l + r = d := by
  obtain ⟨L,R,P,Q,l,r,f,g,hit,off,rfl,rfl,rfl⟩ := h.take (h.mem hu)
  have out : u ∉ Q := fun h ↦ Set.disjoint_left.mp off hit (g.mem h)
  have mem := hu.resolve_right out
  cases f with
  | paired => exact mem.elim
  | loose t hx ends =>
    obtain rfl := Set.mem_singleton_iff.mp mem
    refine ⟨_,hx,_,_,_,_,_,t,rfl,ends,?_,off,rfl,rfl⟩
    rw [Set.union_sdiff_distrib,Set.sdiff_self,Set.empty_union,
      Set.sdiff_singleton_eq_self out]
    exact g

private theorem Family.start (h : Family G w A p S B 0) (hx : x ∈ S) (ha : x ∈ A) :
    ∃ y b L, Trip G w x y b L 0 ∧ L ⊆ S ∧
      (∀ z ∈ L, z ∈ A → z = x ∨ z = y) ∧
      ((y ∈ A ∧ y ≠ x) ∨ (y,p x + b) ∈ B) := by
  obtain ⟨L,R,P,Q,l,r,f,_,hit,_,rfl,rfl,sum⟩ := h.take hx
  obtain rfl := (Nat.add_eq_zero_iff.mp sum).1
  cases f with
  | loose t hx ends =>
    obtain rfl := ends x hit ha
    exact ⟨_,_,_,t,Set.subset_union_left,fun z hz h ↦ .inl (ends z hz h),.inr (.inl rfl)⟩
  | paired t hu hv nz ends =>
    rcases ends x hit ha with rfl | rfl
    · exact ⟨_,_,_,t,Set.subset_union_left,ends,.inl ⟨hv,(t.distinct nz).symm⟩⟩
    exact ⟨_,_,_,t.reverse,Set.subset_union_left,
      fun z hz h ↦ (ends _ hz h).symm,.inl ⟨hu,t.distinct nz⟩⟩

private theorem Trip.first (h : Trip G w x y b S d) (hit : (S ∩ T).Nonempty) (eq : 0 = d) :
    ∃ z ∈ T, ∃ a L, Trip G w x z a L 0 ∧ L ⊆ S ∧ L ∩ T ⊆ {z} := by
  induction h with
  | nil x =>
    obtain ⟨_,rfl,hx⟩ := hit
    exact ⟨_,hx,0,_,.nil _,Set.Subset.rfl,Set.inter_subset_left⟩
  | @step x u y a b S d adj away _ ih =>
    by_cases hx : x ∈ T
    · exact ⟨_,hx,0,_,.nil _,Set.singleton_subset_iff.mpr (Set.mem_insert _ _),Set.inter_subset_left⟩
    have tail : (S ∩ T).Nonempty := by
      obtain ⟨v,hv,ht⟩ := hit
      exact ⟨v,(Set.mem_insert_iff.mp hv).resolve_left (fun e ↦ hx (e ▸ ht)),ht⟩
    obtain ⟨fee,cost⟩ := Nat.add_eq_zero_iff.mp eq.symm
    obtain ⟨z,hz,c,L,p,sub,meet⟩ := ih tail cost.symm
    refine ⟨z,hz,a+c,insert x L,?_,Set.insert_subset_insert sub,?_⟩
    · simpa only [fee,zero_add] using Trip.step adj (fun h ↦ away (sub h)) p
    rintro v ⟨e|h,ht⟩
    · exact (hx (e ▸ ht)).elim
    exact meet ⟨h,ht⟩

variable {l : V → V} {r : V → Γ}

private theorem Valid.nz (valid : Valid A D p l r) (hx : x ∈ D ∩ A) (hy : y ∈ D ∩ A)
    (t : Trip G (toll l r) x y b S 0) (ne : x ≠ y) : p x + b ≠ p y := by
  obtain ⟨same,val⟩ := t.free rfl
  intro eq
  apply (valid.2 _ hx _ hy ne same).1
  rw [← val,← eq]
  abel

private def Possible (G : Net Γ V) (D A : Set V) (p : V → Γ) (B : Set (V × Γ)) : Prop :=
  ∃ S, S ⊆ D ∧ A ⊆ S ∧ ∃ d, Family G 0 A p S B d

private theorem Family.possible (h : Family G w A p S B d) (sub : S ⊆ D)
    (cov : A ⊆ S) : Possible G D A p B := ⟨S,sub,cov,h.recost _⟩

private def Best (G : Net Γ V) (D A : Set V) (p : V → Γ) (B : Set (V × Γ)) : Prop :=
  Possible G D A p B ∧ ∀ C, Possible G D A p C → B.ncard ≤ C.ncard

private def Swap (G : Net Γ V) (w : Cost Γ V) (A : Set V) (p : V → Γ)
    (S : Set V) (B : Set (V × Γ)) (d : ℕ) : Prop :=
  ∃ T ⊆ S, S ∩ A ⊆ T ∧
    ((B.Nonempty ∧ ∃ e, Family G w A p T ∅ e) ∨
      ∃ e < d, ∃ v, Family G w A p T (insert v B) e)

private theorem Trip.concat {L R F : Set V}
    (t : Trip G w x z b F 0) (g : Trip G w z y c R d)
    (meet : F ∩ (L ∪ R) ⊆ {z}) : Trip G w x y (b+c) (F ∪ R) d := by
  simpa only [zero_add] using t.merge g (fun _ h ↦ meet ⟨h.1,.inr h.2⟩)

private theorem Trip.skip {L R F : Set V} {v : V} {a : Γ}
    (q : Trip G w z v a L d) (cost : 0 < d)
    (meet : F ∩ (L ∪ R) ⊆ {z}) (both : L ∩ R = {z}) :
    Disjoint {v} (F ∪ R) := by
  have diff : z ≠ v := fun eq ↦ cost.ne' (q.same eq).2.2
  refine Set.disjoint_singleton_left.mpr ?_
  rintro (h|h)
  · exact diff.symm (meet ⟨h,.inl q.right⟩)
  exact diff.symm (both.subset ⟨q.right,h⟩)

private theorem pairSwap {L R F : Set V} {v : V} {a : Γ}
    (t : Trip G w x z b F 0) (q : Trip G w z v a L d) (g : Trip G w z y c R e)
    (meet : F ∩ (L ∪ R) ⊆ {z}) (both : L ∩ R = {z})
    (hx : x ∈ A) (hv : v ∈ A) (hy : y ∈ A)
    (ends : ∀ u ∈ F ∪ (L ∪ R), u ∈ A → u = x ∨ u = v ∨ u = y)
    (cost : 0 < d) (nz : p x + (b+c) ≠ p y) :
    Swap G w A p (F ∪ (L ∪ R)) ∅ (d + e) := by
  have off := q.skip cost meet both
  have h : Piece G w A p (F ∪ R) ∅ e := by
    refine .paired (t.concat g meet) hx hy nz ?_
    intro u hu ha
    rcases ends u (hu.imp_right Or.inr) ha with rfl|rfl|rfl
    · exact .inl rfl
    · exact (Set.disjoint_left.mp off rfl hu).elim
    exact .inr rfl
  refine ⟨{v} ∪ (F ∪ R),?_,?_,.inr ⟨e,by omega,(v,p v),?_⟩⟩
  · exact Set.union_subset (Set.singleton_subset_iff.mpr (.inr (.inl q.right)))
      (Set.union_subset Set.subset_union_left (Set.subset_union_right.trans Set.subset_union_right))
  · rintro u ⟨hu,ha⟩
    rcases ends u hu ha with rfl|rfl|rfl
    · exact .inr (.inl t.left)
    · exact .inl rfl
    exact .inr (.inr g.right)
  simpa only [Set.singleton_union,zero_add] using
    (Family.one (Piece.trivial G w p hv)).join (Family.one h) off

private theorem exchangePair {L R F : Set V} {v : V} {a : Γ}
    (valid : Valid A D p l r) (sub : A ⊆ D)
    (t : Trip G (toll l r) x z b F 0)
    (q : Trip G (toll l r) z v a L d) (g : Trip G (toll l r) z y c R e)
    (meet : F ∩ (L ∪ R) ⊆ {z}) (both : L ∩ R = {z})
    (hx : x ∈ A) (hv : v ∈ A) (hy : y ∈ A) (ox : x ∉ L ∪ R)
    (ends : ∀ u ∈ F ∪ (L ∪ R), u ∈ A → u = x ∨ u = v ∨ u = y)
    (diff : v ≠ y) (nz : p v + (-a+c) ≠ p y) :
    Swap G (toll l r) A p (F ∪ (L ∪ R)) ∅ (d + e) := by
  have xv : x ≠ v := fun eq ↦ ox (.inl (eq.symm ▸ q.right))
  have xy : x ≠ y := fun eq ↦ ox (.inr (eq.symm ▸ g.right))
  have rev : F ∩ (R ∪ L) ⊆ {z} := by rwa [Set.union_comm R]
  have left (h : d = 0) : p x + (b+a) ≠ p v := by
    subst d
    exact valid.nz ⟨sub hx,hx⟩ ⟨sub hv,hv⟩ (t.concat q rev) xv
  have right (h : e = 0) : p x + (b+c) ≠ p y := by
    subst e
    exact valid.nz ⟨sub hx,hx⟩ ⟨sub hy,hy⟩ (t.concat g meet) xy
  by_cases go : 0 < d ∧ p x + (b+c) ≠ p y
  · exact pairSwap t q g meet both hx hv hy ends go.1 go.2
  have pos : 0 < e := by
    by_contra! le
    have zero := Nat.eq_zero_of_le_zero le
    have dz := Nat.eq_zero_of_not_pos fun h ↦ go ⟨h,right zero⟩
    have xz := (t.free rfl).1
    have eq := (valid.2 x ⟨sub hx,hx⟩ v ⟨sub hv,hv⟩ xv
      (xz.trans (q.free dz).1)).2 y ⟨sub hy,hy⟩ (xz.trans (g.free zero).1)
    exact eq.elim xy.symm diff.symm
  have good : p x + (b+a) ≠ p v := by
    intro bad
    have cost := Nat.pos_of_ne_zero (fun h ↦ left h bad)
    apply go
    refine ⟨cost,fun eq ↦ nz ?_⟩
    rw [← bad,← eq]
    abel
  rw [Set.union_comm L R, add_comm d e]
  exact pairSwap t g q rev (by rwa [Set.inter_comm]) hx hy hv
    (fun u hu ha ↦ (ends u (by rwa [Set.union_comm L R]) ha).imp_right Or.symm) pos good

/-- Exchange at the first vertex of another path, as in the proof of Lemma 4.1
of the nonzero A-path theorem. -/
private theorem Piece.exchange {F : Set V} (valid : Valid A D p l r) (sub : A ⊆ D)
    (piece : Piece G (toll l r) A p S B d) (hz : z ∈ S)
    (t : Trip G (toll l r) x z b F 0)
    (meet : F ∩ S ⊆ {z}) (hx : x ∈ A) (ox : x ∉ S)
    (term : ∀ u ∈ F, u ∈ A → u = x ∨ u = z) :
    Swap G (toll l r) A p (F ∪ S) B d := by
  cases piece with
  | @paired v y a S d path hv hy nz ends =>
    have diff := path.distinct nz
    obtain ⟨c,e,L,R,i,j,q,g,rfl,both,rfl,rfl⟩ := path.split hz
    apply exchangePair valid sub t q.reverse g meet both hx hv hy ox _ diff
    · simpa only [neg_neg] using nz
    intro u hu ha
    rcases hu with hu|hu
    · rcases term u hu ha with h|rfl
      · exact .inl h
      exact .inr (ends _ hz ha)
    exact .inr (ends _ hu ha)
  | @loose v y a S d path hv ends =>
    obtain ⟨c,e,L,R,i,j,q,g,rfl,both,rfl,rfl⟩ := path.split hz
    have xv : x ≠ v := fun eq ↦ ox (.inl (eq.symm ▸ q.left))
    have all (u) (hu : u ∈ F ∪ (L ∪ R)) (ha : u ∈ A) : u = x ∨ u = v := by
      rcases hu with hu|hu
      · rcases term u hu ha with h|rfl
        · exact .inl h
        exact .inr (ends _ hz ha)
      exact .inr (ends _ hu ha)
    have first := t.concat q.reverse (L := R) (by rwa [Set.union_comm R])
    by_cases nz : p x + (b + -c) ≠ p v
    · have inc : F ∪ L ⊆ F ∪ (L ∪ R) := Set.union_subset_union_right _ Set.subset_union_left
      refine ⟨F ∪ L,inc,?_,.inl ⟨Set.singleton_nonempty _,i,.one
        (.paired first hx hv nz (fun u hu ha ↦ all u (inc hu) ha))⟩⟩
      rintro u ⟨hu,ha⟩
      rcases all u hu ha with rfl|rfl
      · exact .inl t.left
      exact .inr q.left
    have pos : 0 < i := Nat.pos_of_ne_zero fun h ↦ by
      subst i
      exact nz (valid.nz ⟨sub hx,hx⟩ ⟨sub hv,hv⟩ first xv)
    have off := q.reverse.skip pos meet both
    have h : Piece G (toll l r) A p (F ∪ R) {(y,p v + (c+e))} j := by
      have eq : p v + (c+e) = p x + (b+e) := by
        rw [← not_not.mp nz]
        abel
      rw [eq]
      refine .loose (t.concat g meet) hx ?_
      intro u hu ha
      exact (all u (hu.imp_right Or.inr) ha).resolve_right fun h ↦
        Set.disjoint_left.mp off h hu
    refine ⟨{v} ∪ (F ∪ R),?_,?_,.inr ⟨j,by omega,(v,p v),?_⟩⟩
    · exact Set.union_subset (Set.singleton_subset_iff.mpr (.inr (.inl q.left)))
        (Set.union_subset Set.subset_union_left (Set.subset_union_right.trans Set.subset_union_right))
    · rintro u ⟨hu,ha⟩
      rcases all u hu ha with rfl|rfl
      · exact .inr (.inl t.left)
      exact .inl rfl
    simpa only [Set.singleton_union,zero_add] using
      (Family.one (Piece.trivial G (toll l r) p hv)).join (Family.one h) off

private theorem Family.move (h : Family G (toll l r) A p S B d)
    (sub : S ⊆ D) (hx : x ∈ A) (ox : x ∉ S) (cov : A ⊆ insert x S)
    (target : Family G (toll l r) A p T C 0) (inc : T ⊆ D)
    (valid : Valid A T p l r) (full : A ⊆ T) :
    (∃ Q ⊆ B, Possible G D A p Q) ∨
      ∃ v L e, L ⊆ D ∧ A ⊆ L ∧ Family G (toll l r) A p L (insert v B) e ∧
        (e < d ∨ v ∈ C) := by
  obtain ⟨y,b,L,t,lt,ends,endpt⟩ := target.start (full hx) hx
  by_cases dis : Disjoint L S
  · have only (z) (hz : z ∈ L) (ha : z ∈ A) : z = x :=
      (Set.mem_insert_iff.mp (cov ha)).resolve_right (Set.disjoint_left.mp dis hz)
    have pair := endpt.resolve_left (fun a ↦ a.2 (only y t.right a.1))
    refine .inr ⟨(y,p x+b),L ∪ S,0+d,Set.union_subset (lt.trans inc) sub,
      cov.trans (Set.insert_subset (.inl t.left) Set.subset_union_right),?_,.inr pair⟩
    rw [← Set.singleton_union]
    exact (Family.one (.loose t hx only)).join h dis
  obtain ⟨z,hz,a,F,walk,part,meet⟩ := t.first (Set.not_disjoint_iff.mp dis) rfl
  obtain ⟨P,R,I,J,i,j,f,k,hit,off,rfl,rfl,rfl⟩ := h.take hz
  have front : F ∩ P ⊆ {z} := fun _ h ↦ meet ⟨h.1,.inl h.2⟩
  have cut : Disjoint F R := Set.disjoint_left.mpr fun u hu hr ↦
    Set.disjoint_left.mp off hit ((show u = z from meet ⟨hu,.inr hr⟩) ▸ hr)
  have term (u) (hu : u ∈ F) (ha : u ∈ A) : u = x ∨ u = z :=
    (Set.mem_insert_iff.mp (cov ha)).imp_right fun h ↦ meet ⟨hu,h⟩
  obtain ⟨Y,ys,inside,alt⟩ := f.exchange valid full hit walk front hx
    (fun h ↦ ox (.inl h)) term
  have apart : Disjoint Y R := (cut.union_left off).mono_left ys
  have span : A ⊆ Y ∪ R := by
    intro u hu
    rcases cov hu with rfl | (h|h)
    · exact .inl (inside ⟨.inl walk.left,hu⟩)
    · exact .inl (inside ⟨.inr h,hu⟩)
    exact .inr h
  have ok : Y ∪ R ⊆ D := Set.union_subset (ys.trans (Set.union_subset
    ((part.trans lt).trans inc) (Set.subset_union_left.trans sub))) (Set.subset_union_right.trans sub)
  rcases alt with ⟨_,e,w⟩|⟨e,cheap,v,w⟩
  · exact .inl ⟨_,Set.union_subset (Set.empty_subset _) Set.subset_union_right,
      (w.join k apart).possible ok span⟩
  exact .inr ⟨v,_,_,ok,span,by rw [← Set.insert_union]; exact w.join k apart,
    .inl (Nat.add_lt_add_right cheap j)⟩

variable [Fintype V] [Fintype Γ]

/-- Lemma 4.1. The sets of loose ends in optimal collections satisfy basis exchange. -/
private theorem Best.exchange (h : Best G D A p B) (k : Best G D A p C) (hu : u ∈ B)
    (out : u ∉ C) : ∃ v ∈ C, v ∉ B ∧ Best G D A p (insert v (B \ {u})) := by
  obtain ⟨T,sub,cov,_,target⟩ := k.1
  obtain ⟨l,r,valid,goal⟩ := target.paint
  let Q := B \ {u}
  have lt : Q.ncard < B.ncard := Set.ncard_lt_ncard
    ⟨Set.sdiff_subset,fun h ↦ (h hu).2 rfl⟩
  have impossible (I) (le : I ⊆ Q) (m : Possible G D A p I) : False :=
    lt.not_ge ((h.2 _ m).trans (Set.ncard_le_ncard le))
  let ok (e : ℕ) := ∃ v S, S ⊆ D ∧ A ⊆ S ∧ Family G (toll l r) A p S (insert v Q) e
  have ex : ∃ e, ok e := by
    obtain ⟨S,sd,as',_,f⟩ := h.1
    obtain ⟨e,f'⟩ := f.recost (toll l r)
    exact ⟨e,u,S,sd,as',by rwa [show insert u Q = B by unfold Q; grind]⟩
  obtain ⟨v,S,sd,as',f⟩ := Nat.find_spec ex
  have no : v ∉ Q := by
    intro hv
    exact impossible _ (Set.insert_subset hv Set.Subset.rfl) (f.possible sd as')
  obtain ⟨x,hx,L,R,b,i,j,trip,_,ends,rest,apart,rfl,sum⟩ := f.remove (Set.mem_insert v Q)
  rw [show insert v Q \ {v} = Q by grind] at rest
  have cover : A ⊆ insert x R := by
    intro a ha
    rcases as' ha with m|m
    · exact .inl (ends a m ha)
    exact .inr m
  rcases rest.move (Set.subset_union_right.trans sd) hx (Set.disjoint_left.mp apart trip.left)
      cover goal sub valid cov with ⟨_,le,poss⟩|⟨z,Y,e,yd,ay,new,alt⟩
  · exact (impossible _ le poss).elim
  have mem := alt.resolve_left fun cheap ↦
    (Nat.find_min' ex (show ok e from ⟨z,Y,yd,ay,new⟩)).not_gt (by omega)
  have poss := new.possible yd ay
  have nz : z ∉ Q := fun hz ↦ impossible _ (Set.insert_subset hz Set.Subset.rfl) poss
  refine ⟨z,mem,fun hz ↦ nz ⟨hz,fun eq ↦ out ((show z = u from eq) ▸ mem)⟩,poss,?_⟩
  intro I hi
  refine le_trans ?_ (h.2 I hi)
  change (insert z Q).ncard ≤ _
  rw [Set.ncard_insert_of_notMem nz]
  exact lt

private def Live (G : Net Γ V) (D A : Set V) (p : V → Γ) (u : V × Γ) :=
  ∃ B, Best G D A p B ∧ u ∈ B

private def Parallel (G : Net Γ V) (D A : Set V) (p : V → Γ) (u v : V × Γ) :=
  ∀ B, Best G D A p B → u ∈ B → v ∈ B → u = v

variable {v z' : V × Γ}

omit [Fintype V] [Fintype Γ] in
private theorem Parallel.same (e : u.1 = v.1) : Parallel G D A p u v := by
  rintro _ ⟨⟨_,_,_,_,f⟩,_⟩ hu hv
  exact f.unique hu hv e

private theorem Parallel.trans (hu : Parallel G D A p u v) (hz : Parallel G D A p v z')
    (hv : Live G D A p v) : Parallel G D A p u z' := by
  intro B best ub zb
  by_contra ne
  have nv : v ∉ B := fun h ↦ ne ((hu _ best ub h).trans (hz _ best h zb))
  let F := {C | Best G D A p C ∧ v ∈ C}
  obtain ⟨C,⟨good,vc⟩,maximal⟩ := Set.exists_max_image F (fun C ↦ (C ∩ B).ncard)
    F.toFinite hv
  have uc : u ∉ C := fun h ↦ nv ((hu _ good h vc) ▸ ub)
  have zc : z' ∉ C := fun h ↦ nv ((hz _ good vc h).symm ▸ zb)
  have sub : ({u,z'} : Set (V × Γ)) ⊆ B \ C :=
    Set.insert_subset ⟨ub,uc⟩ (Set.singleton_subset_iff.mpr ⟨zb,zc⟩)
  have many := Set.ncard_le_ncard sub
  rw [Set.ncard_pair ne] at many
  have eq := le_antisymm (best.2 C good.1) (good.2 B best.1)
  have left := Set.ncard_inter_add_ncard_sdiff_eq_ncard B C
  have right := Set.ncard_inter_add_ncard_sdiff_eq_ncard C B
  rw [Set.inter_comm] at right
  obtain ⟨w,⟨wc,wb⟩,wv⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ({v} : Set (V × Γ)).ncard < (C \ B).ncard by rw [Set.ncard_singleton]; omega)
  obtain ⟨a,ab,ac,b'⟩ := good.exchange best wc wb
  have bigger : C ∩ B ⊂ insert a (C \ {w}) ∩ B := by
    refine ⟨fun x h ↦ ⟨.inr ⟨h.1,fun e ↦ wb ((show x = w from e) ▸ h.2)⟩,h.2⟩,
      fun h ↦ ac (h (show a ∈ insert a (C \ {w}) ∩ B from ⟨.inl rfl,ab⟩)).1⟩
  exact (Set.ncard_lt_ncard bigger).not_ge
    (maximal _ ⟨b',.inr ⟨vc,fun e ↦ wv (show v = w from e).symm⟩⟩)

/-- Claim 5.2. Adjacent loose ends with different transported values
would close to give one more nonzero path. -/
private theorem Parallel.edge (arc : G.adj u.1 v.1 b) (bad : u.2 + b ≠ v.2) :
    Parallel G D A p u v := by
  intro B best hu hv
  by_contra ne
  obtain ⟨S,sd,cov,d,f⟩ := best.1
  obtain ⟨s,hs,L,T,a,i,j,h,ea,ls,rest,apart,rfl,_⟩ := f.remove hu
  obtain ⟨t,ht,R,W,c,m,n,k,ec,rt,g,off,rfl,_⟩ := rest.remove (u := v) ⟨hv,Ne.symm ne⟩
  obtain ⟨lr,lw⟩ := Set.disjoint_union_right.mp apart
  have path := h.merge (Trip.step arc (Set.disjoint_left.mp lr h.right) k.reverse) (by
    rintro i ⟨hi,e|hj⟩
    · exact e
    exact (Set.disjoint_left.mp lr hi hj).elim)
  rw [show L ∪ insert u.1 R = L ∪ R by have := h.right; grind] at path
  have gain : p s + (a + (b + -c)) ≠ p t := by
    intro eq
    apply bad
    rw [← ea,← ec,← eq]
    abel
  have joined : Piece G 0 A p (L ∪ R) ∅ (i + ((0 : Cost Γ V).fee u.1 v.1 b + m)) := by
    refine .paired path hs ht gain ?_
    rintro x (h|h) ha
    · exact .inl (ls x h ha)
    exact .inr (rt x h ha)
  have family := (Family.one joined).join g (lw.union_left off)
  rw [Set.empty_union,Set.union_assoc] at family
  have lt : ((B \ {u}) \ {v}).ncard < B.ncard :=
    lt_of_le_of_lt (Set.ncard_le_ncard Set.sdiff_subset)
      (Set.ncard_lt_ncard (show B \ {u} ⊂ B from ⟨Set.sdiff_subset,fun h ↦ (h hu).2 rfl⟩))
  exact lt.not_ge (best.2 _ (family.possible sd cov))

private def Good (G : Net Γ V) (D A : Set V) (p : V → Γ) (S : Set V) : Prop :=
  S ⊆ D ∧ ∃ x ∈ A, ∃ y ∈ A, ∃ b, Trip G 0 x y b S 0 ∧ p x + b ≠ p y ∧
    ∀ z ∈ S, z ∈ A → z = x ∨ z = y

private def Pack (G : Net Γ V) (D A : Set V) (p : V → Γ) (k : ℕ) : Prop :=
  ∃ f : Fin k → Set V, (∀ i, Good G D A p (f i)) ∧ Pairwise fun i j ↦ Disjoint (f i) (f j)

variable {m n : ℕ}

omit [Fintype V] [Fintype Γ] in
private theorem Pack.empty : Pack G D A p 0 := ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩

omit [Fintype V] [Fintype Γ] in
private theorem Pack.mono (h : Pack G D A p m) (sub : D ⊆ T) (le : n ≤ m) : Pack G T A p n := by
  obtain ⟨f,good,apart⟩ := h
  exact ⟨f ∘ Fin.castLE le,fun i ↦ ⟨(good _).1.trans sub,(good _).2⟩,
    fun _ _ ne ↦ apart ((Fin.castLE_injective le).ne ne)⟩

omit [Fintype V] [Fintype Γ] in
private theorem Pack.join (h : Pack G S A p m) (k : Pack G T A p n) (off : Disjoint S T) :
    Pack G (S ∪ T) A p (m+n) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  let a : Fin m ⊕ Fin n → Set V := Sum.elim f g
  have ok (i) : Good G (S ∪ T) A p (a i) := by
    rcases i with i|i
    · exact ⟨(hf i).1.trans Set.subset_union_left,(hf i).2⟩
    exact ⟨(hg i).1.trans Set.subset_union_right,(hg i).2⟩
  have dis : Pairwise fun i j ↦ Disjoint (a i) (a j) := by
    rintro (i|i) (j|j) ne
    · exact h (fun eq ↦ ne (congrArg Sum.inl eq))
    · exact off.mono (hf i).1 (hg j).1
    · exact off.symm.mono (hg i).1 (hf j).1
    exact k (fun eq ↦ ne (congrArg Sum.inr eq))
  exact ⟨a ∘ finSumFinEquiv.symm,fun i ↦ ok _,fun _ _ ne ↦ dis (finSumFinEquiv.symm.injective.ne ne)⟩

private theorem Family.pack (h : Family G w A p S B d) :
    ∃ m, Pack G S A p m ∧ 2*m + B.ncard = (S ∩ A).ncard := by
  induction h with
  | empty => exact ⟨0,.empty,by simp⟩
  | @one T B d h =>
    cases h with
    | @loose x y a _ _ t hx ends =>
      have eq : T ∩ A = {x} := Set.Subset.antisymm (fun _ h ↦ ends _ h.1 h.2)
        (Set.singleton_subset_iff.mpr ⟨t.left,hx⟩)
      exact ⟨0,.empty,by simp [eq]⟩
    | @paired x y a _ _ t hx hy nz ends =>
      have eq : T ∩ A = {x,y} := Set.Subset.antisymm (fun _ h ↦ ends _ h.1 h.2)
        (Set.insert_subset ⟨t.left,hx⟩ (Set.singleton_subset_iff.mpr ⟨t.right,hy⟩))
      exact ⟨1,⟨fun _ ↦ T,fun _ ↦ ⟨Set.Subset.rfl,x,hx,y,hy,a,t.path,nz,ends⟩,
        fun _ _ ne ↦ (ne (Subsingleton.elim ..)).elim⟩,by simp [eq,Set.ncard_pair (t.distinct nz)]⟩
  | join h k off ih ik =>
    obtain ⟨i,f,left⟩ := ih
    obtain ⟨j,g,right⟩ := ik
    refine ⟨_,f.join g off,?_⟩
    rw [Set.ncard_union_eq (h.disjoint k off),Set.union_inter_distrib_right,
      Set.ncard_union_eq (off.mono Set.inter_subset_left Set.inter_subset_left)]
    omega

omit [Fintype Γ] in
private theorem Family.fill (G : Net Γ V) (A : Set V) (p : V → Γ) (S : Set V) (sub : S ⊆ A) :
    Family G 0 A p S ((fun x ↦ (x,p x)) '' S) 0 := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => rw [Set.image_empty]; exact .empty
  | @insert x S out _ ih =>
    have h := Set.insert_subset_iff.mp sub
    have f := (Family.one (Piece.trivial G 0 p h.1)).join (ih h.2)
      (Set.disjoint_singleton_left.mpr out)
    simpa using f

omit [Fintype Γ] in
private theorem Pack.family (h : Pack G D A p n) :
    ∃ S ⊆ D, Family G 0 A p S ∅ 0 ∧ (S ∩ A).ncard = 2*n := by
  obtain ⟨f,valid,dis⟩ := h
  suffices ∀ J : Finset (Fin n), ∃ S, (∀ x, x ∈ S ↔ ∃ i ∈ J, x ∈ f i) ∧
      Family G 0 A p S ∅ 0 ∧ (S ∩ A).ncard = 2*J.card by
    obtain ⟨S,eq,fam,num⟩ := this Finset.univ
    refine ⟨S,?_,fam,by simpa using num⟩
    intro x hx
    obtain ⟨i,_,hi⟩ := (eq x).mp hx
    exact (valid i).1 hi
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨∅,by simp,.empty,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨S,eq,fam,num⟩ := ih
    have off : Disjoint (f i) S := by
      refine Set.disjoint_left.mpr fun x hx hs ↦ ?_
      obtain ⟨j,hj,h⟩ := (eq _).mp hs
      exact Set.disjoint_left.mp (dis (show i ≠ j from fun e ↦ hi (e.symm ▸ hj))) hx h
    obtain ⟨_,x,hx,y,hy,a,t,nz,ends⟩ := valid i
    have two : f i ∩ A = {x,y} := Set.Subset.antisymm (fun _ h ↦ ends _ h.1 h.2)
      (Set.insert_subset ⟨t.left,hx⟩ (Set.singleton_subset_iff.mpr ⟨t.right,hy⟩))
    refine ⟨f i ∪ S,?_,?_,?_⟩
    · intro z
      simp only [Set.mem_union,eq,Finset.mem_insert]
      grind
    · simpa only [Set.union_empty,zero_add] using
        (Family.one (.paired t hx hy nz ends)).join fam off
    rw [Set.union_inter_distrib_right,
      Set.ncard_union_eq (off.mono Set.inter_subset_left Set.inter_subset_left),
      two,Set.ncard_pair (t.distinct nz),num,Finset.card_insert_of_notMem hi]
    omega

private theorem optimal (no : ¬ Pack G D A p (n+1))
    (poss : Possible G D A p B)
    (size : B.ncard + 2*n = A.ncard) : Best G D A p B := by
  refine ⟨poss,?_⟩
  rintro C ⟨S,sd,as',_,f⟩
  obtain ⟨m,pack,eq⟩ := f.pack
  rw [Set.inter_eq_self_of_subset_right as'] at eq
  have : ¬ n+1 ≤ m := fun le ↦ no (pack.mono sd le)
  omega

private theorem Family.complete (h : Family G w A p S B d) (sub : S ⊆ D) (ad : A ⊆ D)
    (no : ¬ Pack G D A p (n+1)) (size : (S ∩ A).ncard = 2*n + B.ncard) :
    Best G D A p (B ∪ (fun x ↦ (x,p x)) '' (A \ S)) := by
  let W := A \ S
  have dis : Disjoint S W := Set.disjoint_left.mpr fun _ h k ↦ k.2 h
  have fill := Family.fill G A p W Set.sdiff_subset
  obtain ⟨_,f⟩ := h.recost 0
  apply optimal no
  · exact (f.join fill dis).possible (Set.union_subset sub (Set.sdiff_subset.trans ad))
      (fun x hx ↦ or_iff_not_imp_left.mpr fun h ↦ ⟨hx,h⟩)
  rw [Set.ncard_union_eq (f.disjoint fill dis),Set.ncard_image_of_injective _
    (show Injective (fun x ↦ (x,p x)) from fun _ _ e ↦ congrArg Prod.fst e)]
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard A S
  rw [Set.inter_comm] at eq
  unfold W
  omega

omit [Fintype V] [Fintype Γ] in
private theorem Family.change (h : Family G w A p S B d) {A' : Set V} {q : V → Γ}
    (agree : ∀ u ∈ S, u ∈ A ↔ u ∈ A') (same : ∀ u ∈ S, p u = q u) :
    Family G w A' q S B d := by
  induction h with
  | empty => exact .empty
  | one h =>
    cases h with
    | loose t hx ends =>
      rw [same _ t.left]
      exact .one (.loose t ((agree _ t.left).mp hx)
        (fun u hu ha ↦ ends _ hu ((agree _ hu).mpr ha)))
    | paired t hx hy nz ends =>
      rw [same _ t.left,same _ t.right] at nz
      exact .one (.paired t ((agree _ t.left).mp hx) ((agree _ t.right).mp hy)
        nz (fun u hu ha ↦ ends _ hu ((agree _ hu).mpr ha)))
  | join _ _ dis ih ik =>
    exact .join (ih (fun u hu ↦ agree u (.inl hu)) (fun u hu ↦ same u (.inl hu)))
      (ik (fun u hu ↦ agree u (.inr hu)) (fun u hu ↦ same u (.inr hu))) dis

private theorem atRoot (ad : A ⊆ D) (no : ¬ Pack G D A p (n+1)) (hx : x ∈ A)
    (avoid : Pack G (D \ {x}) (A \ {x}) p n) : Live G D A p (x,p x) := by
  obtain ⟨S,sub,h,size⟩ := avoid.family
  have eq : S ∩ (A \ {x}) = S ∩ A := by
    ext u
    exact ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,(sub h.1).2⟩⟩
  rw [eq] at size
  have f : Family G 0 A p S ∅ 0 :=
    h.change (fun _ hu ↦ ⟨fun a ↦ a.1,fun a ↦ ⟨a,(sub hu).2⟩⟩) (fun _ _ ↦ rfl)
  exact ⟨_,f.complete (sub.trans Set.sdiff_subset) ad no (by simpa using size),
    .inr ⟨x,⟨hx,fun a ↦ (sub a).2 rfl⟩,rfl⟩⟩

private theorem newRoot (ad : A ⊆ D) (no : ¬ Pack G D A p (n+1)) (out : x ∉ A)
    (δ : Γ) (more : Pack G D (insert x A) (update p x δ) (n+1)) :
    ∃ a, Live G D A p (x,a) ∧ a ≠ δ := by
  obtain ⟨S,sub,f,num⟩ := more.family
  have hit : x ∈ S := by
    by_contra miss
    have h : Family G 0 A p S ∅ 0 :=
      f.change (fun u hu ↦ (Set.mem_insert_iff).trans
        (or_iff_right (show u ≠ x from fun e ↦ miss (e ▸ hu))))
        (fun u hu ↦ update_of_ne (show u ≠ x from fun e ↦ miss (e ▸ hu)) _ _)
    obtain ⟨k,hk,size⟩ := h.pack
    rw [show S ∩ insert x A = S ∩ A by grind] at num
    rw [Set.ncard_empty] at size
    exact no (hk.mono sub (by omega))
  have size : (S ∩ A).ncard = 2*n+1 := by
    rw [show S ∩ insert x A = insert x (S ∩ A) by grind,
      Set.ncard_insert_of_notMem (by simp [out])] at num
    omega
  obtain ⟨L,R,P,Q,i,j,g,h,hx,off,rfl,union,_⟩ := f.take hit
  obtain ⟨rfl,rfl⟩ : P = ∅ ∧ Q = ∅ := by simpa using union
  have offx := Set.disjoint_left.mp off hx
  have rest : Family G 0 A p R ∅ j :=
    h.change (fun u hu ↦ Set.mem_insert_iff.trans
      (or_iff_right (show u ≠ x from fun e ↦ offx (e ▸ hu))))
      (fun u hu ↦ update_of_ne (show u ≠ x from fun e ↦ offx (e ▸ hu)) _ _)
  have piece : ∃ a, Piece G 0 A p L {(x,a)} i ∧ a ≠ δ := by
    generalize eqP : (∅ : Set (V × Γ)) = I at g
    cases g with
    | loose => simp at eqP
    | @paired u v b _ _ t hu hv nz ends =>
      have diff := t.distinct nz
      rcases ends _ hx (.inl rfl) with rfl|rfl
      · rw [update_self,update_of_ne diff.symm] at nz
        refine ⟨_,.loose t.reverse ((Set.mem_insert_iff.mp hv).resolve_left diff.symm) ?_,?_⟩
        · exact fun z hz ha ↦ (ends z hz (.inr ha)).resolve_left (fun e ↦ out (e ▸ ha))
        intro eq
        apply nz
        rw [← eq]
        abel
      rw [update_self,update_of_ne diff] at nz
      exact ⟨_,.loose t ((Set.mem_insert_iff.mp hu).resolve_left diff)
        (fun z hz ha ↦ (ends z hz (.inr ha)).resolve_right (fun e ↦ out (e ▸ ha))),nz⟩
  obtain ⟨a,ha,ne⟩ := piece
  have fam := (Family.one ha).join rest off
  rw [Set.union_empty] at fam
  exact ⟨a,⟨_,fam.complete sub ad no (by simpa using size),.inl rfl⟩,ne⟩

/-- Claims 5.3–5.5. At a terminal the prescribed state is available. At any
other vertex a state different from a prescribed one is available. -/
private def Critical (G : Net Γ V) (D A : Set V) (p : V → Γ) :=
  (∀ x ∈ A, Live G D A p (x,p x)) ∧
  ∀ x ∈ D, x ∉ A → ∀ a, ∃ b, Live G D A p (x,b) ∧ b ≠ a

omit [Fintype V] [Fintype Γ] in
private theorem Critical.live (h : Critical G D A p) (hx : x ∈ D) :
    ∃ a, Live G D A p (x,a) := by
  by_cases ha : x ∈ A
  · exact ⟨_,h.1 _ ha⟩
  obtain ⟨a,ok,_⟩ := h.2 x hx ha 0
  exact ⟨a,ok⟩

private theorem Critical.step {e₁ e₂ : Γ} (h : Critical G D A p) (hx : x ∈ D) (hy : y ∈ D)
    (edge : G.adj x y b) (nz : x ∈ A → y ∈ A → p x + b ≠ p y)
    (hu : Live G D A p (x,e₁)) (_hv : Live G D A p (y,e₂)) :
    Parallel G D A p (x,e₁) (y,e₂) := by
  have ex : ∃ i j, Live G D A p (x,i) ∧ Live G D A p (y,j) ∧ i+b ≠ j := by
    by_cases ya : y ∈ A
    · by_cases xa : x ∈ A
      · exact ⟨_,_,h.1 _ xa,h.1 _ ya,nz xa ya⟩
      obtain ⟨i,live,ne⟩ := h.2 x hx xa (p y - b)
      exact ⟨_,_,live,h.1 _ ya,fun e ↦ ne (eq_sub_iff_add_eq.mpr e)⟩
    obtain ⟨j,live,ne⟩ := h.2 y hy ya (e₁+b)
    exact ⟨_,_,hu,live,ne.symm⟩
  obtain ⟨i,j,li,lj,diff⟩ := ex
  have edge' : Parallel G D A p (x,i) (y,j) := Parallel.edge edge diff
  exact ((Parallel.same (u := (x,e₁)) (v := (x,i)) rfl).trans edge' li).trans
    (Parallel.same (u := (y,j)) (v := (y,e₂)) rfl) lj

private theorem Critical.along (h : Critical G D A p) (t : Trip G w x y b S d)
    (sd : S ⊆ D) (ends : ∀ z ∈ S, z ∈ A → z = x ∨ z = y)
    (nz : x ∈ A → y ∈ A → p x + b ≠ p y)
    {i j : Γ} (hx : Live G D A p (x,i)) (hy : Live G D A p (y,j)) :
    Parallel G D A p (x,i) (y,j) := by
  induction t generalizing i with
  | nil => exact Parallel.same rfl
  | @step x u y a b S d edge away tail ih =>
    have us := tail.left
    have ud := sd (.inr us)
    have last (z) (hz : z ∈ S) (ha : z ∈ A) : z = y :=
      (ends z (.inr hz) ha).resolve_left (fun e ↦ away (e ▸ hz))
    obtain ⟨k,live⟩ := h.live ud
    have first : Parallel G D A p (x,i) (u,k) := by
      apply h.step (sd (.inl rfl)) ud edge _ hx live
      intro xa ua
      have eq := last u us ua
      have good := nz xa (eq ▸ ua)
      rwa [(tail.same eq).1,add_zero,← eq] at good
    by_cases ua : u ∈ A
    · exact first.trans (Parallel.same (last u us ua)) live
    refine first.trans (ih (Set.subset_insert _ _ |>.trans sd)
      (fun z hz ha ↦ .inr (last z hz ha)) ?_ live hy) live
    exact fun a ↦ (ua a).elim

omit [Fintype Γ] in
private theorem Trip.trim (t : Trip G w x y b S d) (hx : x ∈ A) (hy : y ∈ A)
    (nz : p x + b ≠ p y) : ∃ T ⊆ S, Good G S A p T := by
  induction S using WellFounded.induction
      (show WellFounded (fun U W : Set V ↦ U.ncard < W.ncard) from (measure Set.ncard).wf)
      generalizing x y b d with
  | h S ih =>
    by_cases simple : ∀ z ∈ S, z ∈ A → z = x ∨ z = y
    · exact ⟨S,Set.Subset.rfl,Set.Subset.rfl,x,hx,y,hy,b,t.path,nz,simple⟩
    push Not at simple
    obtain ⟨z,hz,ha,zx,zy⟩ := simple
    obtain ⟨a,c,L,R,l,r,f,g,un,meet,rfl,_⟩ := t.split hz
    have left : L ⊆ S := Set.subset_union_left.trans un.le
    have right : R ⊆ S := Set.subset_union_right.trans un.le
    have smaller {T} (s : T ⊆ S) (good : ∃ P ⊆ T, Good G T A p P) :
        ∃ P ⊆ S, Good G S A p P := by
      obtain ⟨P,sub,_,data⟩ := good
      exact ⟨P,sub.trans s,sub.trans s,data⟩
    by_cases eq : p x + a = p z
    · have lt : R ⊂ S := ⟨right,fun h ↦ zx (show x = z from
        meet.le ⟨f.left,h t.left⟩).symm⟩
      rw [← add_assoc,eq] at nz
      exact smaller right (ih R (Set.ncard_lt_ncard lt) g ha hy nz)
    have lt : L ⊂ S := ⟨left,fun h ↦ zy (show y = z from
      meet.le ⟨h t.right,g.right⟩).symm⟩
    exact smaller left (ih L (Set.ncard_lt_ncard lt) f hx ha eq)

private def Hit (G : Net Γ V) (D A : Set V) (p : V → Γ) (n : ℕ) : Prop :=
  ∃ X ⊆ D, X.ncard ≤ 2*n ∧ ∀ ⦃x y b S⦄, Trip G 0 x y b S 0 →
    S ⊆ D → Disjoint S X → x ∈ A → y ∈ A → p x + b = p y

private theorem Critical.hit (crit : Critical G D A p) (ad : A ⊆ D)
    (no : ¬ Pack G D A p (n+1)) (havePack : Pack G D A p n) : Hit G D A p n := by
  obtain ⟨S,sd,f,size⟩ := havePack.family
  have best := f.complete sd ad no (by simpa using size)
  refine ⟨S ∩ A,Set.inter_subset_left.trans sd,size.le,?_⟩
  intro x y a R t rd off hx hy
  by_contra nz
  obtain ⟨T,tr,_,u,hu,v,hv,b,h,bad,ends⟩ := t.trim hx hy nz
  have single := crit.along h (tr.trans rd) ends (fun _ _ ↦ bad) (crit.1 _ hu) (crit.1 _ hv)
  have pair := single _ best (.inr ⟨u,⟨hu,fun i ↦ Set.disjoint_left.mp off (tr h.left)
    ⟨i,hu⟩⟩,rfl⟩) (.inr ⟨v,⟨hv,fun i ↦ Set.disjoint_left.mp off (tr h.right) ⟨i,hv⟩⟩,rfl⟩)
  exact h.distinct bad (congrArg Prod.fst pair)

/-- Theorem 2.5. Either there are n+1 disjoint nonzero paths or at most 2n
vertices suffice to meet every such path. -/
private theorem packing (n : ℕ) (ad : A ⊆ D) (no : ¬ Pack G D A p (n+1)) :
    Hit G D A p n := by
  classical
  suffices ∀ t : ℕ, ∀ {n : ℕ} {D A : Set V} {p : V → Γ},
      n + (D \ A).ncard ≤ t → A ⊆ D → ¬ Pack G D A p (n+1) → Hit G D A p n from
    this _ le_rfl ad no
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro n D A p size ad no
    by_cases yes : Pack G D A p n
    case neg =>
      cases n with
      | zero => exact (yes Pack.empty).elim
      | succ n =>
        obtain ⟨X,xd,bound,ok⟩ := ih (n+(D \ A).ncard) (by omega) le_rfl ad yes
        exact ⟨X,xd,by omega,ok⟩
    by_cases avoid : ∀ x ∈ A, Pack G (D \ {x}) (A \ {x}) p n
    case neg =>
      push Not at avoid
      obtain ⟨x,hx,bad⟩ := avoid
      cases n with
      | zero => exact (bad Pack.empty).elim
      | succ n =>
        have eq : (D \ {x}) \ (A \ {x}) = D \ A := by grind
        obtain ⟨X,xd,bound,ok⟩ := ih (n+(D \ A).ncard) (by omega) (by rw [eq])
          (Set.sdiff_subset_sdiff ad (Set.Subset.refl {x})) bad
        refine ⟨insert x X,Set.insert_subset (ad hx) (xd.trans Set.sdiff_subset),
          (Set.ncard_insert_le _ _).trans (by omega),?_⟩
        intro y z b S trip sd off hy hz
        have miss : S ⊆ D \ {x} := fun u hu ↦ ⟨sd hu,fun e ↦
          Set.disjoint_left.mp off hu (.inl e)⟩
        exact ok trip miss (off.mono_right (Set.subset_insert _ _))
          ⟨hy,(miss trip.left).2⟩ ⟨hz,(miss trip.right).2⟩
    by_cases more : ∀ x ∈ D, x ∉ A → ∀ a, Pack G D (insert x A) (update p x a) (n+1)
    · exact Critical.hit ⟨fun _ h ↦ atRoot ad no h (avoid _ h),
        fun x hx out a ↦ newRoot ad no out a (more x hx out a)⟩ ad no yes
    push Not at more
    obtain ⟨x,hx,out,a,bad⟩ := more
    have smaller : D \ insert x A ⊂ D \ A :=
      ⟨fun _ h ↦ ⟨h.1,fun ha ↦ h.2 (.inr ha)⟩,fun h ↦ (h ⟨hx,out⟩).2 (.inl rfl)⟩
    have lt := Set.ncard_lt_ncard smaller
    obtain ⟨X,xd,bound,ok⟩ := ih (n+(D \ insert x A).ncard) (by omega) le_rfl
      (Set.insert_subset hx ad) bad
    refine ⟨X,xd,bound,?_⟩
    intro u v b S trip sd off hu hv
    have eq := ok trip sd off (.inr hu) (.inr hv)
    rwa [update_of_ne (show u ≠ x from fun e ↦ out (e ▸ hu)),
      update_of_ne (show v ≠ x from fun e ↦ out (e ▸ hv))] at eq

omit [Fintype V] [Fintype Γ] in
section

private def Net.bare (G : Net Γ V) : Signed.Net V where
  adj x y _ := ∃ b, G.adj x y b
  symm := by rintro _ _ _ ⟨_,h⟩; exact ⟨_,G.symm h⟩
  ne := by rintro _ _ _ ⟨_,h⟩; exact G.ne h

private def Net.fixed (G : Net Γ V) (p : V → Γ) : Signed.Net V where
  adj x y _ := G.adj x y (p y - p x)
  symm := by
    intro x y _ h
    simpa only [neg_sub] using G.symm h
  ne := fun _ _ _ h ↦ G.ne h

private theorem liftBare {a : 𝔽₂} (h : Signed.Path G.bare x y a S) :
    ∃ b, Trip G 0 x y b S 0 := by
  unfold Signed.Path at h
  generalize eq : (0 : ℕ) = k at h
  clear eq
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | step e away _ ih =>
    obtain ⟨_,t⟩ := ih
    obtain ⟨b,h⟩ := e
    exact ⟨_,.step h away t⟩

private theorem liftFixed {a : 𝔽₂} (h : Signed.Path (G.fixed p) x y a S) :
    Trip G 0 x y (p y - p x) S 0 := by
  unfold Signed.Path at h
  generalize eq : (0 : ℕ) = k at h
  clear eq
  induction h with
  | nil => rw [sub_self]; exact .nil _
  | @step x u y a b S d e away _ ih =>
    rw [show p y - p x = (p u - p x) + (p y - p u) by abel]
    exact .step e away ih

private theorem keepFixed {a : 𝔽₂} {q : V → Γ} (h : Signed.Path (G.fixed p) x y a S)
    (same : Set.EqOn q p S) : Signed.Path (G.fixed q) x y a S := by
  apply h.transfer
  intro v hv z hz c edge
  change G.adj _ _ (q z - q v)
  rw [same hv,same hz]
  exact edge

private theorem Trip.color (h : Trip G w x y b S d) (p : V → Γ) :
    ∃ q : V → Γ, (∀ v ∉ S, q v = p v) ∧ q y = p y ∧ q x + b = q y ∧
      Signed.Path (G.fixed q) x y 0 S := by
  induction h with
  | nil => exact ⟨p,fun _ _ ↦ rfl,rfl,add_zero _,Signed.Path.nil _⟩
  | @step x u y a b S d adj away tail ih =>
    obtain ⟨q,out,last,eq,path⟩ := ih
    let r := update q x (q u - a)
    have same : Set.EqOn r q S :=
      fun v hv ↦ update_of_ne (fun e : v = x ↦ away (e ▸ hv)) _ _
    have first : r x = q u - a := update_self ..
    have edge : (G.fixed r).adj x u 0 := by
      change G.adj x u (r u - r x)
      rw [same tail.left,first,sub_sub_cancel]
      exact adj
    refine ⟨r,?_,(same tail.right).trans last,?_,?_⟩
    · intro v hv
      exact (update_of_ne (fun e : v = x ↦ hv (.inl e)) _ _).trans
        (out v (fun h ↦ hv (.inr h)))
    · rw [same tail.right,first,← add_assoc,sub_add_cancel,eq]
    simpa only [zero_add] using Signed.Path.step edge away (keepFixed path same)

end

private def Quiet (G : Net Γ V) (D T : Set V) : Prop :=
  ∀ ⦃x y b S⦄, Trip G 0 x y b S 0 → S ⊆ D → x ∈ T → y ∈ T → b = 0

private def Colored (G : Net Γ V) (T L : Set V) (p : V → Γ) : Prop :=
  T ⊆ L ∧ (∀ t ∈ T, p t = 0) ∧ Signed.Anchored (G.fixed p) T L

omit [Fintype V] [Fintype Γ] in
private theorem readEar {L : Set V} (quiet : Quiet G D T) (ld : L ⊆ D)
    (col : Colored G T L p) (trip : Trip G 0 x y b S 0)
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) (outer : S ∩ L ⊆ {x,y})
    (sd : S ⊆ D) : p x + b = p y := by
  obtain ⟨_,zero,fan⟩ := col
  obtain ⟨u,v,a,c,P,Q,hu,hv,left,right,pl,ql,dis⟩ := fan x hx y hy ne
  have first : P ∩ S ⊆ {x} := by
    rintro i ⟨h,s⟩
    rcases outer ⟨s,pl h⟩ with m|m
    · exact m
    exact False.elim (Set.disjoint_left.mp dis h
      ((show i = y from m).symm ▸ right.left))
  have last : (P ∪ S) ∩ Q ⊆ {y} := by
    rintro i ⟨h|s,r⟩
    · exact False.elim (Set.disjoint_left.mp dis h r)
    rcases outer ⟨s,ql r⟩ with m|m
    · subst i
      exact False.elim (Set.disjoint_left.mp dis left.left r)
    exact m
  have all := (((liftFixed left).reverse.merge trip first).merge (liftFixed right) last)
  have sum := quiet all (Set.union_subset (Set.union_subset (pl.trans ld) sd) (ql.trans ld)) hu hv
  rwa [zero u hu,zero v hv,neg_sub,sub_zero,zero_sub,← sub_eq_add_neg,sub_eq_zero] at sum

omit [Fintype Γ] in
private theorem balancedPart (td : T ⊆ D) (quiet : Quiet G D T) :
    ∃ L ⊆ D, T ⊆ L ∧ Signed.Closed G.bare D L ∧
      ∃ p : V → Γ, (∀ t ∈ T, p t = 0) ∧
        ∀ ⦃x y b⦄, x ∈ L → y ∈ L → G.adj x y b → p x + b = p y := by
  let good := {L : Set V | L ⊆ D ∧ ∃ p, Colored G T L p}
  have init : T ∈ good := by
    refine ⟨td,0,Set.Subset.rfl,fun _ _ ↦ rfl,?_⟩
    intro x hx y hy ne
    exact ⟨x,y,0,0,{x},{y},hx,hy,Signed.Path.nil _,Signed.Path.nil _,
      Set.singleton_subset_iff.mpr hx,Set.singleton_subset_iff.mpr hy,Set.disjoint_singleton.mpr ne⟩
  obtain ⟨L,⟨ld,p,col⟩,big⟩ := Set.exists_max_image good Set.ncard good.toFinite ⟨T,init⟩
  refine ⟨L,ld,col.1,(Signed.earCriterion _ _ _).mpr ?_,p,col.2.1,?_⟩
  · rintro x y a S ⟨h,hx,hy,ne,outer⟩ sd
    obtain ⟨b,trip⟩ := liftBare h
    have eq := readEar quiet ld col trip hx hy ne outer sd
    obtain ⟨q,out,last,first,path⟩ := trip.color p
    have agree : Set.EqOn q p L := by
      intro v hv
      by_cases inside : v ∈ S
      · rcases outer ⟨inside,hv⟩ with e|e
        · subst v
          exact add_right_cancel (first.trans (last.trans eq.symm))
        exact (show v = y from e).symm ▸ last
      exact out v inside
    have fan : Signed.Anchored (G.fixed q) T L := by
      intro i hi j hj diff
      obtain ⟨u,v,a,b,P,Q,hu,hv,f,g,pl,ql,dis⟩ := col.2.2 i hi j hj diff
      exact ⟨u,v,a,b,P,Q,hu,hv,keepFixed f (agree.mono pl),keepFixed g (agree.mono ql),pl,ql,dis⟩
    have ext : L ∪ S ∈ good := by
      refine ⟨Set.union_subset ld sd,q,col.1.trans Set.subset_union_left,
        fun t ht ↦ (agree (col.1 ht)).trans (col.2.1 t ht),?_⟩
      exact Signed.earExtension _ _ _ fan x y 0 S ⟨path,hx,hy,ne,outer⟩
    exact Set.union_subset_iff.mp
      (Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ ext)).ge |>.2
  intro x y b hx hy edge
  exact readEar quiet ld col (Trip.edge 0 edge) hx hy (G.ne edge) Set.inter_subset_left
    (Set.insert_subset (ld hx) (Set.singleton_subset_iff.mpr (ld hy)))

/-- Corollary 2.6 applied after passing to the quotient by the specified
subgroup, with the balanced closure from Lemma 2.7. -/
private theorem alternative (G : Net Γ V) (A : Set V) (k : ℕ) :
    Pack G Set.univ A 0 k ∨ ∃ X : Set V, X.ncard < 2*k ∧ ∃ L ⊆ Xᶜ,
      A ∩ Xᶜ ⊆ L ∧ Signed.Closed G.bare Xᶜ L ∧
      ∃ p : V → Γ, (∀ t ∈ A ∩ Xᶜ, p t = 0) ∧
        ∀ ⦃x y b⦄, x ∈ L → y ∈ L → G.adj x y b → p x + b = p y := by
  cases k with
  | zero => exact .inl Pack.empty
  | succ k =>
    by_cases pack : Pack G Set.univ A 0 (k+1)
    · exact .inl pack
    obtain ⟨X,_,small,hit⟩ := packing k (Set.subset_univ _) pack
    refine .inr ⟨X,by omega,balancedPart Set.inter_subset_right ?_⟩
    intro x y b S trip sd hx hy
    simpa using hit trip (Set.subset_univ _) (Set.disjoint_left.mpr fun _ h ↦ sd h) hx.1 hy.1

omit [Fintype V] [Fintype Γ] in
section

private theorem Trip.bare (t : Trip G w x y b S d) : Signed.Path G.bare x y 0 S := by
  induction t with
  | nil => exact Signed.Path.nil _
  | step e away _ ih =>
    simpa only [zero_add] using Signed.Path.step (show G.bare.adj _ _ 0 from ⟨_,e⟩) away ih

private theorem Trip.value (t : Trip G w x y b S d) (sd : S ⊆ D)
    (bal : ∀ ⦃u v a⦄, u ∈ D → v ∈ D → G.adj u v a → p u + a = p v) :
    p x + b = p y := by
  induction t with
  | nil => rw [add_zero]
  | step e _ tail ih =>
    rw [← add_assoc,bal (sd (.inl rfl)) (sd (.inr tail.left)) e]
    exact ih (fun _ h ↦ sd (.inr h))

private theorem contains {J : Signed.Net V} {L : Set V} (closed : Signed.Closed J A L)
    (da : D ⊆ A) (conn : Signed.Connected J D)
    (puncture : ∀ u ∈ D, Signed.Connected J (D \ {u}))
    (hx : x ∈ D ∩ L) (hy : y ∈ D ∩ L) (ne : x ≠ y) : D ⊆ L := by
  intro z hz
  obtain ⟨a,S,sd,path⟩ := conn x hx.1 z hz
  apply follow path sd hx.2
  intro u v b hu hv e hit
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ D ∩ L, t ≠ u := by
    by_cases eq : x = u
    · exact ⟨y,hy,eq ▸ ne.symm⟩
    exact ⟨x,hx,eq⟩
  obtain ⟨c,T,td,p⟩ := puncture u hu v ⟨hv,(J.ne e).symm⟩ t ⟨ht.1,ht'⟩
  have q := Signed.Path.step e (fun m ↦ (td m).2 rfl) p
  exact closed u hit t ht.2 _ _ q (Set.insert_subset (da hu)
    (td.trans (Set.sdiff_subset.trans da))) (.inr p.left)

end

omit [Fintype V] [Fintype Γ] in
section

variable {I : Type} {J : Signed.Net V} {Q : I → Set V} {r₀ : I → V}

private def crossing (Q : I → Set V) : Cost Γ V where
  fee x y _ := Signed.ClearBranches.toll Q x y
  symm x y _ := Signed.ClearBranches.symmetric Q y x

private theorem cleanTrip {a : 𝔽₂} (t : Signed.Trip J (Signed.ClearBranches.toll Q) x y a S d)
    (clean : ∀ ⦃x y c⦄, J.adj x y c → G.adj x y 0) :
    Trip G (crossing Q) x y 0 S d := by
  induction t with
  | nil => exact .nil _
  | step e out _ ih =>
    simpa only [zero_add,crossing] using Trip.step (clean e) out ih

private theorem doesCross {i j : I} (apart : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (ne : i ≠ j) (t : Trip G (crossing Q) x y b S d) (hx : x ∈ Q i) (hy : y ∈ Q j) :
    0 < d := by
  induction t with
  | nil => exact (Set.disjoint_left.mp (apart ne) hx hy).elim
  | @step x u y a b S d e away tail ih =>
    by_cases h : u ∈ Q i
    · exact Nat.add_pos_right _ (ih h hy)
    have diff : ¬ ∃ k, x ∈ Q k ∧ u ∈ Q k := by
      rintro ⟨k,hx',hu⟩
      by_cases eq : i = k
      · exact h (eq.symm ▸ hu)
      exact Set.disjoint_left.mp (apart eq) hx hx'
    simp [crossing,Signed.ClearBranches.toll,diff]

private structure Member (G : Net Γ V) (Q : I → Set V) (r : I → V) where
  a : I
  b : I
  vertices : Set V
  gain : Γ
  cost : ℕ
  path : Trip G (crossing Q) (r a) (r b) gain vertices cost
  nz : gain ≠ 0

private def Separate (P : Fin n → Member G Q r₀) :=
  Pairwise (fun i j ↦ Disjoint (P i).vertices (P j).vertices)

private theorem Separate.update {P : Fin n → Member G Q r₀} (h : Separate P)
    (i : Fin n) (m : Member G Q r₀)
    (clear : ∀ j, i ≠ j → Disjoint m.vertices (P j).vertices) :
    Separate (Function.update P i m) := by
  intro u v ne
  by_cases ui : u = i
  · subst u
    rw [Function.update_self, Function.update_of_ne ne.symm]
    exact clear v ne
  by_cases vi : v = i
  · subst v
    rw [Function.update_self, Function.update_of_ne ui]
    exact (clear u (Ne.symm ui)).symm
  rw [Function.update_of_ne ui, Function.update_of_ne vi]
  exact h ne

private theorem shorten (root : Signed.Rooted J Q r₀)
    (m : Member G Q r₀) {j : I} (na : m.a ≠ j) (nb : m.b ≠ j)
    (hit : z ∈ m.vertices) (hz : z ∈ Q j)
    (path : Trip G (crossing Q) (r₀ j) z 0 A 0) (meet : A ∩ m.vertices ⊆ {z}) :
    ∃ m' : Member G Q r₀, m'.cost < m.cost ∧ m'.vertices ⊆ A ∪ m.vertices := by
  obtain ⟨a,b,L,R,l,t,f,g,un,_,total,price⟩ := m.path.split hit
  have posL := doesCross root.apart na f (root.root _) hz
  have posR := doesCross root.apart nb.symm g hz (root.root _)
  have ls : L ⊆ m.vertices := Set.subset_union_left.trans un.subset
  have rs : R ⊆ m.vertices := Set.subset_union_right.trans un.subset
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun h ↦ m.nz (by rw [← total,h,ha,zero_add])
    have path' := path.merge g (fun _ h ↦ meet ⟨h.1,rs h.2⟩)
    rw [zero_add,zero_add] at path'
    exact ⟨⟨j,m.b,_,_,_,path',hb⟩,show t < m.cost by omega,Set.union_subset_union_right _ rs⟩
  have path' := path.merge f.reverse (fun _ h ↦ meet ⟨h.1,ls h.2⟩)
  rw [zero_add,zero_add] at path'
  exact ⟨⟨j,m.a,_,_,_,path',neg_ne_zero.mpr ha⟩,show l < m.cost by omega,
    Set.union_subset_union_right _ ls⟩

private theorem improve (root : Signed.Rooted J Q r₀)
    (clean : ∀ ⦃x y c⦄, J.adj x y c → G.adj x y 0)
    {P : Fin n → Member G Q r₀} (h : Separate P) {j : I}
    (na : ∀ i, (P i).a ≠ j) (nb : ∀ i, (P i).b ≠ j)
    (hx : x ∈ Q j) (used : x ∈ ⋃ i, (P i).vertices) :
    ∃ W : Fin n → Member G Q r₀, Separate W ∧ (∑ i, (W i).cost) < ∑ i, (P i).cost := by
  obtain ⟨_,_,sub,t⟩ := root.tree j _ (root.root _) _ hx
  obtain ⟨z,hz,U,su,path,meet⟩ := Signed.ClearBranches.first t sub used
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨m,cheap,inside⟩ := shorten root (P i) (na i) (nb i) hi
    (sub (su path.right)) (cleanTrip path clean) (fun _ h ↦ meet ⟨h.1,Set.mem_iUnion.mpr ⟨i,h.2⟩⟩)
  refine ⟨Function.update P i m, h.update i m ?_, ?_⟩
  · intro u ne
    have sep := Set.disjoint_left.mp (h ne)
    refine Set.disjoint_left.mpr ?_
    intro v hv hu
    rcases inside hv with mem | mem
    · have eq : v = z := meet ⟨mem,Set.mem_iUnion.mpr ⟨u,hu⟩⟩
      exact sep hi (eq ▸ hu)
    · exact sep mem hu
  · refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by simpa using cheap⟩
    intro u _
    by_cases eq : u = i
    · subst u
      simpa using cheap.le
    rw [Function.update_of_ne eq]

/-- Claim 3.2.5. Minimize the number of crossings between the paired branches. -/
private theorem clearBranches [Fintype I] (root : Signed.Rooted J Q r₀)
    (clean : ∀ ⦃x y c⦄, J.adj x y c → G.adj x y 0)
    (pack : Pack G Set.univ (Set.range r₀) 0 n) :
    ∃ (P : Fin n → Member G Q r₀) (F : Set I), Separate P ∧
      Fintype.card I ≤ F.ncard + 2*n ∧ ∀ i, ∀ j ∈ F, Disjoint (P i).vertices (Q j) := by
  let feasible (k : ℕ) := ∃ P : Fin n → Member G Q r₀, Separate P ∧ (∑ i, (P i).cost) = k
  have someCost : ∃ k, feasible k := by
    obtain ⟨f,good,sep⟩ := pack
    have each (i : Fin n) : ∃ m : Member G Q r₀, m.vertices = f i := by
      obtain ⟨_,_,⟨a,rfl⟩,_,⟨b,rfl⟩,u,t,nz,_⟩ := good i
      obtain ⟨_,q⟩ := t.recost (crossing Q)
      exact ⟨⟨a,b,_,_,_,q,by simpa using nz⟩,rfl⟩
    choose P eq using each
    refine ⟨_,P,?_,rfl⟩
    intro i j ne
    rw [eq i,eq j]
    exact sep ne
  obtain ⟨P,h,least⟩ := Nat.find_spec someCost
  let W := Set.range (fun i ↦ (P i).a) ∪ Set.range (fun i ↦ (P i).b)
  refine ⟨P,Wᶜ,h,?_,?_⟩
  · have small (f : Fin n → I) : (Set.range f).ncard ≤ n := by
      rw [← Set.image_univ]
      simpa using Set.ncard_image_le (s := Set.univ) (f := f)
    have le : W.ncard ≤ n + n :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add (small _) (small _))
    have card := Set.ncard_add_ncard_compl W
    rw [Nat.card_eq_fintype_card] at card
    omega
  · intro i j free
    apply Set.disjoint_left.mpr
    intro x hx hj
    obtain ⟨W,hw,lt⟩ := improve root clean h
      (fun u eq ↦ free (.inl ⟨u,eq⟩)) (fun u eq ↦ free (.inr ⟨u,eq⟩))
      hj (Set.mem_iUnion.mpr ⟨i,hx⟩)
    rw [least] at lt
    exact Nat.find_min someCost lt ⟨W,hw,rfl⟩

private def Net.image (G : Net Γ V) (π : V → V) : Net Γ V where
  adj x y b := x ≠ y ∧ ∃ u v, π u = x ∧ π v = y ∧ G.adj u v b
  symm := by rintro x y b ⟨ne,u,v,h,g,e⟩; exact ⟨ne.symm,v,u,g,h,G.symm e⟩
  ne := fun _ _ _ h ↦ h.1

private theorem Trip.image {π : V → V} (h : Trip G w x y b S d)
    (off : ∀ v ∈ S, π v = v) : Trip (G.image π) w x y b S d := by
  induction h with
  | nil => exact .nil _
  | @step x u y a b S d e away t ih =>
    exact .step ⟨G.ne e,x,u,off _ (.inl rfl),off _ (.inr t.left),e⟩ away
      (ih fun _ h ↦ off _ (.inr h))

private theorem zeroPath {a : 𝔽₂} (h : Signed.Path J x y a S)
    (clean : ∀ ⦃x y c⦄, J.adj x y c → G.adj x y 0) : Trip G 0 x y 0 S 0 := by
  unfold Signed.Path at h
  generalize eq : (0 : ℕ) = k at h
  clear eq
  induction h with
  | nil => exact .nil _
  | step e out _ ih =>
    have step := Trip.step (clean e) out ih
    rw [zero_add] at step
    exact step

end

variable {I : Type} {J : Signed.Net V} {Q : I → Set V} {r₀ : I → V}

omit [Fintype Γ] in
private theorem intact (root : Signed.Rooted J Q r₀) {P : Fin (4*n) → Member G Q r₀}
    (apart : Separate P) (H : Set V) (few : H.ncard < 2*n) :
    ∃ i, Disjoint (P i).vertices H ∧ Disjoint (Q (P i).a) H ∧ Disjoint (Q (P i).b) H := by
  let W (i) := Q (P i).a ∪ Q (P i).b
  let f (i) := (P i).vertices
  have separate : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
    intro i j ne
    have dis (u v) (hu : r₀ u ∈ f i) (hv : r₀ v ∈ f j) : Disjoint (Q u) (Q v) :=
      root.apart fun eq ↦ Set.disjoint_left.mp (apart ne) hu (eq.symm ▸ hv)
    have left := dis _ _ (P i).path.left (P j).path.left
    have right := dis _ _ (P i).path.right (P j).path.right
    exact Disjoint.sup_left (Disjoint.sup_right left (dis _ _ (P i).path.left (P j).path.right))
      (Disjoint.sup_right (dis _ _ (P i).path.right (P j).path.left) right)
  have good : ∃ i, Disjoint (f i) H ∧ Disjoint (W i) H := by
    by_contra none
    have cover : (Set.univ : Set (Fin (4*n))) ⊆
        {i | ¬ Disjoint (f i) H} ∪ {i | ¬ Disjoint (W i) H} := by
      intro i _
      by_cases clean : Disjoint (f i) H
      · exact .inr fun clear ↦ none ⟨i,clean,clear⟩
      exact .inl clean
    have bound := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Signed.touched f apart H) (Signed.touched W separate H)))
    rw [Set.ncard_univ,Nat.card_fin] at bound
    omega
  obtain ⟨i,clean,clear⟩ := good
  exact ⟨i,clean,clear.mono_left Set.subset_union_left,clear.mono_left Set.subset_union_right⟩

/-- Claim 3.2.6. Contracting the unused branches still leaves n disjoint
nonzero paths between the contracted terminals. -/
private theorem secondPack (root : Signed.Rooted J Q r₀)
    (clean : ∀ ⦃x y c⦄, J.adj x y c → G.adj x y 0)
    {P : Fin (4*n) → Member G Q r₀} {F : Set I} {π : V → V}
    (snap : Signed.Snap Q r₀ F π) (apart : Separate P) (many : 8*n ≤ F.ncard)
    (avoid : ∀ i, ∀ j ∈ F, Disjoint (P i).vertices (Q j)) :
    Pack (G.image π) Set.univ (r₀ '' F) 0 n := by
  let T := r₀ '' F
  rcases alternative (G.image π) T n with done | ⟨H,small,L,_,sub,closed,p,zero,bal⟩
  · exact done
  have size : 1 < (T ∩ Hᶜ).ncard := by
    have eq : T.ncard = F.ncard := Set.ncard_image_of_injective F root.inj
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T H
    have cost := Set.ncard_le_ncard (show T ∩ H ⊆ H from Set.inter_subset_right)
    change 1 < (T \ H).ncard
    omega
  obtain ⟨Z,inc,num⟩ := Set.exists_subset_card_eq (show 2 ≤ (T ∩ Hᶜ).ncard from size)
  obtain ⟨a,b,diff,rfl⟩ := Set.ncard_eq_two.mp num
  have atA := inc (Set.mem_insert a {b})
  have atB := inc (Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨j,hj,rfl⟩ := atA.1
  obtain ⟨l,hl,rfl⟩ := atB.1
  have ne : j ≠ l := fun eq ↦ diff (congrArg r₀ eq)
  obtain ⟨i,free,dx,dy⟩ := intact root apart H small
  have off : (P i).vertices ⊆ Signed.beyond Q F :=
    fun _ m t ht ↦ Set.disjoint_left.mp (avoid i t ht) m
  have clean' : ∀ ⦃x y c⦄, (J.image π).adj x y c → (G.image π).adj x y 0 := by
    rintro x y c ⟨ne,u,v,r,s,e⟩
    exact ⟨ne,u,v,r,s,clean e⟩
  have good (t : I) (mt : r₀ t ∈ (P i).vertices) (dis : Disjoint (Q t) H) :
      r₀ t ∈ L ∧ p (r₀ t) = 0 := by
    have out : t ∉ F := fun f ↦ off mt t f (root.root t)
    obtain ⟨S,sd,hit,_,path⟩ := root.through snap out hj hl ne
    have trip := zeroPath path clean'
    have all := closed _ (sub atA) _ (sub atB) _ _ trip.bare
      (Set.insert_subset atA.2 (Set.insert_subset atB.2
        (fun _ h ↦ Set.disjoint_left.mp dis (sd h))))
    have mem : r₀ t ∈ insert (r₀ j) (insert (r₀ l) S) := .inr (.inr hit)
    refine ⟨all mem,?_⟩
    obtain ⟨a,c,U,W,part,_,un,_⟩ := path.split mem
    have ul := (Set.subset_union_left.trans un.le).trans all
    exact follow part ul (zero _ atA) (L := {x | p x = 0}) (fun x y c hx hy e h ↦ by
      have eq := bal hx hy (clean' e)
      change p x = 0 at h
      change p y = 0
      rwa [← eq,add_zero])
  obtain ⟨xb,x0⟩ := good _ (P i).path.left dx
  obtain ⟨yb,y0⟩ := good _ (P i).path.right dy
  have trip := (P i).path.image (π := π) (fun x h ↦ snap.2 x (off h))
  have val := trip.value (closed _ xb _ yb _ _ trip.bare (fun _ m ↦ Set.disjoint_left.mp free m)) bal
  rw [x0,y0,zero_add] at val
  exact ((P i).nz val).elim

end geelenGerards_aux_Paths

section

variable {G U E : Type} [AddCommGroup G] (H : GainGraph G U E)

private theorem geelenGerards_aux_zero (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ) :
    ∃ l : ℕ, ∀ (U E : Type) [Fintype U] (H : GainGraph G U E),
      Nonempty (CliqueModel (H.graph Set.univ) l) → ∃ R, H.LabeledMinor ⊥ n R := by
  obtain ⟨l,rectangle⟩ := geelenGerards_aux_rectangles G n
  refine ⟨l, ?_⟩
  rintro U E _ H ⟨M⟩
  obtain ⟨φ,conn⟩ := geelenGerards_aux_shift H M
  obtain ⟨a,A,B,e,rect⟩ := rectangle H M φ
  obtain ⟨R,h,_⟩ := geelenGerards_aux_join H M φ conn a A B e rect
  exact ⟨R,h⟩

omit [AddCommGroup G] in
private theorem geelenGerards_aux_union [Fintype U] {J J' : Set U} {u v : U}
    (h : TwoConnected (H.graph Set.univ) J)
    (h' : TwoConnected (H.graph Set.univ) J')
    (hu : u ∈ J ∩ J') (hv : v ∈ J ∩ J') (ne : u ≠ v) :
    TwoConnected (H.graph Set.univ) (J ∪ J') := by
  refine ⟨h.1.trans (Set.ncard_le_ncard Set.subset_union_left),
    SimpleGraph.induce_union_connected h.2.1.preconnected h'.2.1.preconnected ⟨u,hu⟩,?_⟩
  intro a _
  have puncture (S : Set U) (ok : TwoConnected (H.graph Set.univ) S) :
      ((H.graph Set.univ).induce (S \ {a})).Connected := by
    by_cases ha : a ∈ S
    · exact ok.2.2 a ha
    rw [show S \ {a} = S by ext u; simp only [Set.mem_sdiff,Set.mem_singleton_iff]; grind]
    exact ok.2.1
  rw [Set.union_sdiff_distrib]
  apply SimpleGraph.induce_union_connected (puncture J h).preconnected (puncture J' h').preconnected
  by_cases eq : u = a
  · subst a
    exact ⟨v,⟨hv.1,ne.symm⟩,hv.2,ne.symm⟩
  exact ⟨u,⟨hu.1,eq⟩,hu.2,eq⟩

private theorem geelenGerards_aux_unique [Fintype U] [Fintype E] {R : Set E} {X J J' : Set U}
    {G' : AddSubgroup G} {l : ℕ} (rep : H.LabeledMinor G' l R)
    (h : H.Majority R X J) (h' : H.Majority R X J') : J' = J := by
  let A (S : Set U) := {e | e ∈ R ∧ H.tail e ∈ S ∧ H.head e ∈ S}
  have common : (A J ∩ A J').Nonempty := by
    by_contra none
    have dis : Disjoint (A J) (A J') := Set.disjoint_left.mpr fun a ha ha' ↦ none ⟨a,ha,ha'⟩
    have size := Set.ncard_le_ncard (show A J ∪ A J' ⊆ R from
      Set.union_subset (fun _ he ↦ he.1) (fun _ he ↦ he.1))
    rw [Set.ncard_union_eq dis] at size
    have l : R.ncard < 2 * (A J).ncard := h.2
    have r : R.ncard < 2 * (A J').ncard := h'.2
    omega
  obtain ⟨e,⟨he,t,z⟩,_,t',z'⟩ := common
  have ne : H.tail e ≠ H.head e := by
    obtain ⟨_,C,f,apart,_,m⟩ := rep
    obtain ⟨a,eq⟩ := f.surjective ⟨e,he⟩
    obtain ⟨p,q,_⟩ := m a
    rw [eq] at p q
    intro same
    exact Set.disjoint_left.mp (apart a.1.property) (same ▸ p) q
  have ok := geelenGerards_aux_union H h.1.2.1 h'.1.2.1
    (show H.tail e ∈ J ∩ J' from ⟨t,t'⟩) ⟨z,z'⟩ ne
  have out := Disjoint.union_left h.1.1 h'.1.1
  exact (h'.1.2.2 _ Set.subset_union_right out ok).symm.trans
    (h.1.2.2 _ Set.subset_union_left out ok)

private theorem geelenGerards_aux_adjoin [Fintype G] (A : AddSubgroup G) (a : G) (ha : a ∉ A) :
    ∃ B : AddSubgroup G, A < B ∧
      ∀ b ∈ B, ∃ c ∈ A, ∃ k : Fin (Fintype.card G), b = c + k.val • a := by
  let B : AddSubgroup G := {
    carrier := {b | ∃ c ∈ A, ∃ k : ℕ, b = c + k • a}
    zero_mem' := ⟨0,A.zero_mem,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨c,hc,i,rfl⟩ ⟨d,hd,j,rfl⟩
      exact ⟨_,A.add_mem hc hd,i+j,by rw [add_smul]; abel⟩
    neg_mem' := by
      rintro _ ⟨c,hc,i,rfl⟩
      refine ⟨_,A.neg_mem hc,Fintype.card G - i % Fintype.card G,?_⟩
      have hi := (Nat.mod_lt i (Fintype.card_pos (α := G))).le
      have h : (Fintype.card G - i % Fintype.card G) • a + i • a = 0 := by
        have h := congrArg (fun m : ℕ ↦ m • a) (Nat.sub_add_cancel hi)
        simpa only [add_smul,mod_card_nsmul,card_nsmul_eq_zero] using h
      have eq : (Fintype.card G - i % Fintype.card G) • a = -(i • a) :=
        eq_neg_of_add_eq_zero_left h
      rw [eq,neg_add] }
  have le : A ≤ B := fun c h ↦ ⟨c,h,0,by simp⟩
  have mem : a ∈ B := ⟨0,A.zero_mem,1,by simp⟩
  refine ⟨B,lt_of_le_not_ge le (fun h ↦ ha (h mem)),?_⟩
  rintro _ ⟨c,hc,i,rfl⟩
  exact ⟨c,hc,⟨_,Nat.mod_lt i (Fintype.card_pos (α := G))⟩,by simp⟩

private theorem geelenGerards_aux_chain {V : Type} (J : SimpleGraph V) {l : ℕ} (pos : 0 < l)
    (B : Fin l → Set V) (conn : ∀ i, (J.induce (B i)).Connected)
    (link : ∀ i j : Fin l, i.val + 1 = j.val → Adjacent J (B i) (B j)) :
    (J.induce (⋃ i, B i)).Connected := by
  let C (k : ℕ) := {x | ∃ i : Fin l, i.val ≤ k ∧ x ∈ B i}
  have h (k : ℕ) (hk : k < l) : (J.induce (C k)).Connected := by
    induction k with
    | zero =>
      have eq : C 0 = B ⟨0,pos⟩ := by
        apply Set.Subset.antisymm
        · rintro x ⟨i,hi,hx⟩
          rwa [show i = ⟨0,pos⟩ from Fin.ext (Nat.eq_zero_of_le_zero hi)] at hx
        exact fun x hx ↦ ⟨_,le_rfl,hx⟩
      rw [eq]
      exact conn _
    | succ k ih =>
      have h : k < l := by omega
      have eq : C (k+1) = C k ∪ B ⟨k+1,hk⟩ := by
        apply Set.Subset.antisymm
        · rintro x ⟨i,hi,hx⟩
          rcases lt_or_eq_of_le hi with hl|he
          · exact .inl ⟨_,Nat.le_of_lt_succ hl,hx⟩
          exact .inr ((show i = ⟨k+1,hk⟩ from Fin.ext he) ▸ hx)
        rintro x (⟨i,hi,hx⟩|hx)
        · exact ⟨i,hi.trans (Nat.le_succ k),hx⟩
        exact ⟨_,le_rfl,hx⟩
      rw [eq]
      obtain ⟨x,hx,y,hy,e⟩ := link ⟨k,h⟩ ⟨k+1,hk⟩ rfl
      exact SimpleGraph.connected_induce_union (ih h).preconnected (conn _).preconnected
        (show x ∈ C k from ⟨_,le_rfl,hx⟩) hy e
  have eq : (⋃ i, B i) = C (l-1) := by
    ext x
    rw [Set.mem_iUnion]
    exact exists_congr fun i ↦ (and_iff_right (show i.val ≤ l-1 by omega)).symm
  rw [eq]
  exact h _ (by omega)

private def geelenGerards_aux_arc (φ : U → G) (x y : U) (a : G) : Prop :=
  x ≠ y ∧ ∃ e, (H.tail e = x ∧ H.head e = y ∧ H.shift φ e = a) ∨
    (H.tail e = y ∧ H.head e = x ∧ H.shift φ e = -a)

private theorem geelenGerards_aux_adjust {φ ψ : U → G} {x y : U} {a : G}
    (arc : geelenGerards_aux_arc H φ x y a) :
    geelenGerards_aux_arc H ψ x y (a + (ψ y - φ y) - (ψ x - φ x)) := by
  obtain ⟨ne,e,h⟩ := arc
  refine ⟨ne,e,?_⟩
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩
  · exact .inl ⟨rfl,rfl,by unfold GainGraph.shift; abel⟩
  refine .inr ⟨rfl,rfl,?_⟩
  rw [show a = -H.shift φ e by rw [h,neg_neg]]
  unfold GainGraph.shift
  abel

private theorem geelenGerards_aux_zeroArc {φ : U → G} {x y : U} :
    geelenGerards_aux_arc H φ x y 0 ↔ (geelenGerards_aux_net H φ).Adj x y := by
  constructor
  · rintro ⟨ne,e,h⟩
    refine ⟨ne,?_⟩
    rcases h with ⟨p,q,a⟩|⟨p,q,a⟩
    · exact .inl ⟨e,a,p,q⟩
    rw [neg_zero] at a
    exact .inr ⟨e,a,p,q⟩
  rintro ⟨ne,h⟩
  rcases h with ⟨e,a,p,q⟩|⟨e,a,p,q⟩
  · exact ⟨ne,e,.inl ⟨p,q,a⟩⟩
  exact ⟨ne,e,.inr ⟨p,q,by rw [neg_zero]; exact a⟩⟩

private theorem geelenGerards_aux_offsets {I : Type} (C : I → Set U)
    (apart : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (φ : U → G) (a : I → G) :
    ∃ ψ : U → G, ∀ i, ∀ x ∈ C i, ψ x = φ x + a i := by
  let ψ (x : U) := if h : ∃ i, x ∈ C i then φ x + a h.choose else φ x
  refine ⟨ψ,fun i x hx ↦ ?_⟩
  have h : ∃ j, x ∈ C j := ⟨i,hx⟩
  have eq : h.choose = i := by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) h.choose_spec hx
  simp only [ψ,dite_eq_left h,eq]

private def geelenGerards_aux_matching {I : Type} (A : AddSubgroup G) (R : Set E) (φ : U → G)
    (C : I × Bool → Set U) (a : I → G) :=
  (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
  (∀ i, ((geelenGerards_aux_net H φ).induce (C i)).Connected) ∧
  geelenGerards_aux_links H A R φ C ∧ ∀ i, a i ∉ A ∧ ∃ x ∈ C (i,false), ∃ y ∈ C (i,true), geelenGerards_aux_arc H φ x y (a i)

/-- Lemma 3.1. Connect the matching edges of one label into chains.
An offset on each side of each matched pair makes all the chains contractible. -/
private theorem geelenGerards_aux_chains [Fintype G] {n : ℕ} (A : AddSubgroup G) (R : Set E) (φ : U → G)
    (C : (Fin n × Fin (Fintype.card G)) × Bool → Set U) (a : G) (out : a ∉ A)
    (mat : geelenGerards_aux_matching H A R φ C (fun _ ↦ a)) :
    ∃ B : AddSubgroup G, A < B ∧ ∃ R' ⊆ R, H.LabeledMinor B n R' := by
  obtain ⟨apart,conn,all,edges⟩ := mat
  obtain ⟨B,larger,decomp⟩ := geelenGerards_aux_adjoin A a out
  let offset (i : (Fin n × Fin (Fintype.card G)) × Bool) :=
    if i.2 then -((i.1.2.val + 1) • a) else -(i.1.2.val • a)
  obtain ⟨ψ,hψ⟩ := geelenGerards_aux_offsets C apart φ offset
  have good (i) := geelenGerards_aux_constant H (C i) (offset i) (hψ i) (conn i)
  let W (i : Fin n) (k : Fin (Fintype.card G)) := C ((i,k),false) ∪ C ((i,k),true)
  let D (i : Fin n) := ⋃ k, W i k
  have block (i k) : ((geelenGerards_aux_net H ψ).induce (W i k)).Connected := by
    obtain ⟨x,hx,y,hy,e⟩ := (edges (i,k)).2
    have h := geelenGerards_aux_adjust H (ψ := ψ) e
    have eq : a + (ψ y - φ y) - (ψ x - φ x) = 0 := by
      rw [hψ _ _ hy,hψ _ _ hx]
      simp only [offset,ite_true,Bool.false_eq_true,ite_false,add_smul,one_smul]
      abel
    rw [eq] at h
    exact SimpleGraph.connected_induce_union (good _).preconnected (good _).preconnected
      hx hy ((geelenGerards_aux_zeroArc H).mp h)
  have shift (e : E) (i j) (h : H.tail e ∈ C i) (h' : H.head e ∈ C j) :
      H.shift ψ e = H.shift φ e + offset j - offset i := by
    unfold GainGraph.shift
    rw [hψ _ _ h,hψ _ _ h']
    abel
  have step (i) (k l : Fin (Fintype.card G)) (eq : k.val + 1 = l.val) :
      Adjacent (geelenGerards_aux_net H ψ) (W i k) (W i l) := by
    have ne : ((i,k),true) ≠ ((i,l),false) := by simp
    obtain ⟨e,_,ht,hh,h⟩ := all _ _ ne 0 A.zero_mem
    have zero : H.shift ψ e = 0 := by
      rw [shift e _ _ ht hh,h]
      simp [offset,eq]
    exact ⟨_,.inr ht,_,.inl hh,fun p ↦ Set.disjoint_left.mp (apart ne) ht (p.symm ▸ hh),
      .inl ⟨e,zero,rfl,rfl⟩⟩
  have sep : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro v h h'
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h'
    rcases hk with h|h <;> rcases hl with h'|h' <;>
      exact Set.disjoint_left.mp (apart (fun p ↦ ne (congrArg (fun x ↦ x.1.1) p))) h h'
  refine ⟨B,larger,geelenGerards_aux_realize H B R ψ D sep (fun i ↦ geelenGerards_aux_chain _ Fintype.card_pos _ (block i) (step i)) ?_⟩
  intro i j ne b hb
  obtain ⟨c,hc,k,rfl⟩ := decomp b hb
  let z : Fin (Fintype.card G) := ⟨0,Fintype.card_pos⟩
  obtain ⟨e,he,ht,hh,h⟩ := all ((i,k),false) ((j,z),false) (by simp [ne]) c hc
  refine ⟨e,he,Set.mem_iUnion.mpr ⟨k,.inl ht⟩,Set.mem_iUnion.mpr ⟨z,.inl hh⟩,?_⟩
  rw [shift e _ _ ht hh,h]
  simp [offset,z]

/-- Lemma 3.1, including the initial selection by the matching label. -/
private theorem geelenGerards_aux_enlarge [Fintype G] (n : ℕ) (hn : 1 ≤ n) (A : AddSubgroup G)
    (R : Set E) {I : Type} [Fintype I] (many : n * Nat.card G ^ 2 ≤ Fintype.card I)
    (φ : U → G) (C : I × Bool → Set U) (a : I → G) (mat : geelenGerards_aux_matching H A R φ C a) :
    ∃ B : AddSubgroup G, A < B ∧ ∃ R' ⊆ R, H.LabeledMinor B n R' := by
  let J := Fin n × Fin (Fintype.card G)
  have enough : Fintype.card G * Fintype.card J ≤ Fintype.card I := by
    rw [Nat.card_eq_fintype_card] at many
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact le_trans (le_of_eq (by ring)) many
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card a enough
  let S := Finset.univ.filter (fun i ↦ a i = b)
  obtain ⟨p⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card S by rw [Fintype.card_coe]; exact hb)
  have val (i) : a (p i) = b := (Finset.mem_filter.mp (p i).property).2
  let z : J := (⟨0,hn⟩,⟨0,Fintype.card_pos⟩)
  have out : b ∉ A := val z ▸ (mat.2.2.2 (p z)).1
  let r (i : J × Bool) : I × Bool := ((p i.1).val,i.2)
  have inj : Injective r := by
    intro i j h
    have l := congrArg Prod.fst h
    have s := congrArg Prod.snd h
    exact Prod.ext (p.injective (Subtype.ext l)) s
  refine geelenGerards_aux_chains H A R φ (C ∘ r) b out ⟨fun _ _ h ↦ mat.1 (inj.ne h),
    fun i ↦ mat.2.1 (r i),fun i j h ↦ mat.2.2.1 _ _ (inj.ne h),fun i ↦ ?_⟩
  have h := mat.2.2.2 (p i)
  rw [val] at h
  exact h

open geelenGerards_aux_Paths

private def geelenGerards_aux_quot (A : AddSubgroup G) (φ : U → G) : Net (G ⧸ A) U where
  adj x y c := ∃ b : G, geelenGerards_aux_arc H φ x y b ∧ QuotientAddGroup.mk' A b = c
  symm := by
    rintro x y _ ⟨b,⟨ne,e,h⟩,rfl⟩
    refine ⟨-b,⟨ne.symm,e,?_⟩,map_neg _ _⟩
    rw [neg_neg]
    exact h.symm
  ne := by rintro _ _ _ ⟨_,h,_⟩; exact h.1

private theorem geelenGerards_aux_bare (A : AddSubgroup G) (φ : U → G) :
    (geelenGerards_aux_quot H A φ).bare = geelenGerards_aux_plain (H.graph Set.univ) := by
  suffices ∀ x y a, (geelenGerards_aux_quot H A φ).bare.adj x y a ↔ (geelenGerards_aux_plain (H.graph Set.univ)).adj x y a by
    have ext {J K : Signed.Net U} (h : J.adj = K.adj) : J = K := by
      cases J; cases K; congr
    exact ext (funext fun x ↦ funext fun y ↦ funext fun a ↦ propext (this x y a))
  intro x y a
  constructor
  · rintro ⟨_,_,⟨ne,e,h⟩,_⟩
    refine ⟨ne,?_⟩
    rcases h with ⟨h,k,_⟩|⟨h,k,_⟩
    · exact .inl ⟨e,Set.mem_univ _,h,k⟩
    exact .inr ⟨e,Set.mem_univ _,h,k⟩
  rintro ⟨ne,⟨e,_,ht,hh⟩|⟨e,_,ht,hh⟩⟩
  · exact ⟨_,H.shift φ e,⟨ne,e,.inl ⟨ht,hh,rfl⟩⟩,rfl⟩
  exact ⟨_,-H.shift φ e,⟨ne,e,.inr ⟨ht,hh,(neg_neg _).symm⟩⟩,rfl⟩

private theorem geelenGerards_aux_lift (A : AddSubgroup G) (φ : U → G) {J : Set U}
    {p : U → G ⧸ A}
    (ok : ∀ ⦃x y b⦄, x ∈ J → y ∈ J → (geelenGerards_aux_quot H A φ).adj x y b → p x + b = p y) :
    H.BalancedOn A J := by
  let π := QuotientAddGroup.mk' A
  choose rep hr using QuotientAddGroup.mk'_surjective A
  refine ⟨fun u ↦ φ u - rep (p u),?_⟩
  intro e hx hy ne
  have eq := ok hx hy (show (geelenGerards_aux_quot H A φ).adj _ _ (π (H.shift φ e))
    from ⟨_,⟨ne,e,.inl ⟨rfl,rfl,rfl⟩⟩,rfl⟩)
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change π (H.shift _ e) = 0
  rw [show H.shift (fun u ↦ φ u - rep (p u)) e =
    H.shift φ e + rep (p (H.tail e)) - rep (p (H.head e)) by
      simp only [GainGraph.shift,sub_eq_add_neg,neg_add_rev,neg_neg]; abel,
    map_sub,map_add,add_comm]
  change π (rep _) + _ - π (rep _) = 0
  rw [show ∀ a, π (rep a) = a from hr,show ∀ a, π (rep a) = a from hr,eq,sub_self]

private theorem geelenGerards_aux_twins {s m : ℕ} (hs : s = 2*m) (A : AddSubgroup G)
    (R : Set E) (φ : U → G) (C : Fin s → Set U)
    (apart : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (conn : ∀ i, ((geelenGerards_aux_net H φ).induce (C i)).Connected)
    (link : geelenGerards_aux_links H A R φ C) :
    ∃ (B : Fin m → Set U) (r : Fin m → U),
      Signed.Rooted (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) B r ∧ geelenGerards_aux_links H A R φ B ∧
      ∀ i, ∀ x ∈ B i, ∃ j, x ∈ C j ∧ C j ⊆ B i := by
  let a : Fin m × Bool ≃ Fin s := Fintype.equivOfCardEq (by simp [hs,mul_comm])
  let D := C ∘ a
  have dis : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun _ _ ne ↦ apart (a.injective.ne ne)
  have base : Signed.Model (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) D := by
    refine ⟨fun i ↦ ((geelenGerards_aux_conn _).mp (conn (a i))).1,dis,?_,?_⟩
    · intro i x hx y hy
      obtain ⟨u,S,sub,p⟩ := ((geelenGerards_aux_conn _).mp (conn (a i))).2 x hx y hy
      suffices Signed.Path (geelenGerards_aux_plain (geelenGerards_aux_net H φ)).clean x y 0 S from ⟨_,S,sub,this⟩
      unfold Signed.Path at p
      generalize eq : (0 : ℕ) = k at p
      clear eq hx hy sub
      induction p with
      | nil => exact Signed.Path.nil _
      | step e away _ ih =>
        simpa only [zero_add] using Signed.Path.step
          (show (geelenGerards_aux_plain (geelenGerards_aux_net H φ)).clean.adj _ _ 0 from ⟨e,rfl⟩) away ih
    intro i j ne
    obtain ⟨e,_,ht,hh,zero⟩ := link _ _ (a.injective.ne ne) _ A.zero_mem
    exact ⟨_,ht,_,hh,(geelenGerards_aux_zeroArc H).mp ⟨fun eq ↦ Set.disjoint_left.mp (dis ne) (eq ▸ ht) hh,
      e,.inl ⟨rfl,rfl,zero⟩⟩⟩
  obtain ⟨r,root⟩ := Signed.twinBranches _ _ base
  refine ⟨_,r,root,?_,?_⟩
  · intro i j ne b hb
    obtain ⟨e,he,t,h,v⟩ := link (a (i,false)) (a (j,false)) (a.injective.ne (by simp [ne])) b hb
    exact ⟨e,he,.inl t,.inl h,v⟩
  rintro i x (h|h)
  · exact ⟨_,h,Set.subset_union_left⟩
  exact ⟨_,h,Set.subset_union_right⟩

/-- Claims 3.2.3 and 3.2.4. The two halves of a paired branch give a root on
a clean path between two other branches, even after discarding hit branches. -/
private theorem geelenGerards_aux_firstPack [Fintype G] [Fintype U] {s l : ℕ}
    (_pos : 0 < l) (hs : s = 4*(8*l)) (A : AddSubgroup G) (φ : U → G)
    (M : CliqueModel (H.graph Set.univ) s)
    (bal : ¬∃ X : Set U, X.ncard < 8*l ∧ H.BalancedOn A (geelenGerards_aux_core M X))
    {B : Fin (16*l) → Set U} {r : Fin (16*l) → U}
    (root : Signed.Rooted (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) B r)
    (cover : ∀ i, ∀ x ∈ B i, ∃ j, x ∈ M.branch j ∧ M.branch j ⊆ B i) :
    Pack (geelenGerards_aux_quot H A φ) Set.univ (Set.range r) 0 (4*l) := by
  let : Fintype (G ⧸ A) := Fintype.ofFinite _
  rcases alternative (geelenGerards_aux_quot H A φ) (Set.range r) (4*l) with
    done | ⟨X,small,L,_,sub,closed,p,_,value⟩
  · exact done
  rw [geelenGerards_aux_bare] at closed
  have block := (geelenGerards_aux_trim M (X := X) (m := 3) le_rfl (by omega)).1
  let D := {i | ¬ Disjoint (B i) X}
  have le : D.ncard ≤ X.ncard := Signed.touched B root.apart X
  have total := Set.ncard_add_ncard_compl D
  rw [Nat.card_fin] at total
  obtain ⟨Z,zd,size⟩ := Set.exists_subset_card_eq (show 3 ≤ Dᶜ.ncard by omega)
  have card : Z.toFinset.card = 3 := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  let a := Z.toFinset.orderEmbOfFin card
  have clean (i : Fin 3) : Disjoint (B (a i)) X := not_not.mp
    (zd (Set.mem_toFinset.mp (Z.toFinset.orderEmbOfFin_mem card i)))
  have edge {i j : Fin 3} (ne : i ≠ j) {x y} (hx : x ∈ B (a i))
      (hy : y ∈ B (a j)) (adj : (geelenGerards_aux_net H φ).Adj x y) : x ∈ geelenGerards_aux_core M X := by
    obtain ⟨u,hu,f⟩ := cover _ _ hx
    obtain ⟨v,hv,g⟩ := cover _ _ hy
    have diff : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp (root.apart (a.injective.ne ne)) hx (g hu)
    exact geelenGerards_aux_inCore M ((clean i).mono_left f) ((clean j).mono_left g) diff hu hv (geelenGerards_aux_sub H adj)
  have hit (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      r (a i) ∈ geelenGerards_aux_core M X ∩ L := by
    obtain ⟨x,y,S,path,inside,atRoot,⟨z,hz,incoming⟩,u,hu,outgoing⟩ :=
      root.cross _ _ _ (a.injective.ne ij) (a.injective.ne ik) (a.injective.ne jk)
    have hx := edge ij (inside path.left) hz (SimpleGraph.Adj.symm incoming)
    have hy := edge ik (inside path.right) hu outgoing
    have path' : Signed.Path (geelenGerards_aux_plain (H.graph Set.univ)) x y 0 S :=
      path.sub (fun _ _ _ e ↦ geelenGerards_aux_sub H e)
    exact ⟨geelenGerards_aux_closed M x hx y hy _ _ path'
      (fun _ h ↦ Set.disjoint_left.mp (clean i) (inside h)) atRoot,
      sub ⟨⟨_,rfl⟩,Set.disjoint_left.mp (clean i) (root.root _)⟩⟩
  have inside := contains closed (show geelenGerards_aux_core M X ⊆ Xᶜ from fun _ h ↦
      Set.disjoint_left.mp block.1 h) ((geelenGerards_aux_conn _).mp block.2.1.2.1).2
    (fun u hu ↦ ((geelenGerards_aux_conn _).mp (block.2.1.2.2 u hu)).2)
    (hit 0 1 2 (by decide) (by decide) (by decide))
    (hit 1 0 2 (by decide) (by decide) (by decide))
    (root.inj.ne (a.injective.ne (by decide)))
  exact (bal ⟨X,by omega,geelenGerards_aux_lift H A φ (p := p)
    (fun _ _ _ hx hy ↦ value (inside hx) (inside hy))⟩).elim

/-- Shift the internal vertices of a lifted path, leaving the last fiber
unchanged and recording the accumulated shift at the first fiber. -/
private theorem geelenGerards_aux_tail (A : AddSubgroup G) (φ : U → G) (π : U → U)
    (fibers : ∀ v, Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)).clean (π ⁻¹' {v}))
    {x y : U} {b : G ⧸ A} {S : Set U} {d : ℕ}
    (trip : Trip ((geelenGerards_aux_quot H A φ).image π) 0 x y b S d)
    (last : y ∈ Set.range π) :
    ∃ δ : U → G, δ y = 0 ∧ QuotientAddGroup.mk' A (δ x) = b ∧
      ((geelenGerards_aux_net H (fun v ↦ φ v + δ (π v))).induce (π ⁻¹' S)).Connected := by
  induction trip with
  | nil y =>
    refine ⟨0,rfl,map_zero _,?_⟩
    simp only [Pi.zero_apply,add_zero]
    apply (geelenGerards_aux_conn _).mpr
    obtain ⟨v,hv⟩ := last
    refine ⟨⟨v,hv⟩,?_⟩
    intro u hu z hz
    obtain ⟨a,T,td,t⟩ := fibers y u hu z hz
    exact ⟨a,T,td,t.sub (fun _ _ _ e ↦ e.1)⟩
  | @step x w y a b S d edge away trip ih =>
    obtain ⟨_,u,v,hu,hv,c,arc,eq⟩ := edge
    obtain ⟨δ,zero,add,conn⟩ := ih last
    let r := update δ x (c + δ w)
    have same (z) (hz : z ∈ S) : r z = δ z := update_of_ne (fun e : z = x ↦ away (e ▸ hz)) _ _
    have rx : r x = c + δ w := update_self ..
    let ψ (v) := φ v + r (π v)
    refine ⟨r,(same y trip.right).trans zero,by rw [rx,map_add,eq,add],?_⟩
    have start : ((geelenGerards_aux_net H φ).induce (π ⁻¹' {x})).Connected := by
      apply (geelenGerards_aux_conn _).mpr
      refine ⟨⟨u,hu⟩,?_⟩
      intro i hi j hj
      obtain ⟨a,T,td,t⟩ := fibers x i hi j hj
      exact ⟨a,T,td,t.sub (fun _ _ _ e ↦ e.1)⟩
    have start' := geelenGerards_aux_constant H _ (ψ := ψ) (r x) (fun z hz ↦ by
      change π z = x at hz
      simp only [ψ,hz]) start
    have rest := geelenGerards_aux_constant H _ (ψ := ψ) 0 (fun z hz ↦ by
      simp only [ψ,same (π z) hz,add_zero]) conn
    have link := geelenGerards_aux_adjust H (ψ := ψ) arc
    rw [show ψ v = φ v + δ w by simp only [ψ,hv,same w trip.left],
      show ψ u = φ u + (c + δ w) by simp only [ψ,hu,rx],
      show c + (φ v + δ w - φ v) - (φ u + (c + δ w) - φ u) = 0 by abel] at link
    rw [← Set.singleton_union,Set.preimage_union]
    exact SimpleGraph.connected_induce_union start'.preconnected rest.preconnected
      (show u ∈ π ⁻¹' {x} from hu) (show π v ∈ S from hv.symm ▸ trip.left)
      ((geelenGerards_aux_zeroArc H).mp link)

private theorem geelenGerards_aux_pair {I : Type} (A : AddSubgroup G) (φ : U → G) (π : U → U)
    (fibers : ∀ v, Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)).clean (π ⁻¹' {v}))
    {Q : I → Set U} {r : I → U} {F : Set I} (pin : Signed.Snap Q r F π)
    (root : Signed.Rooted (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) Q r) {S : Set U}
    (path : Good ((geelenGerards_aux_quot H A φ).image π) Set.univ (r '' F) 0 S) :
    ∃ (j : Bool → I) (B : Bool → Set U) (ψ : U → G) (g : G),
      (∀ i, Q (j i) ⊆ B i ∧ B i ⊆ π ⁻¹' S ∧ (∀ u ∈ Q (j i), ψ u = φ u) ∧
        ((geelenGerards_aux_net H ψ).induce (B i)).Connected) ∧ Disjoint (B false) (B true) ∧
        g ∉ A ∧ ∃ u ∈ B false, ∃ v ∈ B true, geelenGerards_aux_arc H ψ u v g := by
  obtain ⟨_,x,hx,y,hy,b,t,bad,_⟩ := path
  have nz : b ≠ 0 := by simpa using bad
  clear bad
  generalize eq : (0 : ℕ) = d at t
  clear eq
  cases t with
  | nil => exact (nz rfl).elim
  | @step x w y a b S d edge away trip =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    obtain ⟨_,u,v,hu,hv,c,arc,eq⟩ := edge
    obtain ⟨δ,zero,add,conn⟩ := geelenGerards_aux_tail H A φ π fibers trip ⟨r j,pin.1 j hj _ (root.root _)⟩
    let ψ (z) := if π z = r i then φ z else φ z + δ (π z)
    have same (z) (hz : z ∈ π ⁻¹' S) : ψ z = φ z + δ (π z) := by
      exact ite_eq_right (fun e : π z = r i ↦ away (e ▸ (show π z ∈ S from hz)))
    have good (z) (hz : z ∈ π ⁻¹' {r i}) : ψ z = φ z := ite_eq_left (show π z = r i from hz)
    have start : ((geelenGerards_aux_net H φ).induce (π ⁻¹' {r i})).Connected := by
      apply (geelenGerards_aux_conn _).mpr
      refine ⟨⟨u,hu⟩,?_⟩
      intro i hi j hj
      obtain ⟨a,T,td,t⟩ := fibers _ i hi j hj
      exact ⟨a,T,td,t.sub (fun _ _ _ e ↦ e.1)⟩
    have start' := geelenGerards_aux_constant H _ (ψ := ψ) 0 (fun z hz ↦ by rw [good _ hz,add_zero]) start
    have rest := geelenGerards_aux_constant H _ (ψ := ψ) 0 (fun z hz ↦ by rw [same _ hz,add_zero]) conn
    let B (k : Bool) := if k then π ⁻¹' S else π ⁻¹' {r i}
    refine ⟨(fun k ↦ if k then j else i),B,ψ,c + δ w,?_,?_,?_,u,hu,v,?_,?_⟩
    · intro k
      cases k with
      | false =>
        exact ⟨fun u h ↦ pin.1 _ hi _ h,fun u h ↦ .inl h,
          fun u h ↦ good _ (pin.1 _ hi _ h),start'⟩
      | true =>
        have sub : Q j ⊆ π ⁻¹' S := fun z hz ↦ show π z ∈ S from
          (pin.1 j hj z hz).symm ▸ trip.right
        refine ⟨sub,fun z hz ↦ .inr hz,?_,rest⟩
        intro z hz
        change z ∈ Q j at hz
        rw [same _ (sub hz),pin.1 _ hj _ hz,zero,add_zero]
    · exact Set.disjoint_left.mpr fun z hz h ↦ away
        ((show π z = r i from hz) ▸ (show π z ∈ S from h))
    · intro h
      have eq' : QuotientAddGroup.mk' A (c + δ w) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h
      rw [map_add,eq,add] at eq'
      exact nz eq'
    · exact show π v ∈ S from hv.symm ▸ trip.left
    have h := geelenGerards_aux_adjust H (ψ := ψ) arc
    rw [good u hu,same v (show π v ∈ S from hv.symm ▸ trip.left),hv,
      show c + (φ v + δ w - φ v) - (φ u - φ u) = c + δ w by abel] at h
    exact h

private theorem geelenGerards_aux_match {I : Type} {n : ℕ} (A : AddSubgroup G) (R : Set E) (φ : U → G)
    (π : U → U) (fibers : ∀ v, Signed.Connected (geelenGerards_aux_plain (geelenGerards_aux_net H φ)).clean (π ⁻¹' {v}))
    {Q : I → Set U} {r : I → U} {F : Set I} (pin : Signed.Snap Q r F π)
    (root : Signed.Rooted (geelenGerards_aux_plain (geelenGerards_aux_net H φ)) Q r) (link : geelenGerards_aux_links H A R φ Q)
    (pack : Pack ((geelenGerards_aux_quot H A φ).image π) Set.univ (r '' F) 0 n) :
    ∃ (ψ : U → G) (B : Fin n × Bool → Set U) (a : Fin n → G), geelenGerards_aux_matching H A R ψ B a := by
  obtain ⟨S,path,apart⟩ := pack
  choose j C f g facts dis nz cross using fun i ↦ geelenGerards_aux_pair H A φ π fibers pin root (path i)
  let B (i : Fin n × Bool) := C i.1 i.2
  have sep : Pairwise fun i k ↦ Disjoint (B i) (B k) := by
    rintro ⟨i,a⟩ ⟨k,b⟩ ne
    by_cases eq : i = k
    · subst k
      cases a <;> cases b
      · exact (ne rfl).elim
      · exact dis i
      · exact (dis i).symm
      exact (ne rfl).elim
    exact Set.disjoint_left.mpr fun x hx hy ↦ Set.disjoint_left.mp (apart eq)
      (show π x ∈ S i from (facts i a).2.1 hx) ((facts k b).2.1 hy)
  let ψ (x : U) := if h : ∃ i, π x ∈ S i then f h.choose x else φ x
  have same (i) (b) (x) (hx : x ∈ C i b) : ψ x = f i x := by
    have h : ∃ k, π x ∈ S k := ⟨i,(facts i b).2.1 hx⟩
    have eq : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) h.choose_spec ((facts i b).2.1 hx)
    simp only [ψ,dite_eq_left h,eq]
  let idx (i : Fin n × Bool) := j i.1 i.2
  have sub (i) : Q (idx i) ⊆ B i := (facts i.1 i.2).1
  have agree (i) (x) (h : x ∈ Q (idx i)) : ψ x = φ x :=
    (same i.1 i.2 _ (sub i h)).trans ((facts i.1 i.2).2.2.1 _ h)
  refine ⟨ψ,B,g,sep,?_,?_,?_⟩
  · rintro ⟨i,b⟩
    exact geelenGerards_aux_constant H _ 0 (fun z hz ↦ by rw [same i b z hz,add_zero]) (facts i b).2.2.2
  · intro i k ne a ha
    have diff : idx i ≠ idx k := fun e ↦ Set.disjoint_left.mp (sep ne)
      (sub i (root.root _)) (sub k (e ▸ root.root (idx i)))
    obtain ⟨e,he,ht,hh,h⟩ := link _ _ diff a ha
    exact ⟨e,he,sub i ht,sub k hh,by rw [GainGraph.shift,agree i _ ht,agree k _ hh]; exact h⟩
  intro i
  obtain ⟨u,hu,v,hv,edge⟩ := cross i
  have h := geelenGerards_aux_adjust H (ψ := ψ) edge
  rw [same _ _ _ hu,same _ _ _ hv,sub_self,sub_self,add_zero,sub_zero] at h
  exact ⟨nz i,u,hu,v,hv,h⟩

end

/-- Theorem 7.6 (Geelen and Gerards, Theorems 1.3 and 2.8). A large labeled
clique yields a balanced majority block after few deletions or a clique over a
strictly larger subgroup using its edges. A large ordinary clique minor forces
a labeled clique minor with all gains zero. -/
theorem geelenGerards (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ) (hn : 1 ≤ n) :
    (∀ (G' : AddSubgroup G) (U E : Type) [Fintype U] [Fintype E]
      (H : GainGraph G U E) (R : Set E), H.LabeledMinor G' (32 * n * Nat.card G ^ 2) R →
      (∃ X J : Set U, X.ncard < 8 * n * Nat.card G ^ 2 ∧ H.Majority R X J ∧
        (∀ J', H.Majority R X J' → J' = J) ∧ H.BalancedOn G' J) ∨
      ∃ G'' : AddSubgroup G, G' < G'' ∧ ∃ R' ⊆ R, H.LabeledMinor G'' n R') ∧
    ∃ l : ℕ, ∀ (U E : Type) [Fintype U] [Fintype E] (H : GainGraph G U E),
      Nonempty (CliqueModel (H.graph Set.univ) l) → ∃ R, H.LabeledMinor ⊥ n R := by
  obtain ⟨l,zero⟩ := geelenGerards_aux_zero G n
  refine ⟨?_,l,fun U E _ _ H ↦ zero U E H⟩
  intro G' U E instU instE H R rep
  let l := n * Nat.card G ^ 2
  let s := 32 * n * Nat.card G ^ 2
  have pos : 0 < l := Nat.mul_pos hn (pow_pos Nat.card_pos _)
  have hs : s = 4*(8*l) := by unfold s l; ring
  obtain ⟨φ,C,e,apart,conn,inc⟩ := rep
  have links : geelenGerards_aux_links H G' R φ C := by
    intro i j ne a ha
    let b : LabeledEdges G' s := (⟨(i,j),ne⟩,⟨a,ha⟩)
    exact ⟨e b,(e b).property,inc b⟩
  obtain ⟨conn',adj⟩ := geelenGerards_aux_forget H G' R φ C apart conn links
  let M : CliqueModel (H.graph Set.univ) s := ⟨C,apart,conn',adj⟩
  by_cases bal : ∃ X : Set U, X.ncard < 8*l ∧ H.BalancedOn G' (geelenGerards_aux_core M X)
  · obtain ⟨X,size,balanced⟩ := bal
    have majority := geelenGerards_aux_majority H (by omega) hs M e
      (fun b ↦ ⟨(inc b).1,(inc b).2.1⟩) X size
    refine .inl ⟨X,_,?_,majority,fun _ ↦ geelenGerards_aux_unique H
      (G' := G') (l := s) ⟨φ,C,e,apart,conn,inc⟩ majority,balanced⟩
    rwa [mul_assoc]
  right
  suffices ∃ (ψ : U → G) (B : Fin l × Bool → Set U) (a : Fin l → G),
      geelenGerards_aux_matching H G' R ψ B a by
    obtain ⟨ψ,B,a,matching⟩ := this
    exact geelenGerards_aux_enlarge H n hn G' R (by rw [Fintype.card_fin]) ψ B a matching
  obtain ⟨B,r,root,link,cover⟩ :=
    geelenGerards_aux_twins H (m := 16*l) (by omega) G' R φ C apart conn links
  have first := geelenGerards_aux_firstPack H pos hs G' φ M bal root cover
  have clean : ∀ ⦃x y c⦄, (geelenGerards_aux_plain (geelenGerards_aux_net H φ)).adj x y c →
      (geelenGerards_aux_quot H G' φ).adj x y 0 :=
    fun _ _ _ e ↦ ⟨0,(geelenGerards_aux_zeroArc H).mpr e,map_zero _⟩
  obtain ⟨P,F,sep,large,avoid⟩ := geelenGerards_aux_Paths.clearBranches root clean first
  rw [Fintype.card_fin] at large
  obtain ⟨π,pin,fibers⟩ := root.snap F
  let : Fintype (G ⧸ G') := Fintype.ofFinite _
  have second := geelenGerards_aux_Paths.secondPack root clean pin sep (by omega) avoid
  exact geelenGerards_aux_match H G' R φ π fibers pin root link second

end GroupOptimization.DeltaModularIP
end
