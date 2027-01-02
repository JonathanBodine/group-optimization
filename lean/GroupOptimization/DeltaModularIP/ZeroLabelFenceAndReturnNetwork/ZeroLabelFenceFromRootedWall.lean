import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Damage
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Marking
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Shifts
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ThinningToLabelZero
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ZeroLabelFenceFromRootedWallHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

private theorem zeroLabelFenceFromRootedWall_aux_ring (j : Fin Q) (safe : zeroLabelFenceFromRootedWall_aux_safe W Y {u | u.2 = j})
    (i k : Fin (2 * Q)) : Reaches H Y (W.ξ (i,j)).finish (W.ξ (k,j)).start := by
  let lo : Fin (2*Q) := ⟨0,W.rows⟩
  let hi : Fin (2*Q) := ⟨2*Q-1,Nat.sub_lt W.rows Nat.one_pos⟩
  have forward (u v : Fin (2*Q)) (h : u ≤ v) :
      Reaches H Y (W.ξ (u,j)).start (W.ξ (v,j)).finish :=
    zeroLabelFenceFromRootedWall_aux_ringSeg safe _ _ _ h (fun _ _ _ ↦ rfl)
  have wrap : Reaches H Y (W.ξ (hi,j)).finish (W.ξ (lo,j)).start :=
    zeroLabelFenceFromRootedWall_aux_gap safe rfl rfl (.inr ⟨rfl,.inr ⟨rfl,Nat.sub_add_cancel W.rows,rfl⟩⟩)
  have first : Reaches H Y (W.ξ (i,j)).finish (W.ξ (lo,j)).start := by
    by_cases e : i = hi
    · rwa [e]
    let s : Fin (2*Q) := ⟨i.val+1,by have : i.val ≠ 2*Q-1 := fun h ↦ e (Fin.ext h); omega⟩
    exact zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_gap safe (u := (i,j)) (v := (s,j)) rfl rfl (.inr ⟨rfl,.inl rfl⟩))
      (zeroLabelFenceFromRootedWall_aux_join (forward s hi (show s.val ≤ 2*Q-1 by omega)) wrap)
  by_cases e : k = lo
  · rwa [e]
  let t : Fin (2*Q) := ⟨k.val-1,by omega⟩
  exact zeroLabelFenceFromRootedWall_aux_join first (zeroLabelFenceFromRootedWall_aux_join (forward lo t (Nat.zero_le _))
    (zeroLabelFenceFromRootedWall_aux_gap safe rfl rfl (.inr ⟨rfl,.inl (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h ↦ e (Fin.ext h)))⟩)))

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

private theorem zeroLabelFenceFromRootedWall_aux_far (W : Wall Ξ Q) (X : Finset V) (size : 2 * (X.card + 1) ≤ Q)
    (j k : Fin Q) :
    ∃ i : Fin (2*Q), Q ≤ i.val ∧ zeroLabelFenceFromRootedWall_aux_safe W X {z | z.1 = i} ∧
      (if i.val % 2 = 0 then j ≤ k else k ≤ j) := by
  let b := if j ≤ k then 0 else 1
  have hb : b ≤ 1 := by unfold b; split <;> omega
  let idx (t : Fin (X.card + 1)) : Fin (2*Q) :=
    ⟨2 * (Q - (X.card + 1) + t.val) + b, by omega⟩
  obtain ⟨t,free⟩ := zeroLabelFenceFromRootedWall_aux_spare X (Nat.lt_succ_self _) (fun t ↦ {z | z.1 = idx t})
    (fun i l ne ↦ Set.disjoint_left.mpr fun _ h g ↦ ne (Fin.ext (by
      have e := congrArg Fin.val (Eq.trans (Eq.symm h) g : idx i = idx l)
      simp only [idx] at e
      omega))) W
  refine ⟨idx t,by simp only [idx]; omega,free,?_⟩
  simp only [idx,b]
  split <;> split <;> omega

private theorem zeroLabelFenceFromRootedWall_aux_acrossRings {j k : Fin Q}
    (sj : zeroLabelFenceFromRootedWall_aux_safe W Y {z | z.2 = j}) (sk : zeroLabelFenceFromRootedWall_aux_safe W Y {z | z.2 = k})
    (i : Fin (2*Q)) (si : zeroLabelFenceFromRootedWall_aux_safe W Y {z | z.1 = i})
    (dir : if i.val % 2 = 0 then j ≤ k else k ≤ j) (u v : Fin (2*Q)) :
    Reaches H Y (W.ξ (u,j)).finish (W.ξ (v,k)).start :=
  zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_ring _ sj u i)
    (zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_spoke si i j k dir (fun _ _ _ ↦ rfl)).1 (zeroLabelFenceFromRootedWall_aux_ring _ sk i v))

private theorem zeroLabelFenceFromRootedWall_aux_root {Ω : Finset V → Set (State V)} {γ : E → G}
    (gen : Generating H γ (p.s - 1) Ω) (root : Rooted p W Ω) (room : 2*p.s ≤ Q)
    {X : Finset V} (size : X.card < p.s) {j : Fin Q}
    (sj : zeroLabelFenceFromRootedWall_aux_safe W X {z | z.2 = j}) (i : Fin (2*Q)) :
    WithComponent H Ω X (W.ξ (i,j)).start := by
  obtain ⟨k,hk⟩ := root X size
  have sk : zeroLabelFenceFromRootedWall_aux_safe W X {z | z.2 = k} := fun x h ↦ (hk x h).1
  have xk := (hk (W.ξ (i,k)).start (.inl ⟨(i,k),rfl,List.mem_cons_self⟩)).2
  have sz : 2 * (X.card + 1) ≤ Q := by omega
  obtain ⟨a,_,ha,da⟩ := zeroLabelFenceFromRootedWall_aux_far W X sz j k
  obtain ⟨b,_,hb,db⟩ := zeroLabelFenceFromRootedWall_aux_far W X sz k j
  have go := zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_cross sj (u := (i,j)) rfl) (zeroLabelFenceFromRootedWall_aux_acrossRings sj sk a ha da i i)
  have back := zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_cross sk (u := (i,k)) rfl) (zeroLabelFenceFromRootedWall_aux_acrossRings sk sj b hb db i i)
  intro y hy
  obtain ⟨u,v⟩ := zeroLabelFenceFromRootedWall_aux_component gen (by omega) xk y hy
  exact ⟨zeroLabelFenceFromRootedWall_aux_join go u,zeroLabelFenceFromRootedWall_aux_join v back⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

private theorem zeroLabelFenceFromRootedWall_aux_rule {Z : Zone p r shape} (L : WalkFamily F Z) (B : State V → Prop)
    (s : ∀ i, B (L.walk i).start) (e : ∀ i, ¬ B (L.walk i).finish) :
    Rule L (fun M ↦ B M.start ∧ ¬ B M.finish) := by
  intro i S zero last mem
  let M := L.walk i
  let test (k : ℕ) := ∃ x, M.verts[k]? = some x ∧ B x
  let A := S.filter test
  have ne : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,_,rfl,s i⟩⟩
  let k := A.max' ne
  obtain ⟨hk,x,hx,bx⟩ := Finset.mem_filter.mp (A.max'_mem ne)
  have lt : k < M.arcs.length := by
    have le := (List.getElem?_eq_some_iff.mp hx).choose
    simp only [Walk.verts, List.length_cons,List.length_map] at le
    change M.verts[k]? = some x at hx
    by_contra! h
    have eq : k = M.arcs.length := by unfold k at *; omega
    rw [eq,Walk.verts,marking_aux_last M.follows] at hx
    exact e i ((Option.some.inj hx).symm ▸ bx)
  let T := S.filter (k < ·)
  have non : T.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨last,lt⟩⟩
  let l := T.min' non
  obtain ⟨hl,kl⟩ := Finset.mem_filter.mp (T.min'_mem non)
  obtain ⟨y,hy,_⟩ := mem l hl
  obtain ⟨η,seg,h₁,h₂⟩ := zeroLabelFenceFromRootedWall_aux_segment M hx hy kl
  refine ⟨k,hk,l,hl,?_,η,seg,?_,?_⟩
  · exact fun j hj h ↦ h.2.not_ge (T.min'_le _ (Finset.mem_filter.mpr ⟨hj,h.1⟩))
  · rwa [h₁]
  · rw [h₂]
    exact fun by' ↦ (show k < l from kl).not_ge
      (A.le_max' _ (Finset.mem_filter.mpr ⟨hl,y,hy,by'⟩))

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

private def zeroLabelFenceFromRootedWall_aux_side (Ξ : OneState H) (d : Fin 2) (x : State V) :=
  (x ∈ Ξ.states ↔ d = 0)

private theorem zeroLabelFenceFromRootedWall_aux_family [Fintype V] {Ω : Finset V → Set (State V)} {γ : E → G}
    (gen : Generating H γ (p.s - 1) Ω) (root : Rooted p W Ω)
    (room : 2*p.s + 2*p.cL + 1 ≤ Q) (d : Fin 2) :
    ∃ L : WalkFamily W (Zone.middle (p := p)), p.P ≤ L.size ∧
      Rule L (fun M ↦ zeroLabelFenceFromRootedWall_aux_side Ξ d M.start ∧ ¬ zeroLabelFenceFromRootedWall_aux_side Ξ d M.finish) := by
  let Z : Zone p (2*Q) .wall := .middle
  let S : Set (State V) := {x | InnerNail W Z x.1 ∧ zeroLabelFenceFromRootedWall_aux_side Ξ d x}
  let T : Set (State V) := {x | InnerNail W Z x.1 ∧ ¬ zeroLabelFenceFromRootedWall_aux_side Ξ d x}
  obtain ⟨P,ends⟩ := zeroLabelFenceFromRootedWall_aux_menger H S T p.P (by
    intro X size
    have ss : X.card < p.s := by unfold Parameters.s; omega
    let idx (i : Fin p.s) : Fin Q := ⟨p.cL+i.val,by omega⟩
    obtain ⟨i,hi⟩ := zeroLabelFenceFromRootedWall_aux_spare X ss (fun t ↦ {u | u.2 = idx t}) (by
      intro a b h
      apply Set.disjoint_left.mpr
      intro u hu hv
      have eq := congrArg Fin.val (Eq.trans (Eq.symm hu) hv : idx a = idx b)
      simp only [idx] at eq
      exact h (Fin.ext (Nat.add_left_cancel eq))) W
    let u : Cell (2*Q) Q := (⟨0,W.rows⟩, idx i)
    let x := (W.ξ u).start
    have inside : Z.Contains u := by
      change p.cL ≤ p.cL + i.val ∧ p.cL + i.val + p.cL < Q
      omega
    have nail : InnerNail W Z x.1 := ⟨u,inside,.inl rfl⟩
    have fwd : x ∈ Ξ.states := (W.crossings u).1 List.mem_cons_self
    have rev := zeroLabelFenceFromRootedWall_aux_mates Ξ fwd
    have comp : WithComponent H Ω X x := zeroLabelFenceFromRootedWall_aux_root gen root (by omega) ss hi u.1
    obtain ⟨⟨z,hz,h⟩,closed,_⟩ := gen X (by omega)
    have xm : x ∈ Ω X := (h x).mpr ⟨(comp z hz).2,(comp z hz).1⟩
    have c := comp (mate x) ((closed _).mpr xm)
    by_cases e : d = 0
    · exact ⟨x,⟨nail,by simp [zeroLabelFenceFromRootedWall_aux_side,e,fwd]⟩,
        mate x,⟨nail,by simp [zeroLabelFenceFromRootedWall_aux_side,e,rev]⟩,c.1⟩
    · exact ⟨mate x,⟨nail,by simp [zeroLabelFenceFromRootedWall_aux_side,e,rev]⟩,
        x,⟨nail,by simp [zeroLabelFenceFromRootedWall_aux_side,e,fwd]⟩,c.2⟩)
  have pos (i) : (P.path i).arcs ≠ [] := by
    intro em
    have h := (P.path i).follows
    rw [em,Follows] at h
    exact (ends i).2.2 (h ▸ (ends i).1.2)
  have visits (x) : ∑ i, (P.path i).toWalk.verts.count x ≤ Fintype.card G := by
    by_cases h : ∃ i, x ∈ (P.path i).toWalk.verts
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i]
      · exact (List.nodup_iff_count_le_one.mp (P.path i).simple x).trans (by have := p.size; omega)
      · intro k _ ne
        exact List.count_eq_zero_of_not_mem (fun hk ↦ P.disjoint ne hk hi)
      · simp
    · push Not at h
      simp [List.count_eq_zero_of_not_mem (h _)]
  let L : WalkFamily W Z := ⟨p.P,fun i ↦ (P.path i).toWalk,pos,
    fun i ↦ (ends i).1.1,fun i ↦ (ends i).2.1,visits⟩
  exact ⟨L,le_rfl,zeroLabelFenceFromRootedWall_aux_rule L _ (fun i ↦ (ends i).1.2) (fun i ↦ (ends i).2.2)⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

private theorem zeroLabelFenceFromRootedWall_aux_block {n m : ℕ} (D : Finset ℕ) (bound : D.card < n)
    (s : ℕ) : ∃ k : Fin n, ∀ z ∈ D, z < s + m*k.val ∨ s + m*(k.val+1) ≤ z := by
  by_contra! h
  choose f hf lo hi using h
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with l|l|l
    · have := Nat.mul_le_mul_left m (show i.val + 1 ≤ j.val from l)
      have := lo j
      have := hi i
      omega
    · exact l
    · have := Nat.mul_le_mul_left m (show j.val + 1 ≤ i.val from l)
      have := lo i
      have := hi j
      omega
  have := Fintype.card_le_of_injective (fun i ↦ (⟨f i,hf i⟩ : D))
    (fun _ _ e ↦ inj (congrArg Subtype.val e))
  simp at this
  omega

private structure zeroLabelFenceFromRootedWall_aux_sector (p : Parameters G) (Q r w : ℕ)
    (A : Finset (Atom V (2*Q) Q)) where
  l : ℕ
  b : ℕ
  even : l % 2 = 0
  left : 0 < l
  right : l + r < Q
  low : p.cL ≤ b
  high : b + w + p.cL ≤ Q
  rows : ∀ a ∈ A, ∀ i ∈ incident Prod.fst a, i.val < l ∨ l + r ≤ i.val
  cols : ∀ a ∈ A, ∀ j ∈ incident Prod.snd a, j.val < b ∨ b + w ≤ j.val

/-- Reserve a rectangular sector whose row and column margins avoid the marked atoms. -/
private theorem zeroLabelFenceFromRootedWall_aux_select (p : Parameters G) (A : Finset (Atom V (2*Q) Q))
    (ha : A.card ≤ 4*p.M) (size : 2*p.cL + (10*p.M+10) *
      max (r+1+2*p.cL) (w+2*p.cL) ≤ Q) : Nonempty (zeroLabelFenceFromRootedWall_aux_sector p Q r w A) := by
  let m := max (r+1+2*p.cL) (w+2*p.cL)
  let n := 10*p.M+10
  have hl : 100 ≤ p.cL := by unfold Parameters.cL; omega
  have hm : r+1+2*p.cL ≤ m := le_max_left _ _
  have hw : w+2*p.cL ≤ m := le_max_right _ _
  have bound (k : Fin n) : 2*p.cL + m*(k.val+1) ≤ Q := by
    apply le_trans _ size
    rw [mul_comm (10*p.M+10)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ k.isLt) _
  have pick {d : ℕ} (c : Cell (2*Q) Q → Fin d) (s : ℕ) :
      ∃ k : Fin n, ∀ a ∈ A, ∀ i ∈ incident c a, i.val < s+m*k.val ∨
        s+m*(k.val+1) ≤ i.val := by
    let D := A.image (fun a ↦ (c a.src).val) ∪ A.image (fun a ↦ (c a.dst).val)
    have bd : D.card < n := by
      exact (Finset.card_union_le _ _).trans_lt
        ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_lt
          (by unfold n; omega))
    obtain ⟨k,h⟩ := zeroLabelFenceFromRootedWall_aux_block (m := m) D bd s
    refine ⟨k,fun a ha i hi ↦ h i.val ?_⟩
    rcases hi with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,congrArg Fin.val h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a,ha,congrArg Fin.val (Set.mem_singleton_iff.mp h).symm⟩)
  obtain ⟨k,hk⟩ := pick Prod.fst 0
  obtain ⟨t,ht⟩ := pick Prod.snd p.cL
  let l := m*k.val + p.cL + (m*k.val+p.cL)%2
  let b := p.cL + m*t.val + p.cL
  have ek := bound k
  have et := bound t
  rw [Nat.mul_succ] at ek et
  refine ⟨⟨l,b,by unfold l; omega,by unfold l; omega,by unfold l; omega,
    by unfold b; omega,by unfold b; omega,?_,?_⟩⟩
  · intro a ha i hi
    have h := hk a ha i hi
    rw [Nat.mul_succ] at h
    unfold l; omega
  · intro a ha j hj
    have h := ht a ha j hj
    rw [Nat.mul_succ] at h
    unfold b; omega

variable {A : Finset (Atom V (2*Q) Q)}

private def zeroLabelFenceFromRootedWall_aux_inside (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A) : Set (Cell (2*Q) Q) :=
  {z | D.l ≤ z.1.val ∧ z.1.val < D.l+r ∧ D.b ≤ z.2.val ∧ z.2.val < D.b+w}

private theorem zeroLabelFenceFromRootedWall_aux_copy (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A) (W : Wall Ξ Q)
    (hr : 0 < r) (hw : 0 < w) :
    ∃ (F : Alternating Ξ r w) (j : Fin w ↪ Fin Q),
      F.states Set.univ ⊆ W.states (zeroLabelFenceFromRootedWall_aux_inside D) ∧ F.arcs Set.univ ⊆ W.arcs Set.univ ∧
      ∀ i k, F.ξ (i,k) = W.ξ (⟨D.l + i.val,by have := D.right; omega⟩, j k) ∧
        (j k).val = D.b + k.val := by
  let j : Fin w ↪ Fin Q := ⟨fun k ↦ ⟨D.b+k.val,by have := D.high; omega⟩,by
    intro k v eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  let f (u : Cell r w) : Cell (2*Q) Q :=
    (⟨D.l+u.1.val,by have := D.right; omega⟩, j u.2)
  have mem (u) : f u ∈ zeroLabelFenceFromRootedWall_aux_inside D := by
    change D.l ≤ D.l+u.1.val ∧ D.l+u.1.val < D.l+r ∧
      D.b ≤ D.b+u.2.val ∧ D.b+u.2.val < D.b+w
    omega
  have inj : Function.Injective f := by
    intro u v eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val a))) (j.injective b)
  have adj (d : Gap .fence r w) :
      Across (f d.src) (f d.dst) ∨ Down .wall (f d.src) (f d.dst) := by
    rcases d.follows with ⟨e,h⟩ | ⟨e,h | ⟨h,_⟩⟩
    · left
      refine ⟨Fin.ext (congrArg (D.l + ·) (congrArg Fin.val e)),?_⟩
      change if (D.l+d.src.1.val)%2 = 0 then D.b+d.src.2.val+1 = D.b+d.dst.2.val
        else D.b+d.dst.2.val+1 = D.b+d.src.2.val
      have := D.even
      split_ifs at * <;> omega
    · exact .inr ⟨congrArg j e,.inl (show D.l+d.src.1.val+1 = D.l+d.dst.1.val by omega)⟩
    · cases h
  let g (d : Gap .fence r w) : Gap .wall (2*Q) Q := ⟨_,_,adj d⟩
  have gi : Function.Injective g := by
    rintro ⟨u,v,a⟩ ⟨u',v',b⟩ eq
    obtain ⟨s,t⟩ := Gap.mk.inj eq
    rw [Gap.mk.injEq]
    exact ⟨inj s, inj t⟩
  let F : Alternating Ξ r w := {
    rows := hr
    cols := hw
    dimensions := by simp
    ξ := W.ξ ∘ f
    gap := W.gap ∘ g
    crossings := fun u ↦ W.crossings _
    split := by simp
    apart := fun _ _ h ↦ W.apart (inj.ne h)
    links := fun d ↦ W.links (g d)
    fresh := fun d u ↦ W.fresh _ _
    separate := fun _ _ h ↦ W.separate (gi.ne h) }
  refine ⟨F,j,?_,?_,fun _ _ ↦ ⟨rfl,rfl⟩⟩
  · rintro x (⟨u,_,h⟩ | ⟨d,_,_,h⟩)
    · exact .inl ⟨f u,mem u,h⟩
    · exact .inr ⟨g d,mem _,mem _,h⟩
  · rintro x (⟨u,_,h⟩ | ⟨d,_,_,h⟩)
    · exact .inl ⟨f u,Set.mem_univ _,h⟩
    · exact .inr ⟨g d,Set.mem_univ _,Set.mem_univ _,h⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}

private theorem zeroLabelFenceFromRootedWall_aux_trim {w' : ℕ} {F₀ : Alternating Ξ r w'} {F : Alternating Ξ r w}
    {j : Fin w ↪o Fin w'} (h : Trimmed F₀ j F) :
    F.states Set.univ ⊆ F₀.states Set.univ ∧ F.arcs Set.univ ⊆ F₀.arcs Set.univ := by
  have sub : F.arcs Set.univ ⊆ F₀.arcs Set.univ := by
    have mono (S : Set (Cell r w')) : F₀.arcs S ⊆ F₀.arcs Set.univ := by
      rintro a (⟨u,_,ha⟩ | ⟨d,_,_,ha⟩)
      · exact .inl ⟨u,trivial,ha⟩
      · exact .inr ⟨d,trivial,trivial,ha⟩
    rintro a (⟨u,_,ha⟩ | ⟨d,_,_,ha⟩)
    · exact mono _ (h.2.1 u.1 (.inl ⟨u,rfl,ha⟩))
    · rcases d.follows with e | e
      · exact mono _ (h.2.1 d.src.1 (.inr ⟨d,rfl,e.1.symm,ha⟩))
      · exact mono _ (h.2.2 d.src.2 (.inr ⟨d,rfl,e.1.symm,ha⟩))
  refine ⟨?_,sub⟩
  rintro x (⟨⟨i,k⟩,_,hx⟩ | ⟨d,_,_,hx⟩)
  · rw [h.1] at hx
    exact .inl ⟨_,trivial,hx⟩
  rcases List.mem_cons.mp hx with e | hx
  · rw [e,(F.links d).2.2.1,show F.ξ d.src = _ from h.1 d.src.1 d.src.2]
    exact .inl ⟨_,trivial,marking_aux_finish _⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rcases sub (.inr ⟨d,trivial,trivial,ha⟩) with ⟨u,_,h⟩ | ⟨e,_,_,h⟩
  · exact .inl ⟨u,trivial,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,h,rfl⟩)⟩
  · exact .inr ⟨e,trivial,trivial,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,h,rfl⟩)⟩

private theorem zeroLabelFenceFromRootedWall_aux_ends {F : Alternating Ξ r w} {O : Fence.Box} {B : Buffers p r}
    (valid : O.Valid B w) (k : Fin w) :
    (top F k).1 ∉ forbidden F O ∧ (bottom F k).1 ∉ forbidden F O := by
  have pos : 1 ≤ p.cL := by unfold Parameters.cL; omega
  have safe (i : Fin r) (hi : i.val = 0 ∨ i.val+1 = r) {v : V}
      (hv : v = (F.ξ (i,k)).start.1 ∨ v = (F.ξ (i,k)).finish.1) :
      v ∉ forbidden F O := by
    intro h
    obtain ⟨_,a,ha,mem,hit⟩ := zeroLabelFenceFromRootedWall_aux_forbidden h
    have nail : (⟨(i,k),(i,k),{v}⟩ : Atom V r w) ∈ F.atoms := by
      refine ⟨Set.singleton_nonempty _,.inl ⟨(i,k),?_⟩⟩
      rcases hv with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    rw [marking_aux_partition ha nail mem rfl] at hit
    have h₁ : O.i₀ ≤ i.val ∧ i.val < O.i₁ := (hit.elim id id).1
    unfold Fence.Box.Valid at valid
    omega
  exact ⟨safe _ (.inl rfl) (.inl rfl),
    safe _ (.inr (Nat.sub_add_cancel F.rows)) (.inr rfl)⟩

private theorem zeroLabelFenceFromRootedWall_aux_standard (p : Parameters G) (B : Buffers p r)
    (hB : B.upper = p.cL) (hB' : B.lower = p.cL)
    (rows : 3*p.cL*p.cN+2*p.cL ≤ r) (cols : 3*p.cL*p.cN ≤ w) :
    Separated p (standardBox p p.cL) ∧ ∀ k, (standardBox p p.cL k).Valid B w := by
  have gap (k l : Fin p.cN) (ne : k ≠ l) :
      3*p.cL*k.val + 3*p.cL ≤ 3*p.cL*l.val ∨ 3*p.cL*l.val + 3*p.cL ≤ 3*p.cL*k.val := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact .inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
    · exact .inr (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
  constructor
  · constructor <;> intro k l ne <;> apply Set.disjoint_left.mpr <;>
      intro x hx hy <;> have := gap k l <;>
      simp only [Set.mem_Ico,standardBox] at hx hy <;> omega
  · intro k
    have h := Nat.mul_le_mul_left (3*p.cL) (show k.val+1 ≤ p.cN from k.isLt)
    rw [Nat.mul_succ] at h
    simp only [Fence.Box.Valid,standardBox,hB,hB']
    omega

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}
  {A : Finset (Atom V (2*Q) Q)}

private theorem zeroLabelFenceFromRootedWall_aux_avoid {S T : Set (Cell r w)} (d : Disjoint S T)
    (h : zeroLabelFenceFromRootedWall_aux_safe F Y S) {B : Set V} (b : B ⊆ Prod.fst '' F.states T) :
    zeroLabelFenceFromRootedWall_aux_safe F (Y ∪ B) S := by
  intro x hx hx'
  obtain ⟨y,hy,e⟩ := b (hx'.resolve_left (h _ hx))
  obtain ⟨a,ha,sa,_,ma⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hx
  obtain ⟨c,hc,tc,_,mc⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hy
  have eq := marking_aux_partition ha hc ma (by rw [← e]; exact mc)
  exact Set.disjoint_left.mp d sa (by rw [eq]; exact tc)

private theorem zeroLabelFenceFromRootedWall_aux_outGap {S : Set (Cell r w)} {B : Set V}
    (b : B ⊆ Prod.fst '' F.states S) {d : Gap shape r w}
    (out : d.src ∉ S ∨ d.dst ∉ S) (safe : Survives (F.gap d).toWalk Y)
    (s : (F.ξ d.src).finish.1 ∉ B) (t : (F.ξ d.dst).start.1 ∉ B) :
    Reaches H (Y ∪ B) (F.ξ d.src).finish (F.ξ d.dst).start := by
  refine ⟨(F.gap d).toWalk,(F.links d).2.2.1,(F.links d).2.2.2,?_⟩
  intro x hx hx'
  have mem := hx'.resolve_left (safe _ hx)
  have hi : x ∈ interior (F.gap d) := by
    refine ⟨hx,?_⟩
    rintro (h|h)
    · rw [h,(F.links d).2.2.1] at mem; exact s mem
    · rw [Set.mem_singleton_iff.mp h,(F.links d).2.2.2] at mem; exact t mem
  obtain ⟨y,hy,e⟩ := b mem
  obtain ⟨a,ha,sa,ta,ma⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hy
  have hm : y.1 ∈ Prod.fst '' interior (F.gap d) := ⟨x,hi,e.symm⟩
  have eq := marking_aux_partition ha
    (show (⟨d.src,d.dst,_⟩ : Atom V r w) ∈ F.atoms from ⟨⟨_,hm⟩,.inr ⟨d,rfl⟩⟩) ma hm
  rw [eq] at sa ta
  exact out.elim (· sa) (· ta)

/-- Follow the complementary part of a parent ring on either side of a far spoke. -/
private theorem zeroLabelFenceFromRootedWall_aux_access (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A) {B : Set V}
    (sub : B ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D))
    {j : Fin Q} (safe : zeroLabelFenceFromRootedWall_aux_safe W Y {u | u.2 = j})
    {s t : Fin (2*Q)} (hs : s.val + 1 = D.l+r) (ht : t.val = D.l)
    (ns : (W.ξ (s,j)).finish.1 ∉ B) (nt : (W.ξ (t,j)).start.1 ∉ B)
    (i : Fin (2*Q)) (far : Q ≤ i.val) :
    Reaches H (Y ∪ B) (W.ξ (s,j)).finish (W.ξ (i,j)).start ∧
      Reaches H (Y ∪ B) (W.ξ (i,j)).finish (W.ξ (t,j)).start := by
  have left := D.left
  have right := D.right
  let a : Fin (2*Q) := ⟨D.l+r,by omega⟩
  let b : Fin (2*Q) := ⟨D.l-1,by omega⟩
  let u : Fin (2*Q) := ⟨0,W.rows⟩
  let v : Fin (2*Q) := ⟨2*Q-1, Nat.sub_lt W.rows Nat.one_pos⟩
  let R := {z : Cell (2*Q) Q | z.2 = j ∧ (z.1.val < D.l ∨ D.l+r ≤ z.1.val)}
  have free : zeroLabelFenceFromRootedWall_aux_safe W (Y ∪ B) R := by
    refine zeroLabelFenceFromRootedWall_aux_avoid (Set.disjoint_left.mpr ?_) ?_ sub
    · rintro z ⟨_,h⟩ ⟨h₁,h₂,_⟩
      omega
    · rintro x (⟨z,h,hx⟩|⟨d,h,k,hx⟩)
      · exact safe _ (.inl ⟨z,h.1,hx⟩)
      · exact safe _ (.inr ⟨d,h.1,k.1,hx⟩)
  have ma : (a,j) ∈ R := ⟨rfl,.inr le_rfl⟩
  have mb : (b,j) ∈ R := ⟨rfl,.inl (Nat.sub_lt left Nat.one_pos)⟩
  have mu : (u,j) ∈ R := ⟨rfl,.inl left⟩
  have mv : (v,j) ∈ R := ⟨rfl,.inr (show D.l+r ≤ 2*Q-1 by omega)⟩
  let d : Gap .wall (2*Q) Q := ⟨(s,j),(a,j),.inr ⟨rfl,.inl hs⟩⟩
  let e : Gap .wall (2*Q) Q := ⟨(b,j),(t,j),.inr ⟨rfl,.inl
    ((Nat.sub_add_cancel left).trans ht.symm)⟩⟩
  have g : ∀ d : Gap .wall (2*Q) Q, d.src.2 = j → d.dst.2 = j →
      Survives (W.gap d).toWalk Y := fun d h k _ hx ↦ safe _ (.inr ⟨d,h,k,hx⟩)
  have start := zeroLabelFenceFromRootedWall_aux_outGap (d := d) sub (.inr fun h ↦ (lt_irrefl _ h.2.1))
    (g d rfl rfl) ns (fun h ↦ free _ (.inl ⟨_,ma,List.mem_cons_self⟩) (.inr h))
  have stop := zeroLabelFenceFromRootedWall_aux_outGap (d := e) sub (.inl fun h ↦ (Nat.not_le_of_gt (Nat.sub_lt left
    Nat.one_pos)) h.1) (g e rfl rfl)
    (fun h ↦ free _ (.inl ⟨_,mb,marking_aux_finish _⟩) (.inr h)) nt
  have wrap := zeroLabelFenceFromRootedWall_aux_gap free mv mu
    (.inr ⟨rfl,.inr ⟨rfl,Nat.sub_add_cancel W.rows,rfl⟩⟩)
  have first := zeroLabelFenceFromRootedWall_aux_along free j a i (right.le.trans far)
    (fun z l _ ↦ ⟨rfl,.inr l⟩)
  have last := zeroLabelFenceFromRootedWall_aux_along free j i v (show i.val ≤ 2*Q-1 by omega)
    (fun z l _ ↦ ⟨rfl,.inr ((right.le.trans far).trans l)⟩)
  have endseg := zeroLabelFenceFromRootedWall_aux_ringSeg free j u b (Nat.zero_le _)
    (fun z _ h ↦ ⟨rfl,.inl (lt_of_le_of_lt (show z.val ≤ D.l-1 from h) (Nat.sub_lt left Nat.one_pos))⟩)
  exact ⟨zeroLabelFenceFromRootedWall_aux_join start first.1,zeroLabelFenceFromRootedWall_aux_join last.2 (zeroLabelFenceFromRootedWall_aux_join wrap (zeroLabelFenceFromRootedWall_aux_join endseg stop))⟩

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}
  {A : Finset (Atom V (2*Q) Q)}

private def zeroLabelFenceFromRootedWall_aux_gate (W : Wall Ξ Q) (Y : Set V) (x y : State V) (u : Cell (2*Q) Q) :=
  Reaches H Y x (W.ξ u).start ∧ Reaches H Y (W.ξ u).finish y

private theorem zeroLabelFenceFromRootedWall_aux_outer (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A) {B : Set V}
    (sub : B ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D))
    {X : Finset V} (size : 2*(X.card+1) ≤ Q) {j : Fin Q}
    (access : ∀ i : Fin (2*Q), Q ≤ i.val →
      Reaches H (↑X ∪ B) x (W.ξ (i,j)).start ∧ Reaches H (↑X ∪ B) (W.ξ (i,j)).finish y)
    (k : Fin Q) (out : k.val < D.b ∨ D.b+w ≤ k.val)
    (clean : zeroLabelFenceFromRootedWall_aux_safe W X {u | u.2 = k}) (z : Fin (2*Q)) :
    zeroLabelFenceFromRootedWall_aux_gate W (↑X ∪ B) x y (z,k) := by
  have sk : zeroLabelFenceFromRootedWall_aux_safe W (↑X ∪ B) {u | u.2 = k} := by
    apply zeroLabelFenceFromRootedWall_aux_avoid _ clean sub
    apply Set.disjoint_left.mpr
    rintro u (h : u.2 = k) ⟨_,_,l,t⟩
    omega
  have far (l m : Fin Q) : ∃ i : Fin (2*Q), Q ≤ i.val ∧
      Reaches H (↑X ∪ B) (W.ξ (i,l)).start (W.ξ (i,m)).finish := by
    obtain ⟨i,hi,safe,dir⟩ := zeroLabelFenceFromRootedWall_aux_far W X size l m
    have si : zeroLabelFenceFromRootedWall_aux_safe W (↑X ∪ B) {u | u.1 = i} := by
      apply zeroLabelFenceFromRootedWall_aux_avoid _ safe sub
      apply Set.disjoint_left.mpr
      rintro u (h : u.1 = i) ⟨_,t,_⟩
      have := D.right
      omega
    exact ⟨i,hi,(zeroLabelFenceFromRootedWall_aux_spoke si i l m dir (fun _ _ _ ↦ rfl)).1⟩
  obtain ⟨i,hi,go⟩ := far j k
  obtain ⟨i',hi',back⟩ := far k j
  exact ⟨zeroLabelFenceFromRootedWall_aux_join (access i hi).1 (zeroLabelFenceFromRootedWall_aux_join go (zeroLabelFenceFromRootedWall_aux_ring k sk i z)),
    zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_ring k sk z i') (zeroLabelFenceFromRootedWall_aux_join back (access i' hi').2)⟩

private theorem zeroLabelFenceFromRootedWall_aux_extreme (W : Wall Ξ Q) {X : Finset V} (size : X.card < p.cL)
    (room : 2*p.cL ≤ Q) :
    ∃ a b : Fin Q, a.val < p.cL ∧ Q ≤ b.val+p.cL ∧
      zeroLabelFenceFromRootedWall_aux_safe W X {u | u.2 = a} ∧ zeroLabelFenceFromRootedWall_aux_safe W X {u | u.2 = b} := by
  have pick (l) (hl : l + p.cL ≤ Q) :
      ∃ j : Fin Q, l ≤ j.val ∧ j.val < l+p.cL ∧ zeroLabelFenceFromRootedWall_aux_safe W X {u | u.2 = j} := by
    let e (t : Fin p.cL) : Fin Q := ⟨l+t.val,by omega⟩
    obtain ⟨t,h⟩ := zeroLabelFenceFromRootedWall_aux_spare X size (fun i ↦ {u | u.2 = e i}) (by
      intro i j ne
      exact Set.disjoint_left.mpr fun _ a b ↦ ne (Fin.ext
        (Nat.add_left_cancel (congrArg Fin.val (Eq.trans (Eq.symm a) b : e i = e j))))) W
    exact ⟨e t,Nat.le_add_right ..,Nat.add_lt_add_left t.isLt _,h⟩
  obtain ⟨a,_,ha,sa⟩ := pick 0 (by omega)
  obtain ⟨b,hb,_,sb⟩ := pick (Q-p.cL) (by omega)
  exact ⟨a,b,by omega,by omega,sa,sb⟩

private theorem zeroLabelFenceFromRootedWall_aux_contact (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A) {B : Set V}
    (sub : B ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D))
    {X : Finset V} (size : X.card < p.cL) (room : 2*p.cL ≤ Q) {j : Fin Q}
    (access : ∀ i : Fin (2*Q), Q ≤ i.val →
      Reaches H (↑X ∪ B) x (W.ξ (i,j)).start ∧ Reaches H (↑X ∪ B) (W.ξ (i,j)).finish y)
    (u : Cell (2*Q) Q) (mid : p.cL ≤ u.2.val ∧ u.2.val+p.cL < Q)
    (oi : u.1.val < D.l ∨ D.l+r ≤ u.1.val) (oj : u.2.val < D.b ∨ D.b+w ≤ u.2.val)
    (cl : u.1 ∉ dirty W X Prod.fst ∨ u.2 ∉ dirty W X Prod.snd) :
    zeroLabelFenceFromRootedWall_aux_gate W (↑X ∪ B) x y u := by
  have outer := zeroLabelFenceFromRootedWall_aux_outer D sub (X := X) (by omega) access
  rcases cl with row | col
  · obtain ⟨a,b,l,h,sa,sb⟩ := zeroLabelFenceFromRootedWall_aux_extreme W size room
    have ga := outer a (.inl (l.trans_le D.low)) sa u.1
    have gb := outer b (.inr (by have := D.high; omega)) sb u.1
    have sr : zeroLabelFenceFromRootedWall_aux_safe W (↑X ∪ B) {z | z.1 = u.1} := by
      refine zeroLabelFenceFromRootedWall_aux_avoid ?_ (damage_aux_clean W X Prod.fst _ row).2 sub
      apply Set.disjoint_left.mpr
      rintro z (e : z.1 = u.1) ⟨h,k,_⟩
      omega
    have line (c d : Fin Q) (dir : if u.1.val % 2 = 0 then c ≤ d else d ≤ c) :=
      (zeroLabelFenceFromRootedWall_aux_spoke sr u.1 c d dir (fun _ _ _ ↦ rfl)).2
    by_cases even : u.1.val % 2 = 0
    · exact ⟨zeroLabelFenceFromRootedWall_aux_join ga.1 (line a u.2 (by rw [ite_eq_left even]; omega)).1,
        zeroLabelFenceFromRootedWall_aux_join (line u.2 b (by rw [ite_eq_left even]; omega)).2 gb.2⟩
    · exact ⟨zeroLabelFenceFromRootedWall_aux_join gb.1 (line b u.2 (by rw [ite_eq_right even]; omega)).1,
        zeroLabelFenceFromRootedWall_aux_join (line u.2 a (by rw [ite_eq_right even]; omega)).2 ga.2⟩
  · exact outer u.2 oj (damage_aux_clean W X Prod.snd _ col).2 u.1

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}
  {A : Finset (Atom V (2*Q) Q)}

private theorem zeroLabelFenceFromRootedWall_aux_near {a : Atom V (2*Q) Q} (ha : a ∈ W.atoms)
    {X : Finset V} (free : ¬ Spoiled W X a) (u) (hu : u ∈ ({a.src,a.dst} : Set _)) :
    u.1 ∉ dirty W X Prod.fst ∨ u.2 ∉ dirty W X Prod.snd := by
  by_contra! h
  apply free
  refine ⟨⟨u.1,h.1,?_⟩,⟨u.2,h.2,?_⟩⟩
  · simp only [horizontalDistance, ↓reduceIte, Nat.dist]
    rcases hu with rfl|h
    · simp
    rw [Set.mem_singleton_iff.mp h]
    rcases ha.2 with ⟨z,rfl|rfl|rfl⟩ | ⟨d,rfl⟩ <;> dsimp
    all_goals simp
    rcases d.follows with ⟨e,_⟩ | ⟨_,e|⟨_,e,k⟩⟩ <;> omega
  · rcases hu with rfl|h
    · simp
    rw [Set.mem_singleton_iff.mp h]
    rcases ha.2 with ⟨z,rfl|rfl|rfl⟩ | ⟨d,rfl⟩ <;> dsimp
    all_goals try simp
    unfold Nat.dist
    rcases d.follows with ⟨_,e⟩ | ⟨e,_⟩
    · split at e <;> omega
    · omega

private theorem zeroLabelFenceFromRootedWall_aux_endpoint (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A) {B : Set V}
    (sub : B ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D))
    {X : Finset V} (size : X.card < p.cL) (room : 2*p.cL ≤ Q) {j : Fin Q}
    (access : ∀ i : Fin (2*Q), Q ≤ i.val →
      Reaches H (↑X ∪ B) x (W.ξ (i,j)).start ∧ Reaches H (↑X ∪ B) (W.ξ (i,j)).finish y)
    {a : Atom V (2*Q) Q} (ha : a ∈ markingAtoms W (Zone.middle (p := p)))
    (marked : a ∈ A) (free : ¬ Spoiled W X a) (hz : z ∈ Ξ.states) (mem : z.1 ∈ a.vertices) :
    Reaches H (↑X ∪ B) x z ∧ Reaches H (↑X ∪ B) z y := by
  let S : Set (Cell (2*Q) Q) := {a.src,a.dst}
  have loc (u) (hu : u ∈ S) : u.1.val < D.l ∨ D.l+r ≤ u.1.val := by
    apply D.rows a marked
    rcases hu with rfl|h
    · exact .inl rfl
    · exact .inr (congrArg Prod.fst (Set.mem_singleton_iff.mp h))
  have gate (u) (hu : u ∈ S) : zeroLabelFenceFromRootedWall_aux_gate W (↑X ∪ B) x y u := by
    refine zeroLabelFenceFromRootedWall_aux_contact D sub size room access u ?_ (loc _ hu) ?_ (zeroLabelFenceFromRootedWall_aux_near ha.1 free u hu)
    · rcases hu with rfl|h
      · exact ha.2.1
      · rw [Set.mem_singleton_iff.mp h]; exact ha.2.2
    · apply D.cols a marked
      rcases hu with rfl|h
      · exact .inl rfl
      · exact .inr (congrArg Prod.snd (Set.mem_singleton_iff.mp h))
  have safe : zeroLabelFenceFromRootedWall_aux_safe W (↑X ∪ B) S := by
    refine zeroLabelFenceFromRootedWall_aux_avoid ?_ ?_ sub
    · apply Set.disjoint_left.mpr
      rintro u hu ⟨l,t,_⟩
      have := loc u hu
      omega
    · intro t ht del
      obtain ⟨b,hb,hs,_,hm⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom W ht
      rcases zeroLabelFenceFromRootedWall_aux_near ha.1 free _ hs with h|h <;>
        exact h ⟨b,hb,⟨_,hm,del⟩,.inl rfl⟩
  have hs : a.src ∈ S := .inl rfl
  have ht : a.dst ∈ S := .inr rfl
  have gs := gate _ hs
  have gt := gate _ ht
  obtain ⟨t,ht',he,orig⟩ := marking_aux_origin ha.1 mem
  have et := Ξ.one ht' hz he
  subst t
  rcases orig with ⟨u,hu,h⟩|⟨d,hd,h⟩
  · subst a
    obtain ⟨l,k⟩ := zeroLabelFenceFromRootedWall_aux_slice (W.ξ u).follows (Y := ↑X ∪ B)
      (fun _ hx ↦ safe _ (.inl ⟨u,hs,hx⟩)) hu
    exact ⟨zeroLabelFenceFromRootedWall_aux_join gs.1 l,zeroLabelFenceFromRootedWall_aux_join k gs.2⟩
  · subst a
    obtain ⟨l,k⟩ := zeroLabelFenceFromRootedWall_aux_slice (W.gap d).follows (Y := ↑X ∪ B)
      (fun _ hx ↦ safe _ (.inr ⟨d,hs,ht,hx⟩)) hd.1
    rw [(W.links d).2.2.1] at l
    rw [(W.links d).2.2.2] at k
    exact ⟨zeroLabelFenceFromRootedWall_aux_join gs.1 (zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_cross safe hs) l),
      zeroLabelFenceFromRootedWall_aux_join k (zeroLabelFenceFromRootedWall_aux_join (zeroLabelFenceFromRootedWall_aux_cross safe ht) gt.2)⟩

private theorem zeroLabelFenceFromRootedWall_aux_avoidPiece (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w A)
    {B : Set V} (sub : B ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D))
    {M : Walk (cover H)} (cov : ∀ x ∈ M.verts,
      ∀ a ∈ markingAtoms W (Zone.middle (p := p)), x.1 ∈ a.vertices → a ∈ A) :
    Survives M B := by
  intro x hx h
  obtain ⟨y,hy,eq⟩ := sub h
  obtain ⟨a,ha,hs,ht,hm⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom W hy
  have mid (u) (hu : u ∈ zeroLabelFenceFromRootedWall_aux_inside D) : (Zone.middle (p := p) (r := 2*Q)).Contains u := by
    change p.cL ≤ u.2.val ∧ u.2.val+p.cL < Q
    have := D.low
    have := D.high
    unfold zeroLabelFenceFromRootedWall_aux_inside at hu
    simp only [Set.mem_ofPred_eq] at hu
    omega
  have m := cov _ hx a ⟨ha,mid _ hs,mid _ ht⟩ (eq ▸ hm)
  have := D.rows a m a.src.1 (.inl rfl)
  exact this.elim (fun h ↦ h.not_ge hs.1) (fun h ↦ h.not_gt hs.2.1)

end

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {W : Wall Ξ Q}
  {shape : Shape} {F : Grid Ξ shape r w}
  {A : Finset (Atom V (2*Q) Q)}

private theorem zeroLabelFenceFromRootedWall_aux_mateMember {a : Atom V r w} (ha : a ∈ F.atoms)
    (mem : z.1 ∈ a.vertices) (hn : z ∉ Ξ.states) : mate z ∈ Ξ.states := by
  obtain ⟨t,ht,he,_⟩ := marking_aux_origin ha mem
  have s : -z.2 = t.2 := by
    have ne : z.2 ≠ t.2 := fun eq ↦ hn ((Prod.ext he.symm eq : z = t).symm ▸ ht)
    rcases Int.units_eq_one_or z.2 with h | h <;>
      rcases Int.units_eq_one_or t.2 with k | k <;> simp_all
  rwa [show mate z = t from Prod.ext he.symm s]

private theorem zeroLabelFenceFromRootedWall_aux_pieceEnds {U M : Walk (cover H)} {Z : Zone p r shape}
    (piece : Piece (markingAtoms F Z) U M) :
    (∃ a ∈ markingAtoms F Z, M.start.1 ∈ a.vertices) ∧
    (∃ a ∈ markingAtoms F Z, M.finish.1 ∈ a.vertices) := by
  obtain ⟨i,j,⟨x,hx,ha⟩,⟨y,hy,hb⟩,_,hs,ht,_⟩ := piece
  rw [hs] at hx
  rw [ht] at hy
  exact ⟨Option.some.inj hx ▸ ha,Option.some.inj hy ▸ hb⟩

private theorem zeroLabelFenceFromRootedWall_aux_switches [Fintype V] [Fintype E] (p : Parameters G)
    (hH : Loopless H) (L : Fin 2 → WalkFamily W (Zone.middle (p := p)))
    (rules : ∀ d, Rule (L d) (fun M ↦ zeroLabelFenceFromRootedWall_aux_side Ξ d M.start ∧ ¬ zeroLabelFenceFromRootedWall_aux_side Ξ d M.finish))
    (sz : ∀ d, p.P ≤ (L d).size)
    (M : Marking L (fun d N ↦ zeroLabelFenceFromRootedWall_aux_side Ξ d N.start ∧ ¬ zeroLabelFenceFromRootedWall_aux_side Ξ d N.finish))
    (D : zeroLabelFenceFromRootedWall_aux_sector p Q r w M.marked) {B : Set V}
    (sub : B ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D))
    {X : Finset V} (small : X.card ≤ p.m) (room : 2*p.cL ≤ Q) {j : Fin Q}
    (access : ∀ i : Fin (2*Q), Q ≤ i.val →
      Reaches H (↑X ∪ B) x (W.ξ (i,j)).start ∧ Reaches H (↑X ∪ B) (W.ξ (i,j)).finish y) :
    Reaches H (↑X ∪ B) x (mate x) ∧ Reaches H (↑X ∪ B) (mate y) y := by
  have ht : 2 ≤ p.T := by unfold Parameters.T; omega
  have size : X.card < p.cL := by unfold Parameters.cL; omega
  have find := (damage p H hH Ξ W .middle 2 ht L _ rules sz M X small).2.2.2.2.2
  let good (u : State V) := Reaches H (↑X ∪ B) x u ∧ Reaches H (↑X ∪ B) u y
  have each (d : Fin 2) :
      ∃ u v, Reaches H (↑X ∪ B) u v ∧ zeroLabelFenceFromRootedWall_aux_side Ξ d u ∧ ¬ zeroLabelFenceFromRootedWall_aux_side Ξ d v ∧
        (∀ z, z = u ∨ z = v → (z ∈ Ξ.states → good z) ∧ (z ∉ Ξ.states → good (mate z))) := by
    obtain ⟨k,safe,free⟩ := find d
    have cov := M.covered d k
    have avoid := zeroLabelFenceFromRootedWall_aux_avoidPiece D sub cov
    have ⟨s,t⟩ := M.property d k
    refine ⟨_,_,⟨M.η d k,rfl,rfl,fun z hz h ↦ h.elim (safe z hz) (avoid z hz)⟩,s,t,?_⟩
    intro z hz
    obtain ⟨l,m⟩ := zeroLabelFenceFromRootedWall_aux_pieceEnds (M.piece d k)
    have ex : ∃ a ∈ markingAtoms W (Zone.middle (p := p)), z.1 ∈ a.vertices := hz.elim
      (fun h ↦ h.symm ▸ l) (fun h ↦ h.symm ▸ m)
    obtain ⟨a,ha,hz'⟩ := ex
    have mem : z ∈ (M.η d k).verts := by
      rcases hz with rfl|rfl
      · exact List.mem_cons_self
      · exact List.mem_of_getElem? (marking_aux_last (M.η d k).follows)
    have endpt : EndAtom (M.η d k) a := by
      rcases hz with rfl | rfl
      · exact .inl hz'
      · exact .inr hz'
    have use (v : State V) (hv : v ∈ Ξ.states) (e : v.1 = z.1) : good v :=
      zeroLabelFenceFromRootedWall_aux_endpoint D sub size room access ha (cov z mem a ha hz') (free a ha.1 endpt)
        hv (e.symm ▸ hz')
    exact ⟨fun h ↦ use _ h rfl,fun h ↦ use _ (zeroLabelFenceFromRootedWall_aux_mateMember ha.1 hz' h) rfl⟩
  constructor
  · obtain ⟨u,v,path,a,b,ok⟩ := each 0
    simp only [zeroLabelFenceFromRootedWall_aux_side, iff_true] at a b
    have back := zeroLabelFenceFromRootedWall_aux_reverse (ok v (.inr rfl) |>.2 b).1
    rw [show mate (mate v) = v by simp [mate]] at back
    exact zeroLabelFenceFromRootedWall_aux_join ((ok u (.inl rfl)).1 a).1 (zeroLabelFenceFromRootedWall_aux_join path back)
  · obtain ⟨u,v,path,a,b,ok⟩ := each 1
    simp [zeroLabelFenceFromRootedWall_aux_side] at a b
    have back := zeroLabelFenceFromRootedWall_aux_reverse (ok u (.inl rfl) |>.2 a).2
    rw [show mate (mate u) = u by simp [mate]] at back
    exact zeroLabelFenceFromRootedWall_aux_join back (zeroLabelFenceFromRootedWall_aux_join path ((ok v (.inr rfl)).1 b).2)

end

/-- Lemma J.5 (Zero-label fence from a rooted wall). After a shift the given
rooted subdivision contains a zero-label fence with 2a rows, w columns and
buffers of c_L rows. It has the nail property up to P and every one of its
c_N standard boxes is usable. -/
theorem zeroLabelFenceFromRootedWall (p : Parameters G) (a w Q : ℕ)
    (ha : 3 * p.cL * p.cN + 2 * p.cL ≤ 2 * a) (hw : max (p.P + 1) (3 * p.cL * p.cN) ≤ w)
    (hQ : p.wallOrder a w ≤ Q) (H : SignedGraph V E) (hH : Loopless H) (γ : E → G)
    (Ω : Finset V → Set (State V)) (hΩ : Generating H γ (p.s - 1) Ω)
    (Ξ : OneState H) (W : Wall Ξ Q) (hW : Rooted p W Ω) :
    ∃ (φ : State V → G) (F : Alternating Ξ (2 * a) w) (B : Buffers p (2 * a)),
      Potential φ ∧ InWall F W ∧ B.upper = p.cL ∧ B.lower = p.cL ∧
      ZeroLabel F (shift H γ φ) ∧ NailProperty F B Ω p.P ∧
      UsableBoxes F B (standardBox p p.cL) := by
  let w' := w * Fintype.card G ^ (4*a)
  have hl : 100 ≤ p.cL := by unfold Parameters.cL; omega
  have hn : 10 ≤ p.cN := by unfold Parameters.cN; omega
  have big := Nat.mul_le_mul_left (3*p.cL) hn
  have room : 2*p.s + 2*p.cL + 1 ≤ Q := (max_le_iff.mp hQ).1
  have mid : 0 < 2*a := by omega
  have col : 1 ≤ w := by omega
  have pos : 0 < w' := by unfold w'; have := p.size; positivity
  have ht : 2 ≤ p.T := by unfold Parameters.T; omega
  choose L sizes rules using zeroLabelFenceFromRootedWall_aux_family hΩ hW room
  obtain ⟨M⟩ := marking p H hH Ξ W .middle 2 ht L _ rules sizes
  obtain ⟨D⟩ := zeroLabelFenceFromRootedWall_aux_select (r := 2*a) (w := w') p M.marked M.bound (max_le_iff.mp hQ).2
  obtain ⟨F₀,idx,sites₀,arcs₀,cross⟩ := zeroLabelFenceFromRootedWall_aux_copy D W mid pos
  obtain ⟨j,φ,F,pot,trim,zero⟩ := thinningToLabelZero p.size H hH γ Ξ (2*a) w w' col
    (by unfold w'; rw [show 2*(2*a) = 4*a by omega]) F₀
  have gen := ((shifts p.size H hH γ φ pot).2.2.2.2 _ _).mp hΩ
  have ⟨states,arcs⟩ := zeroLabelFenceFromRootedWall_aux_trim trim
  have inside := Set.Subset.trans states sites₀
  let B : Buffers p (2*a) := ⟨p.cL,p.cL,le_rfl,le_rfl,by omega⟩
  obtain ⟨sep,valid⟩ := zeroLabelFenceFromRootedWall_aux_standard p B rfl rfl ha (max_le_iff.mp hw).2
  let J := j.toEmbedding.trans idx
  have ring (X : Finset V) (sz : X.card < w) :
      ∃ k, zeroLabelFenceFromRootedWall_aux_safe W X {u | u.2 = J k} :=
    zeroLabelFenceFromRootedWall_aux_spare X sz (fun k ↦ {u | u.2 = J k}) (fun _ _ ne ↦ Set.disjoint_left.mpr
      fun _ h g ↦ ne (J.injective (Eq.trans (Eq.symm h) g))) W
  let I (i : Fin (2*a)) : Fin (2*Q) := ⟨D.l+i.val,by have := D.right; omega⟩
  have cell (i k) : F.ξ (i,k) = W.ξ (I i,J k) := (trim.1 i k).trans (cross i (j k)).1
  refine ⟨φ,F,B,pot,⟨?_,arcs.trans arcs₀⟩,rfl,rfl,zero,?_,sep,?_⟩
  · intro x hx
    rcases inside hx with ⟨u,_,h⟩ | ⟨d,_,_,h⟩
    · exact .inl ⟨u,trivial,h⟩
    · exact .inr ⟨d,trivial,trivial,h⟩
  · intro X hX
    obtain ⟨k,hk⟩ := ring X (by omega)
    let i : Fin (2*a) := ⟨p.cL,by omega⟩
    refine ⟨(i,k),⟨le_rfl,show p.cL+p.cL < 2*a by omega⟩,.inl ?_⟩
    rw [cell]
    exact zeroLabelFenceFromRootedWall_aux_root gen hW (by omega) (by unfold Parameters.s; omega) hk _
  intro o
  refine ⟨valid o,?_⟩
  intro X hX
  have mp : p.m ≤ p.P := by
    have e₁ : p.m ≤ p.M := by
      unfold Parameters.M
      exact (show p.m ≤ (p.m+2)^2 by nlinarith).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    exact e₁.trans ((Nat.le_succ p.M).trans (Nat.le_mul_of_pos_left _ (by
      have := p.size; positivity)))
  obtain ⟨k,hk⟩ := ring X (by omega)
  let O := standardBox p p.cL o
  let B' := forbidden F O
  have sub : B' ⊆ Prod.fst '' W.states (zeroLabelFenceFromRootedWall_aux_inside D) :=
    fun _ h ↦ Set.image_mono inside (zeroLabelFenceFromRootedWall_aux_forbidden h).1
  obtain ⟨nt,ns⟩ := zeroLabelFenceFromRootedWall_aux_ends (valid o) k
  let t : Fin (2*a) := ⟨0,F.rows⟩
  let s : Fin (2*a) := ⟨2*a-1,Nat.sub_lt F.rows Nat.one_pos⟩
  have bot : bottom F k = (W.ξ (I s,J k)).finish := congrArg (fun P : ArcPath (cover H) ↦ P.finish) (cell s k)
  have top' : top F k = (W.ξ (I t,J k)).start := congrArg (fun P : ArcPath (cover H) ↦ P.start) (cell t k)
  have access (i : Fin (2*Q)) (far : Q ≤ i.val) :
      Reaches H (↑X ∪ B') (bottom F k) (W.ξ (i,J k)).start ∧
      Reaches H (↑X ∪ B') (W.ξ (i,J k)).finish (top F k) := by
    rw [bot] at ns
    rw [top'] at nt
    rw [bot,top']
    exact zeroLabelFenceFromRootedWall_aux_access D sub hk (show (I s).val + 1 = D.l+2*a by simp [I,s]; omega)
      rfl ns nt i far
  obtain ⟨a₁,a₂⟩ := zeroLabelFenceFromRootedWall_aux_switches p hH L rules sizes M D sub hX (by omega) access
  refine ⟨⟨_,⟨k,rfl⟩,_,⟨k,rfl⟩,a₁⟩,⟨_,⟨k,rfl⟩,_,⟨k,rfl⟩,?_⟩⟩
  simpa [Function.comp_apply,mate] using a₂

end GroupOptimization.DeltaModularIP
end
