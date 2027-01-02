import GroupOptimization.DeltaModularIP.Shared.Records.Series
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Faces

/-! # Routing along and inside the perimeter -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Arcs

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Interior SquareTest Records

variable {I J K V W C : Type} {n m h d t k p r : ℕ}

def normal (i : Rim n) (d : ℕ) : Vertex n :=
  let u : Fin (n+1) := ⟨min d n, by omega⟩
  let x := pos i
  ![(x,u), (u.rev,x), (x.rev,u.rev), (u,x.rev)] (side i)

def band (a b : Rim n) (d : ℕ) : Set (Vertex n) :=
  {v | ∃ i ∈ Set.Icc a b, safe d i ∧ normal i d = v}

def inside (a b : Rim n) (d : ℕ) : Set (Vertex n) :=
  band a b d ∪ {v | ∃ e, 0 < e ∧ e ≤ d ∧ (v = normal a e ∨ v = normal b e)}

def flat (S : Set (Vertex n)) (x : Bits (Vertex n)) :=
  ∀ e : Edge n, left e ∈ S → right e ∈ S → x (left e) = x (right e)

def adjacent (a b : Vertex n) :=
  ∃ e : Edge n, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)

def NextTo (S : Set (Vertex n)) (a b : Vertex n) :=
  ∃ u ∈ S, adjacent u b ∧ ∀ x, flat S x → x a = x u

end GroupOptimization.DeltaModularIP.Shared.Arcs

end

/-! # Unit steps in the square and along the inward normals -/

namespace GroupOptimization.DeltaModularIP.Shared.Arcs

open Grid Interior SquareTest Records

variable {n : ℕ}

theorem ground (a : Rim n) : normal a 0 = rimCell a := by
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective a
  change normal (slot s t) 0 = rimCell (slot s t)
  rw [(rimLabels.2 s t).2.1]
  fin_cases s <;> simp [normal, side, pos, slot, cell]

namespace LevelProof

theorem unit {u v : Vertex n}
    (h : (u.2 = v.2 ∧ (u.1.val+1 = v.1.val ∨ v.1.val+1 = u.1.val)) ∨
      (u.1 = v.1 ∧ (u.2.val+1 = v.2.val ∨ v.2.val+1 = u.2.val))) :
    adjacent u v := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  change (b = d ∧ (a.val+1 = c.val ∨ c.val+1 = a.val)) ∨
    (a = c ∧ (b.val+1 = d.val ∨ d.val+1 = b.val)) at h
  rcases h with ⟨rfl,e|e⟩ | ⟨rfl,e|e⟩
  · exact ⟨.inl (⟨a.val,by omega⟩, b), .inl ⟨rfl,Prod.ext (Fin.ext e) rfl⟩⟩
  · exact ⟨.inl (⟨c.val,by omega⟩, b), .inr ⟨rfl,Prod.ext (Fin.ext e) rfl⟩⟩
  · exact ⟨.inr (a, ⟨b.val,by omega⟩), .inl ⟨rfl,Prod.ext rfl (Fin.ext e)⟩⟩
  · exact ⟨.inr (a, ⟨d.val,by omega⟩), .inr ⟨rfl,Prod.ext rfl (Fin.ext e)⟩⟩

theorem flat_step {S : Set (Vertex n)} {x : Relations.Bits (Vertex n)}
    (h : flat S x) {a b : Vertex n} (ha : a ∈ S) (hb : b ∈ S) (step : adjacent a b) :
    x a = x b := by
  rcases step with ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact h e ha hb
  · exact (h e hb ha).symm

theorem inward (a : Rim n) (d : ℕ) (h : d < n) :
    adjacent (normal a d) (normal a (d+1)) := by
  apply unit
  generalize hs : side a = s
  fin_cases s <;> simp [normal, hs, Fin.val_rev] <;> omega

theorem along (s : Fin 4) (a b : Fin (n+1)) (d : ℕ) (h : a.val+1 = b.val) :
    adjacent (normal (slot s a) d) (normal (slot s b) d) := by
  apply unit
  fin_cases s <;> simp [normal, side, pos, slot, Fin.val_rev] <;> omega

theorem corner (s t : Fin 4) (a b : Fin (n+1)) (d : ℕ) (h : s.val + 1 = t.val)
    (ha : a.val + d = n) (hb : b.val = d) :
    normal (slot s a) d = normal (slot t b) d := by
  fin_cases s <;> fin_cases t <;> simp at h
  all_goals simp [normal, side, pos, slot, Fin.ext_iff, Fin.val_rev]; omega

end LevelProof
end GroupOptimization.DeltaModularIP.Shared.Arcs

/-! # Connecting a perimeter interval and turning both endpoints inwards -/

namespace GroupOptimization.DeltaModularIP.Shared.Arcs

open Grid Interior SquareTest Records LevelProof

variable {n d : ℕ}

private theorem slot_lt (s t : Fin 4) (i j : Fin (n+1)) :
    slot s i < slot t j ↔ s < t ∨ (s = t ∧ i < j) := by
  rw [Fin.lt_def, (rimLabels.2 s i).2.2, (rimLabels.2 t j).2.2]
  rcases lt_trichotomy s t with lt | rfl | gt
  · have bound := Nat.mul_le_mul_right (n+1) (show s.val + 1 ≤ t.val from lt)
    rw [Nat.add_mul, one_mul] at bound
    omega
  · omega
  · have bound := Nat.mul_le_mul_right (n+1) (show t.val + 1 ≤ s.val from gt)
    rw [Nat.add_mul, one_mul] at bound
    omega

private theorem advance {a b : Rim n} (lt : a < b) (ha : safe d a) (hb : safe d b) :
    ∃ c, a < c ∧ c ≤ b ∧ safe d c ∧
      (adjacent (normal a d) (normal c d) ∨ normal a d = normal c d) := by
  obtain ⟨⟨s,i⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  have order := (slot_lt s t i j).mp lt
  simp [safe, pos] at ha hb
  by_cases last : i.val + d = n
  · have st : s < t := by omega
    let r : Fin 4 := ⟨s.val+1, by omega⟩
    let k : Fin (n+1) := ⟨d, by omega⟩
    refine ⟨slot r k, (slot_lt s r i k).mpr (.inl (by simp [r, Fin.lt_def])), ?_, ?_,
      .inr (corner s r i k d rfl last rfl)⟩
    · apply le_of_not_gt
      change ¬slot t j < slot r k
      rw [slot_lt]
      simp only [r, k, Fin.lt_def, Fin.ext_iff]
      omega
    · simp [safe, pos, slot, k]; omega
  · let k : Fin (n+1) := ⟨i.val+1, by omega⟩
    refine ⟨slot s k, (slot_lt s s i k).mpr (.inr ⟨rfl, by simp [k, Fin.lt_def]⟩), ?_, ?_,
      .inl (along s i k d rfl)⟩
    · apply le_of_not_gt
      change ¬slot t j < slot s k
      rw [slot_lt]
      simp only [k, Fin.lt_def]
      omega
    · simp [safe, pos, slot, k]; omega

private theorem connect {a b : Rim n} (le : a ≤ b) (ha : safe d a) (hb : safe d b)
    (x : Relations.Bits (Vertex n)) (h : flat (band a b d) x) :
    x (normal a d) = x (normal b d) := by
  rcases le.eq_or_lt with eq | lt
  · rw [eq]
  obtain ⟨c, ac, cb, hc, step⟩ := advance lt ha hb
  have sub : band c b d ⊆ band a b d := by
    rintro _ ⟨i,⟨ci,ib⟩,hi,rfl⟩
    exact ⟨i,⟨ac.le.trans ci,ib⟩,hi,rfl⟩
  refine Eq.trans ?_ (connect cb hc hb x (fun e l r ↦ h e (sub l) (sub r)))
  rcases step with adj | same
  · exact flat_step h ⟨a,⟨le_rfl,le⟩,ha,rfl⟩ ⟨c,⟨ac.le,cb⟩,hc,rfl⟩ adj
  · rw [same]
termination_by b.val - a.val
decreasing_by
  change a.val < c.val at ac
  change c.val ≤ b.val at cb
  omega

theorem level :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n d : ℕ} {a b : Rim n}, a ≤ b → safe d a → safe d b →
      ∀ x, flat (band a b d) x → x (normal a d) = x (normal b d) := by
  intro n d a b le ha hb x h
  exact connect le ha hb x h

theorem turn :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n d : ℕ} {a b : Rim n}, a < b → safe d a → safe d b → 0 < d →
      NextTo (insert (rimCell a) (inside a b d)) (rimCell a) (rimCell b) := by
  intro n d a b lt ha hb posD
  have dn : d ≤ n := by unfold safe at ha; omega
  let S := insert (rimCell a) (inside a b d)
  have leftMem (e : ℕ) (le : e ≤ d) : normal a e ∈ S := by
    rcases Nat.eq_zero_or_pos e with rfl | pos
    · rw [ground]; exact Set.mem_insert _ _
    · exact .inr (.inr ⟨e,pos,le,.inl rfl⟩)
  have rightMem (e : ℕ) (pos : 0 < e) (le : e ≤ d) : normal b e ∈ S :=
    .inr (.inr ⟨e,pos,le,.inr rfl⟩)
  refine ⟨normal b 1, rightMem 1 (by decide) posD, ?_, ?_⟩
  · rw [← ground b]
    rcases inward b 0 (by omega) with ⟨e,h⟩
    exact ⟨e,h.symm⟩
  intro x h
  have leftPath (e : ℕ) (le : e ≤ d) : x (rimCell a) = x (normal a e) := by
    induction e with
    | zero => rw [ground]
    | succ e ih =>
      exact (ih (by omega)).trans (flat_step h (leftMem e (by omega)) (leftMem _ le)
        (inward a e (by omega)))
  have rightPath (e : ℕ) (pos : 0 < e) (le : e ≤ d) :
      x (normal b 1) = x (normal b e) := by
    induction e with
    | zero => omega
    | succ e ih =>
      rcases Nat.eq_zero_or_pos e with rfl | ep
      · rfl
      exact (ih ep (by omega)).trans (flat_step h (rightMem e ep (by omega))
        (rightMem _ pos le) (inward b e (by omega)))
  have bandFlat : flat (band a b d) x :=
    fun e l r ↦ h e (.inr (.inl l)) (.inr (.inl r))
  exact (leftPath d le_rfl).trans ((level lt.le ha hb x bandFlat).trans
    (rightPath d posD le_rfl).symm)

end GroupOptimization.DeltaModularIP.Shared.Arcs

/-! # Depth and separation of perimeter arcs -/

namespace GroupOptimization.DeltaModularIP.Shared.Arcs

open Grid SquareTest Records

variable {n d t : ℕ} {a b : Rim n}

theorem depth :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Interior in
    ∀ {n d t : ℕ} {a b : Rim n}, safe d a → safe t b → normal a d = normal b t →
      d = t ∧ (safe (d+1) a → a = b) := by
  intro n d t a b ha hb eq
  obtain ⟨⟨s,x⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨u,y⟩,rfl⟩ := finProdFinEquiv.surjective b
  fin_cases s <;> fin_cases u <;>
    simp [normal,side,pos,safe,Fin.ext_iff,Fin.val_rev] at ha hb eq ⊢ <;> omega

private theorem decrease (h : safe d a) (le : t ≤ d) : safe t a := by
  unfold safe at *
  omega

private theorem locate {x : Vertex n} (ab : a ≤ b) (ha : safe d a) (hb : safe d b)
    (mem : x ∈ inside a b d) :
    ∃ i ∈ Set.Icc a b, ∃ e ≤ d, safe e i ∧ normal i e = x := by
  rcases mem with ⟨i,hi,ok,rfl⟩ | ⟨e,_,le,rfl|rfl⟩
  · exact ⟨i,hi,d,le_rfl,ok,rfl⟩
  · exact ⟨a,⟨le_rfl,ab⟩,e,le,decrease ha le,rfl⟩
  · exact ⟨b,⟨ab,le_rfl⟩,e,le,decrease hb le,rfl⟩

theorem nested :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Interior in
    ∀ {n d t : ℕ} {a b u v : Rim n}, a < u → u < v → v < b →
      safe (d+1) a → safe (d+1) b → safe (t+1) u → safe (t+1) v →
      t < d → Disjoint (inside a b d) (inside u v t) := by
  intro n d t a b u v au uv vb ha hb hu hv td
  apply Set.disjoint_left.mpr
  intro x outer inner
  obtain ⟨i,⟨ui,iv⟩,e,le,hi,rfl⟩ := locate uv.le (decrease hu (Nat.le_succ t))
    (decrease hv (Nat.le_succ t)) inner
  rcases outer with ⟨j,_,hj,eq⟩ | ⟨r,_,rd,eq|eq⟩
  · exact (le.trans_lt td).ne' (depth hj hi eq).1
  · have same := (depth (decrease ha (by omega)) hi eq.symm).2 (decrease ha (by omega))
    exact (au.trans_le ui).ne same
  · have same := (depth (decrease hb (by omega)) hi eq.symm).2 (decrease hb (by omega))
    exact (iv.trans_lt vb).ne same.symm

private theorem atRim (i : Rim n) : rimCell i = normal i 0 := by
  obtain ⟨⟨s,x⟩,rfl⟩ := finProdFinEquiv.surjective i
  fin_cases s <;> simp [rimCell,cell,normal,pos,side,Function.uncurry]

theorem off :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Interior in
    ∀ {n d : ℕ} {a b : Rim n}, 0 < d → safe d a → safe d b →
      Disjoint (inside a b d) (Set.range rimCell) := by
  intro n d a b positive ha hb
  apply Set.disjoint_left.mpr
  rintro _ mem ⟨i,rfl⟩
  rw [atRim] at mem
  have hi : safe 0 i := ⟨Nat.zero_le _,Nat.le_of_lt_succ (pos i).isLt⟩
  rcases mem with ⟨j,_,hj,eq⟩ | ⟨r,hr,le,eq|eq⟩
  · exact positive.ne' (depth hj hi eq).1
  · exact hr.ne' (depth (decrease ha le) hi eq.symm).1
  · exact hr.ne' (depth (decrease hb le) hi eq.symm).1

end GroupOptimization.DeltaModularIP.Shared.Arcs
