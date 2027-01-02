import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Printable

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Shared Set

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

private theorem flatDividingSubwalls_aux_render.points (s : flatDividingSubwalls_aux_stable P)
    (x : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ × ℕ)
    (first : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ (x z.1 z.2).1))
    (second : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ (x z.1 z.2).2)) :
    flatDividingSubwalls_aux_render P (fun i ↦ .vec i.u fun j ↦ flatDividingSubwalls_aux_pairCode (x i j)) := by
  let a (i : flatDividingSubwalls_aux_inp r) (j : Fin i.u) := [3,2,(x i j).1,2,(x i j).2]
  let val (j : Fin 5) (z : flatDividingSubwalls_aux_rowIndex r .vertices) :=
    ![3,2,(x z.1 z.2).1,2,(x z.1 z.2).2] j
  have len : flatDividingSubwalls_aux_key P (fun i ↦ i.u) := by
    apply (flatDividingSubwalls_aux_key.const 4).peek
    intro i w p
    have h := s.heap i w p
    have := h.big
    exact ⟨by omega,by decide,by decide,by decide,h.loaded.size .vertices⟩
  refine ⟨fun i ↦ 4 :: i.u :: (List.ofFn (a i)).flatten,fun i ↦
    GraphRAM.Layout.vec (a := a i) (fun j ↦ .pair (.idx (x i j).1) (.idx (x i j).2)),
    flatDividingSubwalls_aux_printable.cons (flatDividingSubwalls_aux_key.const 4) (flatDividingSubwalls_aux_printable.cons len ?_)⟩
  apply flatDividingSubwalls_aux_printable.rows (by decide : 0 < 5) a (fun _ _ ↦ rfl) len
    (flatDividingSubwalls_aux_pred.const True) (s.row .vertices) val
  · intro j
    fin_cases j
    · exact flatDividingSubwalls_aux_key.const 3
    · exact flatDividingSubwalls_aux_key.const 2
    · exact first
    · exact flatDividingSubwalls_aux_key.const 2
    · exact second
  · intro z _
    refine ⟨z.2,rfl,?_⟩
    intro j
    fin_cases j <;> rfl
  exact fun i u ↦ ⟨u,trivial,rfl⟩

set_option maxHeartbeats 800000 in
private theorem flatDividingSubwalls_aux_format.wall (hh : 2 ≤ h) (f : flatDividingSubwalls_aux_map (r+1) h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ z, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps)) :
    flatDividingSubwalls_aux_format P (fun i ↦ wallCode (flatDividingSubwalls_aux_make i.H i.full.2.2 hh f)) := by
  intro c d Q base sub
  let J := flatDividingSubwalls_aux_tag (r+1)
  let _ := Fintype.ofFinite J
  let Y (k : J) (i : flatDividingSubwalls_aux_inp r) := {v | flatDividingSubwalls_aux_tags (M i) v = k}
  obtain ⟨R,up,a,keep⟩ := base.grow (c+Fintype.card J)
  have mask (k : J) : flatDividingSubwalls_aux_maskKey R .vertices (Y k) :=
    (tags k).pull id fun _ _ p ↦ ⟨sub _ _ (keep _ _ p.1),p.2⟩
  obtain ⟨T,run,b,old,seen⟩ := a.markEnds (Y := Y) mask Finset.univ (by simp)
  have prior (i w) (p : T i w) : Q i w := keep i w (old i w p)
  have atTail (k : J) : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt T .edges)
      (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) (z.1.G.tail z.2) = k) := (seen k (Finset.mem_univ _)).1
  have atHead (k : J) : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt T .edges)
      (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) (z.1.G.head z.2) = k) := (seen k (Finset.mem_univ _)).2
  have both (j : J × J) : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt T .edges) (fun z ↦
      (flatDividingSubwalls_aux_tags (M z.1) (z.1.G.tail z.2),flatDividingSubwalls_aux_tags (M z.1) (z.1.G.head z.2)) = j) :=
    ((atTail j.1).and (atHead j.2)).congr (fun _ ↦ by rw [Prod.ext_iff])
  let W (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_make i.H i.full.2.2 hh f
  have flag : flatDividingSubwalls_aux_maskKey T .edges (fun i ↦ (W i).steps) := by
    have live := flatDividingSubwalls_aux_pred.table both (fun e ↦ flatDividingSubwalls_aux_inSteps f e.1 e.2)
    apply (flatDividingSubwalls_aux_pred.and (steps.restrict (fun i w p ↦ sub i w (prior i w p))) live).congr
    intro z
    have eq := flatDividingSubwalls_aux_readSteps z.1.full.2.2 hh f (idx z.1) z.2
    rw [(flatDividingSubwalls_aux_ranges (idx z.1)).2] at eq
    exact eq
  let x (i : flatDividingSubwalls_aux_inp r) (v : Fin i.u) := flatDividingSubwalls_aux_nodeCode f (flatDividingSubwalls_aux_tags (M i) v)
  have atVertex (k : J) : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt T .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = k) :=
    (tags k).pull id fun _ _ p ↦ ⟨sub _ _ (prior _ _ p.1),p.2⟩
  have labels := flatDividingSubwalls_aux_render.points b.stable x (flatDividingSubwalls_aux_key.table atVertex (fun k ↦ (flatDividingSubwalls_aux_nodeCode f k).1))
    (flatDividingSubwalls_aux_key.table atVertex (fun k ↦ (flatDividingSubwalls_aux_nodeCode f k).2))
  obtain ⟨u,v,S,pass,g,k,out⟩ :=
    flatDividingSubwalls_aux_format.pair (flatDividingSubwalls_aux_format.set flag) labels.format b (fun _ _ p ↦ p)
  refine ⟨u,v,S,(up.seq run).seq pass,g,fun _ _ p ↦ prior _ _ (k _ _ p),?_⟩
  simp only [fun i ↦ flatDividingSubwalls_aux_subCode hh f i.full.2.2 (idx i)]
  exact out

end

section

variable {B p t : ℕ}

private def flatDividingSubwalls_aux_limited (B : ℕ) (x : Value) :=
  ∃ l, GraphRAM.Layout x l ∧ ∀ j ∈ l, j ≤ B

private theorem flatDividingSubwalls_aux_limited.pair {x y} (a : flatDividingSubwalls_aux_limited B x) (b : flatDividingSubwalls_aux_limited B y)
    (lo : 4 ≤ B) : flatDividingSubwalls_aux_limited B (.pair x y) := by
  obtain ⟨u,hu,e⟩ := a
  obtain ⟨v,hv,f⟩ := b
  refine ⟨_,.pair hu hv,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|q
  · omega
  exact (List.mem_append.mp q).elim (e j) (f j)

private theorem flatDividingSubwalls_aux_limited.vec {f : Fin n → Value}
    (lo : 4 ≤ B) (le : n ≤ B) (a : ∀ k, flatDividingSubwalls_aux_limited B (f k)) :
    flatDividingSubwalls_aux_limited B (.vec n f) := by
  choose l layout small using a
  refine ⟨_,.vec layout,?_⟩
  intro j hj
  simp only [List.mem_cons,List.mem_flatten,List.mem_ofFn] at hj
  rcases hj with rfl|rfl|⟨_,⟨i,rfl⟩,hi⟩
  · exact lo
  · exact le
  exact small i j hi

private theorem flatDividingSubwalls_aux_limited.idx {j : ℕ} (lo : 4 ≤ B) (le : j ≤ B) :
    flatDividingSubwalls_aux_limited B (.idx j) :=
  ⟨_,.idx j,by intro k hk; simp at hk; omega⟩

private theorem flatDividingSubwalls_aux_limited.set (X : Set (Fin n)) (lo : 4 ≤ B) (le : n ≤ B) :
    flatDividingSubwalls_aux_limited B (setCode X) := by
  have short : (flatDividingSubwalls_aux_sorted X).length ≤ B := by
    rw [flatDividingSubwalls_aux_length,← flatDividingSubwalls_aux_prefixSize.last]
    exact (flatDividingSubwalls_aux_prefixSize.le _ _).trans le
  rw [flatDividingSubwalls_aux_scode X _ rfl]
  exact flatDividingSubwalls_aux_limited.vec lo short (fun u ↦ flatDividingSubwalls_aux_limited.idx lo (((flatDividingSubwalls_aux_sorted X).get u).isLt.le.trans le))

private theorem flatDividingSubwalls_aux_limited.wall {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    (H : Wall Γ (h+1)) (lo : 4 ≤ B) (hu : u ≤ B) (hm : m ≤ B) (hh : 2*(h+1) ≤ B) :
    flatDividingSubwalls_aux_limited B (wallCode H) := by
  apply (flatDividingSubwalls_aux_limited.set H.steps lo hm).pair _ lo
  apply flatDividingSubwalls_aux_limited.vec lo hu
  intro v
  split
  · rename_i hv
    exact (flatDividingSubwalls_aux_limited.idx lo (hv.choose.property.2.1.trans hh)).pair
      (flatDividingSubwalls_aux_limited.idx lo (hv.choose.property.2.2.2.1.trans (by omega))) lo
  exact (flatDividingSubwalls_aux_limited.idx lo (Nat.zero_le _)).pair (flatDividingSubwalls_aux_limited.idx lo (Nat.zero_le _)) lo

private theorem flatDividingSubwalls_aux_limited.answer {i : flatDividingSubwalls_aux_inp r} {y l} (ok : flatAnswer i.H p t h y)
    (lay : GraphRAM.Layout y l) (large : flatDividingSubwalls_aux_origin i + p + t + 2*(h+1) ≤ B) :
    ∀ j ∈ l, j ≤ B := by
  unfold flatDividingSubwalls_aux_origin at large
  have lo : 4 ≤ B := by omega
  have bit (b : Bool) : flatDividingSubwalls_aux_limited B (.bit b) :=
    ⟨_,.bit b,by intro j hj; cases b <;> simp at hj <;> omega⟩
  have cert : flatDividingSubwalls_aux_limited B y := by
    rcases ok with ⟨A,_,rfl⟩|⟨X,W,_,rfl⟩
    · exact (bit true).pair (flatDividingSubwalls_aux_limited.vec lo (by omega)
        (fun j ↦ flatDividingSubwalls_aux_limited.set (A j) lo (by omega))) lo
    exact (bit false).pair ((flatDividingSubwalls_aux_limited.set X lo (by omega)).pair
      (flatDividingSubwalls_aux_limited.vec lo (by omega) (fun j ↦
        flatDividingSubwalls_aux_limited.wall (W j) lo (by omega) (by omega) (by omega))) lo) lo
  obtain ⟨_,layout,small⟩ := cert
  rwa [ruralDivisions_aux_uniqueLayout lay layout]

end

section

variable {p t c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

private def flatDividingSubwalls_aux_copySource (p t h : ℕ) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) :=
  ∃ y l, flatAnswer i.H p t h y ∧ GraphRAM.Layout y l ∧
    w 2 = 1 ∧ w 15 = flatDividingSubwalls_aux_origin i ∧ w 1 = flatDividingSubwalls_aux_slot (flatDividingSubwalls_aux_capacity p t) i ∧
    w 1 ≤ w 3 ∧ w 7 = w 3 + l.length ∧ flatDividingSubwalls_aux_tape (w 3) l w

private theorem flatDividingSubwalls_aux_pass.copyAnswer :
    flatDividingSubwalls_aux_pass r (flatDividingSubwalls_aux_copySource p t h) (flatDividingSubwalls_aux_accepted p t h) := by
  let k := flatDividingSubwalls_aux_capacity p t
  refine ⟨flatDividingSubwalls_aux_copyBlock,2+k*5,1,?_⟩
  rintro i n w _ bound ⟨y,l,ok,lay,one,origin,dst,apart,stop,words⟩
  rw [pow_one]
  have cost : l.length ≤ k*(i.u+i.m+1) := by
    obtain ⟨_,g,e⟩ := flatDividingSubwalls_aux_fit.answer ok
    rwa [ruralDivisions_aux_uniqueLayout lay g]
  have big := (flatDividingSubwalls_aux_slot.big k i).trans_eq dst.symm
  have room : w 1+l.length ≤ n := by have := bound 7; omega
  obtain ⟨z,run,inv⟩ := flatDividingSubwalls_aux_copyRun bound one (by omega) (by omega) (.inl apart) room stop
  refine ⟨z,ruralDivisions_aux_runs.mono run ?_,inv.bound,y,l,ok,lay,
    (inv.keep 2 (by decide) (by decide) (by decide) (by omega)).trans one,
    (inv.keep 15 (by decide) (by decide) (by decide) (by omega)).trans origin,
    by rw [inv.dst,dst]; rfl,?_,?_⟩
  · rw [add_mul,mul_assoc, Nat.mul_comm 5 (i.u+i.m+1), ← mul_assoc k]
    omega
  · change l.length+8 ≤ flatDividingSubwalls_aux_slot k i
    rw [flatDividingSubwalls_aux_slot,Nat.succ_mul]
    exact Nat.add_le_add (cost.trans (Nat.mul_le_mul_left k (by unfold flatDividingSubwalls_aux_origin; omega)))
      (by unfold flatDividingSubwalls_aux_origin; omega)
  intro j
  change z (flatDividingSubwalls_aux_slot k i + j.val) = _
  rw [← dst,inv.words _ j.isLt]
  exact words _ _ (List.getElem?_eq_getElem j.isLt)

private def flatDividingSubwalls_aux_copySetup (k b : ℕ) (w : flatDividingSubwalls_aux_mem) :=
  let w := flatDividingSubwalls_aux_reserve k w
  let w := update w 3 ((b+1)*w 2)
  let w := update w 3 (w 3 * w 15)
  update w 7 (w 3 + w 19)

private theorem flatDividingSubwalls_aux_copySetup.fast (k b : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_copySetup k b) :=
  (((flatDividingSubwalls_aux_reserveFast k).comp (flatDividingSubwalls_aux_fast.literal 3 (b+1) (by decide))).comp
    (flatDividingSubwalls_aux_fast.times 3 3 15)).comp (flatDividingSubwalls_aux_fast.plus 7 3 19)

private theorem flatDividingSubwalls_aux_render.stage {y : flatDividingSubwalls_aux_inp r → Value}
    (out : flatDividingSubwalls_aux_render P y) (a : flatDividingSubwalls_aux_archive c d P)
    (ok : ∀ i w, P i w → flatAnswer i.H p t h (y i)) :
    flatDividingSubwalls_aux_pass r P (flatDividingSubwalls_aux_accepted p t h) := by
  obtain ⟨l,lay,print⟩ := out
  let k := flatDividingSubwalls_aux_capacity p t
  let b := c+k
  let e := b+k+p+t+2*(h+1)
  obtain ⟨Q,up,g,keep⟩ := a.grow e
  have room (i w) (q : Q i w) : flatDividingSubwalls_aux_slot b i + (l i).length ≤ w 38 := by
    have len : (l i).length ≤ k * (i.u+i.m+1) := by
      obtain ⟨_,u,v⟩ := flatDividingSubwalls_aux_fit.answer (ok _ _ (keep i w q))
      rwa [ruralDivisions_aux_uniqueLayout (lay i) u]
    apply le_trans _ ((flatDividingSubwalls_aux_slot.mono (show b+k ≤ d+e by unfold e; omega) i).trans
      (g.size i w q).room)
    rw [flatDividingSubwalls_aux_slot,flatDividingSubwalls_aux_slot,show b+k+1 = b+1+k by omega,add_mul (b+1) k]
    exact Nat.add_le_add le_rfl (len.trans (Nat.mul_le_mul_left k
      (show i.u+i.m+1 ≤ flatDividingSubwalls_aux_origin i by unfold flatDividingSubwalls_aux_origin; omega)))
  have safe : flatDividingSubwalls_aux_writable Q (flatDividingSubwalls_aux_slot b) l := by
    refine ⟨g.stable,fun i _ _ ↦ flatDividingSubwalls_aux_slot.big b i,room,?_,?_⟩
    · intro i w q
      apply flatDividingSubwalls_aux_limited.answer (ok _ _ (keep i w q)) (lay i)
      apply le_trans _ (g.size i w q).room
      rw [flatDividingSubwalls_aux_slot,Nat.succ_mul (d+e) (flatDividingSubwalls_aux_origin i)]
      have pos : 1 ≤ flatDividingSubwalls_aux_origin i := by unfold flatDividingSubwalls_aux_origin; omega
      have le := Nat.mul_le_mul_left (d+e) pos
      rw [mul_one] at le
      unfold e at *
      omega
    intro i w q j v lo hi le
    have big := flatDividingSubwalls_aux_slot.big b i
    have bound := room i w q
    refine g.retain i w _ q ((g.size i w q).set (by omega) (hi.trans_le bound) le) ?_
    intro m perm
    unfold flatDividingSubwalls_aux_permanent at perm
    have := flatDividingSubwalls_aux_slot.mono (show c ≤ b by unfold b; omega) i
    exact Function.update_of_ne (by omega) _ _
  have write := print.put Q (flatDividingSubwalls_aux_slot b) keep (flatDividingSubwalls_aux_key.slot b id g.stable.heap) safe
  obtain ⟨f,fast,read⟩ := print.len
  apply (up.seq write).seq
  refine flatDividingSubwalls_aux_pass.seq (Q := flatDividingSubwalls_aux_copySource p t h) ?_ flatDividingSubwalls_aux_pass.copyAnswer
  apply flatDividingSubwalls_aux_pass.fixed (((flatDividingSubwalls_aux_fast.minus 20 2 2).comp fast).comp (flatDividingSubwalls_aux_copySetup.fast k b))
  rintro i w ⟨q,tape⟩
  have start : Q i (update w 20 0) := g.stable.keep _ _ _ q fun _ _ e ↦
    Function.update_of_ne (by omega) _ _
  simp only [tsub_self]
  rw [read i _ _ (keep i _ start) ((g.stable.heap _ _ start).stack (by simp))]
  have unit := (g.base i w q).unit
  have base := (g.base i w q).base
  refine ⟨y i,l i,ok i w (keep _ _ q),lay i,?_⟩
  simp only [flatDividingSubwalls_aux_copySetup,flatDividingSubwalls_aux_reserve,Function.update_self]
  simp [unit,base]
  exact ⟨rfl,flatDividingSubwalls_aux_slot.mono (show k ≤ b by unfold b; omega) i,by
    intro j v hv
    have lo := flatDividingSubwalls_aux_slot.big b i
    unfold flatDividingSubwalls_aux_slot at lo
    repeat' rw [Function.update_of_ne (by omega)]
    exact tape _ _ hv⟩

private theorem flatDividingSubwalls_aux_format.accept {y : flatDividingSubwalls_aux_inp r → Value}
    (out : flatDividingSubwalls_aux_format P y) (a : flatDividingSubwalls_aux_archive c d P)
    (ok : ∀ i w, P i w → flatAnswer i.H p t h (y i)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  obtain ⟨_,_,_,pass,g,keep,format⟩ := out a (fun _ _ p ↦ p)
  exact (pass.seq (format.stage g (fun i w q ↦ ok _ _ (keep i w q)))).schedule

end

section

open Shared Set

variable {p t k c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

private theorem flatDividingSubwalls_aux_archive.outputClique (a : flatDividingSubwalls_aux_archive c d P)
    (B : ∀ i : flatDividingSubwalls_aux_inp r, Fin p → Set (Fin i.u))
    (branch : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ B i j))
    (ok : ∀ i w, P i w → Model i.G (clique p) (B i)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  have sets : flatDividingSubwalls_aux_format P (fun i ↦ .vec p fun j ↦ setCode (B i j)) :=
    flatDividingSubwalls_aux_format.vec (fun j ↦ flatDividingSubwalls_aux_format.set (branch j))
  exact flatDividingSubwalls_aux_format.accept (flatDividingSubwalls_aux_format.pair (flatDividingSubwalls_aux_format.bit true) sets) a
    (fun i w q ↦ .inl ⟨B i,ok i w q,rfl⟩)

private theorem flatDividingSubwalls_aux_archive.outputWalls (a : flatDividingSubwalls_aux_archive c d P) (hh : 2 ≤ h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ z, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} (mask : flatDividingSubwalls_aux_maskKey P .vertices X)
    (f : Fin t → flatDividingSubwalls_aux_map (r+1) h)
    (ok : ∀ i w, P i w → flatFamily i.H p t h (X i) (flatDividingSubwalls_aux_translates hh f i)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  have walls : flatDividingSubwalls_aux_format P (fun i ↦ .vec t fun j ↦ wallCode (flatDividingSubwalls_aux_translates hh f i j)) :=
    flatDividingSubwalls_aux_format.vec fun j ↦ flatDividingSubwalls_aux_format.wall hh (f j) M idx tags steps
  exact flatDividingSubwalls_aux_format.accept (flatDividingSubwalls_aux_format.pair (flatDividingSubwalls_aux_format.bit false)
    (flatDividingSubwalls_aux_format.pair (flatDividingSubwalls_aux_format.set mask) walls)) a
    (fun i w q ↦ .inr ⟨X i,flatDividingSubwalls_aux_translates hh f i,ok i w q,rfl⟩)

-- Graph Minors XIII (9.7), final search after obtaining the bounded
-- deletion. The successful trial determines both the subset of the
-- deletion and the list of translations in the elementary wall.
end

section

variable {p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {S : flatDividingSubwalls_aux_inp r → Prop}

theorem flatDividingSubwalls_aux_trial.neg (test : flatDividingSubwalls_aux_trial r P S) (free : flatDividingSubwalls_aux_scratch P) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ ¬ S i) := by
  unfold flatDividingSubwalls_aux_trial at test ⊢
  apply test.seq
  apply flatDividingSubwalls_aux_pass.schedule
  apply flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_fast.minus 3 2 3)
  rintro i m ⟨a,one,ok⟩
  refine ⟨(free i m a).2 _ (by omega),one,?_⟩
  simp only [Function.update_self,← ok,one]
  omega

private theorem flatDividingSubwalls_aux_trial.any {J : Type} [Finite J] (free : flatDividingSubwalls_aux_scratch P)
    (R : J → flatDividingSubwalls_aux_inp r → Prop) (test : ∀ j, flatDividingSubwalls_aux_trial r P (R j)) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ ∃ j, R j i) :=
  ((flatDividingSubwalls_aux_trial.all free (R := fun j i ↦ ¬ R j i) (fun j ↦ (test j).neg free)).neg free).congr
    (fun i ↦ by simp)

private theorem flatDividingSubwalls_aux_trial.cases (test : flatDividingSubwalls_aux_trial r P S)
    (yes : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ S i) (flatDividingSubwalls_aux_accepted p t h))
    (no : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ ¬ S i) (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  unfold flatDividingSubwalls_aux_trial at test
  apply test.seq
  apply flatDividingSubwalls_aux_schedule.branch (fun _ _ p ↦ p.2.1)
  · exact yes.strengthen (fun _ _ p ↦ ⟨p.1.1,p.1.2.2.mp p.2⟩)
  exact no.strengthen (fun _ _ p ↦ ⟨p.1.1,fun h ↦ p.2 (p.1.2.2.mpr h)⟩)

-- Search a family of fixed size, with a separate continuation when
-- no index succeeds. Each test restores the previously computed data.
theorem flatDividingSubwalls_aux_schedule.select {J : Type} [Finite J] (free : flatDividingSubwalls_aux_scratch P)
    (R : J → flatDividingSubwalls_aux_inp r → Prop) (test : ∀ j, flatDividingSubwalls_aux_trial r P (R j))
    (hit : ∀ j, flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ R j i) (flatDividingSubwalls_aux_accepted p t h))
    (miss : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ ∀ j, ¬ R j i) (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let _ := Fintype.ofFinite J
  apply (flatDividingSubwalls_aux_trial.any free R test).cases
  · apply (flatDividingSubwalls_aux_schedule.first Finset.univ R (fun j _ ↦ test j) (fun j _ ↦ hit j)).strengthen
    rintro i w ⟨q,j,ok⟩
    exact ⟨q,j,Finset.mem_univ _,ok⟩
  exact miss.strengthen (fun _ _ q ↦ ⟨q.1,not_exists.mp q.2⟩)

end

section

open Set

variable {P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {S : flatDividingSubwalls_aux_inp r → Prop} {t : flatDividingSubwalls_aux_port}
    {c d p : ℕ}

theorem flatDividingSubwalls_aux_trial.prepend (test : flatDividingSubwalls_aux_trial r Q S)
    (pass : flatDividingSubwalls_aux_schedule r P Q) (keep : ∀ i w, Q i w → P i w) : flatDividingSubwalls_aux_trial r P S := by
  unfold flatDividingSubwalls_aux_trial at test ⊢
  exact (pass.seq test).weaken fun i w u ↦ ⟨keep _ _ u.1,u.2⟩

theorem flatDividingSubwalls_aux_trial.someRow (s : flatDividingSubwalls_aux_stable P) {R : flatDividingSubwalls_aux_rowIndex r t → Prop}
    (ok : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) R) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ ∃ j, R ⟨i,j⟩) :=
  ((flatDividingSubwalls_aux_trial.every s ok.neg).neg s.scratch).congr (fun i ↦ by simp)

private def flatDividingSubwalls_aux_firstOf (X : Set (Fin n)) := flatDividingSubwalls_aux_part X (univ : Set (Fin 1))

private theorem flatDividingSubwalls_aux_firstOf.sub (X : Set (Fin n)) : flatDividingSubwalls_aux_firstOf X ⊆ X := by
  intro j hj
  exact ((flatDividingSubwalls_aux_partIff X (univ : Set (Fin 1)) j).mp hj).1

private theorem flatDividingSubwalls_aux_firstOf.one (X : Set (Fin n)) (ne : X.Nonempty) :
    ∃ x ∈ X, flatDividingSubwalls_aux_firstOf X = {x} := by
  have pos : 0 < (flatDividingSubwalls_aux_sorted X).length := by
    rw [flatDividingSubwalls_aux_length]
    exact (ncard_pos X.toFinite).mpr ne
  let j : Fin (flatDividingSubwalls_aux_sorted X).length := ⟨0,pos⟩
  have mem : (flatDividingSubwalls_aux_sorted X).get j ∈ flatDividingSubwalls_aux_firstOf X := ⟨j,⟨0,trivial,rfl⟩,rfl⟩
  refine ⟨_,flatDividingSubwalls_aux_firstOf.sub X mem,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr mem)⟩
  rintro u ⟨k,⟨v,_,eq⟩,rfl⟩
  have zero : k = j := Fin.ext (eq.symm.trans (congrArg Fin.val (Subsingleton.elim v 0)))
  rw [zero]
  exact mem_singleton _

private theorem flatDividingSubwalls_aux_trial.connected (a : flatDividingSubwalls_aux_archive c d P)
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} (mask : flatDividingSubwalls_aux_maskKey P .vertices X) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ i.G.connected (X i) univ) := by
  obtain ⟨R,up,b,sub⟩ := a.grow (c+5)
  obtain ⟨T,pass,g,old,test⟩ := b.subsets (k := 1) (by omega) X (mask.restrict sub)
  have prior : ∀ i w, T i w → P i w := fun _ _ p ↦ sub _ _ (old _ _ p)
  have start : flatDividingSubwalls_aux_maskKey T .vertices (fun i ↦ flatDividingSubwalls_aux_firstOf (X i)) :=
    test univ .vertices Sigma.snd (g.stable.row .vertices)
  have edges : flatDividingSubwalls_aux_maskKey T .edges (fun _ ↦ univ) := flatDividingSubwalls_aux_pred.const True
  obtain ⟨Z,run,graph,keep,comp⟩ := g.reach (by omega) edges (mask.restrict prior) start
    (fun i ↦ flatDividingSubwalls_aux_firstOf.sub _)
  have fixed : ∀ i w, Z i w → P i w := fun _ _ p ↦ prior _ _ (keep _ _ p)
  have live : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt Z .vertices) (fun z ↦ z.2 ∈ X z.1) := mask.restrict fixed
  have all := flatDividingSubwalls_aux_trial.every graph.stable (live.neg.or comp)
  have any := flatDividingSubwalls_aux_trial.someRow graph.stable live
  refine flatDividingSubwalls_aux_trial.prepend (Q := Z) ?_ ((up.seq pass).schedule.seq run) fixed
  apply (flatDividingSubwalls_aux_trial.and graph.stable.scratch any all).congr
  intro i
  change ((X i).Nonempty ∧ ∀ v, v ∉ X i ∨ v ∈ flatDividingSubwalls_aux_reached i.G (X i) univ
    (flatDividingSubwalls_aux_firstOf (X i))) ↔ _
  constructor
  · rintro ⟨ne,hit⟩
    obtain ⟨v,hv,seed⟩ := flatDividingSubwalls_aux_firstOf.one _ ne
    rw [seed] at hit
    have path (x) (hx : x ∈ X i) : i.G.reaches (X i) univ v x := by
      obtain ⟨u,hu,p⟩ := (hit x).resolve_left (not_not.mpr hx)
      rwa [mem_singleton_iff.mp hu] at p
    exact ⟨ne,fun x hx y hy ↦ deepDiskOrApexGrid_aux_then
      (deepDiskOrApexGrid_aux_rev (path x hx)) (path y hy)⟩
  rintro ⟨ne,conn⟩
  obtain ⟨v,hv,seed⟩ := flatDividingSubwalls_aux_firstOf.one _ ne
  refine ⟨ne,?_⟩
  intro x
  by_cases hx : x ∈ X i
  · exact .inr ⟨v,by rw [seed]; exact mem_singleton _,conn v hv x hx⟩
  exact .inl hx

private theorem flatDividingSubwalls_aux_trial.adjacent (s : flatDividingSubwalls_aux_stable P)
    {X Y : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
    (a : flatDividingSubwalls_aux_endsMarked P X) (b : flatDividingSubwalls_aux_endsMarked P Y) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ ∃ e x y, x ∈ X i ∧ y ∈ Y i ∧ i.G.joins e x y) := by
  apply (flatDividingSubwalls_aux_trial.someRow s ((a.1.and b.2).or (a.2.and b.1))).congr
  intro i
  constructor
  · rintro ⟨e,⟨x,y⟩|⟨x,y⟩⟩
    · exact ⟨e,_,_,x,y,.inl ⟨rfl,rfl⟩⟩
    exact ⟨e,_,_,x,y,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨e,x,y,hx,hy,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨e,.inl ⟨hx,hy⟩⟩
  exact ⟨e,.inr ⟨hx,hy⟩⟩

private theorem flatDividingSubwalls_aux_trial.clique (a : flatDividingSubwalls_aux_archive c d P)
    (B : ∀ i : flatDividingSubwalls_aux_inp r, Fin p → Set (Fin i.u))
    (branch : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ B i j)) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ Model i.G (clique p) (B i)) := by
  let J := {e : Fin p × Fin p // e.1 ≠ e.2}
  let dis (e : J) i := Disjoint (B i e.val.1) (B i e.val.2)
  have separate := flatDividingSubwalls_aux_trial.all (R := dis) a.stable.scratch fun e ↦
    flatDividingSubwalls_aux_trial.disjoint a.stable (branch e.val.1) (branch e.val.2)
  have conn := flatDividingSubwalls_aux_trial.all (R := fun j i ↦ i.G.connected (B i j) univ)
    a.stable.scratch (fun j ↦ flatDividingSubwalls_aux_trial.connected a (branch j))
  let edge (e : CliqueEdge p) (i : flatDividingSubwalls_aux_inp r) :=
    ∃ f x y, x ∈ B i e.val.1 ∧ y ∈ B i e.val.2 ∧ i.G.joins f x y
  have adj : flatDividingSubwalls_aux_trial r P (fun i ↦ ∀ e, edge e i) := by
    obtain ⟨R,up,b,sub⟩ := a.grow (c+p)
    obtain ⟨T,run,g,keep,test⟩ := b.markEnds (Y := fun j i ↦ B i j)
      (fun j ↦ (branch j).restrict sub) Finset.univ (by simp)
    refine flatDividingSubwalls_aux_trial.prepend (Q := T) ?_ (up.seq run).schedule (fun _ _ q ↦ sub _ _ (keep _ _ q))
    exact flatDividingSubwalls_aux_trial.all (R := edge) g.stable.scratch fun e ↦
      flatDividingSubwalls_aux_trial.adjacent g.stable (test e.val.1 (Finset.mem_univ _)) (test e.val.2 (Finset.mem_univ _))
  apply (flatDividingSubwalls_aux_trial.and a.stable.scratch separate (flatDividingSubwalls_aux_trial.and a.stable.scratch conn adj)).congr
  intro i
  exact and_congr_left fun _ ↦
    ⟨fun f j k ne ↦ f ⟨(j,k),ne⟩,fun f e ↦ f e.property⟩

end

section

open Set

variable {p t c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- A family of fixed cardinality can be searched by testing the
-- branch sets directly, without listing the vertices of a path in
-- every possible order.
def flatDividingSubwalls_aux_respects {J : Type} (f : U → J) (A : Set U) :=
  ∀ x y, f x = f y → x ∈ A → y ∈ A

private theorem flatDividingSubwalls_aux_respects.recover {J : Type} {f : U → J} {A : Set U}
    (ok : flatDividingSubwalls_aux_respects f A) : f ⁻¹' (f '' A) = A := by
  ext y
  exact ⟨fun ⟨x,h,e⟩ ↦ ok _ _ e h,fun h ↦ ⟨y,h,rfl⟩⟩

-- Graph Minors XIII (9.2). After cutting the retained paths at
-- their incidences, the fixed labels determine the possible unions
-- of pieces, even if the pieces have arbitrarily many vertices.
end

section

open Shared Set

variable {p t k c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- If none of the translates passes the tests, retain the failure
-- statement for every subwall, independently of the representation
-- of its paths and the enumeration used in the search.
theorem flatDividingSubwalls_aux_archive.tryDeletion (a : flatDividingSubwalls_aux_archive c d P) (hh : 2 ≤ h) (he : Even h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ z, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (mask : flatDividingSubwalls_aux_maskKey P .vertices D)
    (small : ∀ i w, P i w → (D i).ncard < k)
    (miss : flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ ¬ ∃ X ⊆ D i, ∃ W, flatFamily i.H p t h X W)
      (flatDividingSubwalls_aux_accepted p t h)) : flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let _ := flatDividingSubwalls_aux_mapFinite (r+1) h
  let J := Set (Fin k) × (Fin t → flatDividingSubwalls_aux_map (r+1) h)
  let valid (j : J) := flatDividingSubwalls_aux_valid p hh D j.1 j.2
  obtain ⟨Q,pass,b,sub⟩ := a.grow (c+5)
  obtain ⟨T,build,g,keep,lookup⟩ := b.subsets (k := k) (by omega) D (mask.restrict sub)
  have prior : ∀ i w, T i w → P i w := fun _ _ q ↦ sub _ _ (keep _ _ q)
  have labels (z) : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt T .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z) :=
    (tags z).pull id (fun _ _ u ↦ ⟨prior _ _ u.1,u.2⟩)
  have test (j : J) : flatDividingSubwalls_aux_trial r T (valid j) :=
    flatDividingSubwalls_aux_trial.validate g (by omega) hh he M idx labels (steps.restrict prior) D j.1
      (lookup j.1 .vertices Sigma.snd (g.stable.row .vertices))
      (lookup j.1 .edges (fun z ↦ z.1.G.tail z.2) g.stable.tail)
      (lookup j.1 .edges (fun z ↦ z.1.G.head z.2) g.stable.head) j.2
  apply (pass.seq build).schedule.seq
  apply flatDividingSubwalls_aux_schedule.select g.stable.scratch valid test
  · intro j
    have cut : flatDividingSubwalls_aux_maskKey T .vertices (fun i ↦ flatDividingSubwalls_aux_part (D i) j.1) :=
      lookup j.1 .vertices Sigma.snd (g.stable.row .vertices)
    exact (g.condition (valid j)).outputWalls hh M idx
      (fun z ↦ (labels z).pull id fun _ _ u ↦ ⟨u.1.1,u.2⟩)
      (steps.restrict fun _ _ u ↦ prior _ _ u.1) (cut.restrict fun _ _ u ↦ u.1) j.2
      (fun _ _ u ↦ u.2)
  apply miss.strengthen
  rintro i w ⟨q,failed⟩
  have input := prior i w q
  refine ⟨input,?_⟩
  rintro ⟨X,inc,W,num,apart,good⟩
  obtain ⟨Y,eq⟩ := flatDividingSubwalls_aux_canPick (small i w input) inc
  choose f same using fun j ↦ flatDividingSubwalls_aux_represents i.full.2.2 hh (good j).1
  have walls : flatDividingSubwalls_aux_translates hh f i = W := (funext same).symm
  apply failed (Y,f)
  change flatFamily i.H p t h (flatDividingSubwalls_aux_part (D i) Y) (flatDividingSubwalls_aux_translates hh f i)
  rw [eq,walls]
  exact ⟨num,apart,good⟩

end

section

open Set Shared

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}

private theorem flatDividingSubwalls_aux_archive.compass (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1))
    {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} (edges : flatDividingSubwalls_aux_maskKey P .edges A)
    (live : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).vertices))
    (rim : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).rim)) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+3) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ (W i).compass (A i)) := by
  have allow : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).rimᶜ) := flatDividingSubwalls_aux_pred.neg rim
  have seed : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).vertices \ (W i).rim) :=
    flatDividingSubwalls_aux_pred.and live allow
  obtain ⟨Q,run,b,keep,path⟩ := a.reach gap edges allow seed (fun _ _ h ↦ h.2)
  exact ⟨Q,run,b,keep,flatDividingSubwalls_aux_pred.or (rim.restrict keep) path⟩

-- Graph Minors XIII (9.4), step 3. Test division separately from
-- flatness, since a failure of each leads to a different construction.
private theorem flatDividingSubwalls_aux_trial.division (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (sub : ∀ i, subwall i.H (W i))
    {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)} (edges : flatDividingSubwalls_aux_maskKey P .edges A)
    (host : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices))
    (live : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).vertices))
    (rim : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).rim)) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ dividing i.H (W i) (A i)) := by
  obtain ⟨Q,run,b,keep,inside⟩ := a.compass gap W edges live rim
  have outside : flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ i.H.vertices \ (W i).vertices) :=
    flatDividingSubwalls_aux_pred.and (host.restrict keep) (flatDividingSubwalls_aux_pred.neg (live.restrict keep))
  apply ((flatDividingSubwalls_aux_trial.disjoint b.stable inside outside).prepend run keep).congr
  intro i
  erw [flatDividingSubwalls_aux_divIff (sub i),Set.disjoint_left]
  exact ⟨fun off _ u ↦ by_contra fun e ↦ off u.1 ⟨u.2,e⟩,
    fun inc _ h u ↦ u.2 (inc ⟨h,u.1⟩)⟩

def flatDividingSubwalls_aux_allowed (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (i : flatDividingSubwalls_aux_inp r) :=
  i.G.induced (X i)ᶜ ∪ i.H.steps

def flatDividingSubwalls_aux_wallAt (hh : 2 ≤ h) (f : flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  flatDividingSubwalls_aux_make i.H i.full.2.2 hh f

private theorem flatDividingSubwalls_aux_archive.equipped (a : flatDividingSubwalls_aux_archive c d P)
    (hh : 2 ≤ h) (he : Even h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ z, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} (mask : flatDividingSubwalls_aux_maskKey P .vertices X)
    (f : flatDividingSubwalls_aux_map (r+1) h) :
    let W := flatDividingSubwalls_aux_wallAt hh f
    ∃ T, flatDividingSubwalls_aux_pass r P T ∧ flatDividingSubwalls_aux_archive (c+1) (d+(c+4)) T ∧ (∀ i w, T i w → P i w) ∧
      flatDividingSubwalls_aux_trial r T (fun i ↦ dividing i.H (W i) (flatDividingSubwalls_aux_allowed X i)) ∧
      flatDividingSubwalls_aux_schedule r T (fun i M ↦ (∃ w, T i w ∧ M 19 = w 38) ∧
        flatDividingSubwalls_aux_siteReady (i := i) (T i) (W i) (flatDividingSubwalls_aux_allowed X i) M) := by
  intro W
  obtain ⟨Q,up,b,sub⟩ := a.grow (c+4)
  obtain ⟨T,run,g,keep,cut⟩ := b.mark (by omega) (mask.restrict sub)
  have prior : ∀ i w, T i w → P i w := fun _ _ q ↦ sub _ _ (keep _ _ q)
  have read (z) : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt T .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z) :=
    (tags z).pull id fun _ _ q ↦ ⟨prior _ _ q.1,q.2⟩
  have left := cut .edges (fun z ↦ z.1.G.tail z.2) g.stable.tail
  have right := cut .edges (fun z ↦ z.1.G.head z.2) g.stable.head
  have edges : flatDividingSubwalls_aux_maskKey T .edges (flatDividingSubwalls_aux_allowed X) :=
    (left.neg.and right.neg).or (steps.restrict prior)
  have host : flatDividingSubwalls_aux_maskKey T .vertices (fun i ↦ i.H.vertices) := by
    apply (flatDividingSubwalls_aux_pred.table read (fun z ↦ z ≠ none)).congr
    intro z
    erw [ne_eq,flatDividingSubwalls_aux_tagsNone (M := M z.1) z.2,not_not,(flatDividingSubwalls_aux_ranges (idx z.1)).1]
    rfl
  have live : flatDividingSubwalls_aux_maskKey T .vertices (fun i ↦ (W i).vertices) := by
    apply (flatDividingSubwalls_aux_pred.table read (flatDividingSubwalls_aux_inWall f)).congr
    exact fun z ↦ flatDividingSubwalls_aux_readVertices z.1.full.2.2 hh f (idx z.1) z.2
  have rim : flatDividingSubwalls_aux_maskKey T .vertices (fun i ↦ (W i).rim) := by
    apply (flatDividingSubwalls_aux_pred.table read (flatDividingSubwalls_aux_inRim f)).congr
    exact fun z ↦ flatDividingSubwalls_aux_readRim z.1.full.2.2 hh f (idx z.1) z.2
  have inner (i : flatDividingSubwalls_aux_inp r) : subwall i.H (W i) := flatDividingSubwalls_aux_made i.H i.full.2.2 hh he f
  have div := flatDividingSubwalls_aux_trial.division g (by omega) W inner edges host live rim
  refine ⟨T,up.seq run,g,prior,div,?_⟩
  choose x corner' _inj _rim using fun i ↦ flatDividingSubwalls_aux_corners (W := W i) (inner i).1
  apply g.equip (by omega) W (flatDividingSubwalls_aux_allowed X) x corner' _ edges host live rim
  intro j
  obtain ⟨q,same⟩ := flatDividingSubwalls_aux_cornerPoint hh he j
  apply (flatDividingSubwalls_aux_pred.table read (flatDividingSubwalls_aux_here (f.val q))).congr
  intro z
  erw [flatDividingSubwalls_aux_hereIff (idx z.1) _ z.2,Set.mem_singleton_iff,same (W z.1) _ (corner' z.1)]
  exact eq_comm

theorem flatDividingSubwalls_aux_archive.verdicts (a : flatDividingSubwalls_aux_archive c d P)
    (hh : 2 ≤ h) (he : Even h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ z, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} (mask : flatDividingSubwalls_aux_maskKey P .vertices X)
    (f : flatDividingSubwalls_aux_map (r+1) h) :
    let W := flatDividingSubwalls_aux_wallAt hh f
    flatDividingSubwalls_aux_trial r P (fun i ↦ dividing i.H (W i) (flatDividingSubwalls_aux_allowed X i)) ∧
      flatDividingSubwalls_aux_trial r P (fun i ↦ dividing i.H (W i) (flatDividingSubwalls_aux_allowed X i) ∧ ¬ (W i).flat (flatDividingSubwalls_aux_allowed X i)) := by
  intro W
  obtain ⟨T,pre,g,prior,div,ready⟩ := a.equipped hh he M idx tags steps mask f
  have inner (i : flatDividingSubwalls_aux_inp r) : subwall i.H (W i) := flatDividingSubwalls_aux_made i.H i.full.2.2 hh he f
  have good := flatDividingSubwalls_aux_trial.wall W (flatDividingSubwalls_aux_allowed X) inner (ready.weaken (fun _ _ q ↦ q.2))
  have start := pre.schedule
  refine ⟨div.prepend start prior,?_⟩
  apply ((flatDividingSubwalls_aux_trial.and g.stable.scratch div (good.neg g.stable.scratch)).prepend start prior).congr
  intro i
  exact and_congr_right fun hdiv ↦ not_congr (and_iff_left hdiv)

end

section

open Set Shared

variable {p t c d k z : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- Graph Minors XIII (9.3) and (9.6). If fewer than k walls are
-- nondividing, discard them before applying the count in (9.6).
private theorem flatDividingSubwalls_aux_failedTests [Finite U] {H : Wall G r} (W : Fin n → Wall G (h+1))
    {X : Set U} (small : X.ncard < p.choose 2)
    (many : t + p.choose 2 + z + k ≤ n)
    (apart : Pairwise (fun i j ↦ Disjoint (W i).vertices (W j).vertices))
    (sub : ∀ i, subwall H (W i))
    (none : ¬ ∃ V, flatFamily H p t h X V)
    (few : ∀ e : Fin k ↪ Fin n, ¬ ∀ j, ¬ dividing H (W (e j)) (G.induced Xᶜ ∪ H.steps)) :
    ∃ e : Fin z ↪ Fin n, ∀ j, dividing H (W (e j)) (G.induced Xᶜ ∪ H.steps) ∧
      ¬ (W (e j)).flat (G.induced Xᶜ ∪ H.steps) := by
  let L := {i | dividing H (W i) (G.induced Xᶜ ∪ H.steps)}
  have lt : Lᶜ.ncard < k := by
    by_contra! le
    obtain ⟨e,good⟩ := flatDividingSubwalls_aux_pick Lᶜ le
    exact few e good
  have count := ncard_add_ncard_compl L
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at count
  obtain ⟨e,good⟩ := flatDividingSubwalls_aux_pick (t := t+p.choose 2+z) L (by omega)
  rcases flatDividingSubwalls_aux_choose (H := H) (W ∘ e) small (le_refl (t+p.choose 2+z))
      (fun _ _ ne ↦ apart (e.injective.ne ne)) (fun i ↦ sub (e i)) good with yes|bad
  · obtain ⟨_,ok⟩ := yes
    exact (none ⟨_,ok⟩).elim
  obtain ⟨f,fail⟩ := bad
  exact ⟨f.trans e,fun i ↦ ⟨good _,fail i⟩⟩

def flatDividingSubwalls_aux_escapes (hh : 2 ≤ h) (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u))
    (f : Fin k → flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  ∀ j, ¬ dividing i.H (flatDividingSubwalls_aux_wallAt hh (f j) i) (flatDividingSubwalls_aux_allowed X i)

def flatDividingSubwalls_aux_crosses (hh : 2 ≤ h) (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u))
    (f : Fin z → flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  ∀ j, dividing i.H (flatDividingSubwalls_aux_wallAt hh (f j) i) (flatDividingSubwalls_aux_allowed X i) ∧
    ¬ (flatDividingSubwalls_aux_wallAt hh (f j) i).flat (flatDividingSubwalls_aux_allowed X i)

-- Each list of test walls is fixed. The branches of the computation
-- select the sublist for (9.2) or the sublist for (9.1).
theorem flatDividingSubwalls_aux_archive.failed (a : flatDividingSubwalls_aux_archive c d P)
    (hh : 2 ≤ h) (he : Even h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ u, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = u))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)} (mask : flatDividingSubwalls_aux_maskKey P .vertices X)
    (small : ∀ i w, P i w → (X i).ncard < p.choose 2)
    (f : Fin n → flatDividingSubwalls_aux_map (r+1) h)
    (many : t + p.choose 2 + z + k ≤ n)
    (apart : ∀ i w, P i w → Pairwise (fun j l ↦ Disjoint
      (flatDividingSubwalls_aux_wallAt hh (f j) i).vertices (flatDividingSubwalls_aux_wallAt hh (f l) i).vertices))
    (none : ∀ i w, P i w → ¬ ∃ V, flatFamily i.H p t h (X i) V)
    (escape : ∀ e : Fin k ↪ Fin n, flatDividingSubwalls_aux_schedule r
      (fun i w ↦ P i w ∧ flatDividingSubwalls_aux_escapes hh X (f ∘ e) i) (flatDividingSubwalls_aux_accepted p t h))
    (cross : ∀ e : Fin z ↪ Fin n, flatDividingSubwalls_aux_schedule r
      (fun i w ↦ P i w ∧ flatDividingSubwalls_aux_crosses hh X (f ∘ e) i) (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  have test (j) := a.verdicts hh he M idx tags steps mask (f j)
  let A (e : Fin k ↪ Fin n) := flatDividingSubwalls_aux_escapes hh X (f ∘ e)
  let C (e : Fin z ↪ Fin n) := flatDividingSubwalls_aux_crosses hh X (f ∘ e)
  have nondiv (e : Fin k ↪ Fin n) : flatDividingSubwalls_aux_trial r P (A e) :=
    flatDividingSubwalls_aux_trial.all (R := fun j i ↦ ¬ dividing i.H (flatDividingSubwalls_aux_wallAt hh (f (e j)) i)
      (flatDividingSubwalls_aux_allowed X i)) a.stable.scratch (fun j ↦ (test (e j)).1.neg a.stable.scratch)
  have nonflat (e : Fin z ↪ Fin n) : flatDividingSubwalls_aux_trial r P (C e) :=
    flatDividingSubwalls_aux_trial.all (R := fun j i ↦ dividing i.H (flatDividingSubwalls_aux_wallAt hh (f (e j)) i) (flatDividingSubwalls_aux_allowed X i) ∧
      ¬ (flatDividingSubwalls_aux_wallAt hh (f (e j)) i).flat (flatDividingSubwalls_aux_allowed X i)) a.stable.scratch
      (fun j ↦ (test (e j)).2)
  apply flatDividingSubwalls_aux_schedule.select a.stable.scratch A nondiv escape
  apply (flatDividingSubwalls_aux_schedule.first Finset.univ C (fun e _ ↦ nonflat e) (fun e _ ↦ cross e)).strengthen
  rintro i w ⟨q,few⟩
  obtain ⟨e,ok⟩ := flatDividingSubwalls_aux_failedTests (H := i.H) (fun j ↦ flatDividingSubwalls_aux_wallAt hh (f j) i)
    (small i w q) many (apart i w q) (fun j ↦ flatDividingSubwalls_aux_made i.H i.full.2.2 hh he (f j))
    (none i w q) few
  exact ⟨q,e,Finset.mem_univ _,ok⟩

end

section

open Set Shared

variable {p t k δ : ℕ}

-- Graph Minors XIII (9.6). Use a whole square array at each of the
-- separated positions. If an array gives crosses everywhere, the rows
-- and columns are already in the order required for (9.1).
structure flatDividingSubwalls_aux_sheet (r h p n δ : ℕ) where
  side : ℕ
  x : Fin p → ℕ
  y : Fin n → Fin p → ℕ
  origin : ℕ
  extent : ℕ
  room : origin + extent < r+1
  arrays : ∀ j, flatDividingSubwalls_aux_ShortTestArray (r+1) (h+1) δ origin extent side x (y j)
  separate : ∀ j k, j < k → ∀ a b, y j a + side < y k b
  maps : Fin n → Fin p × Fin p → flatDividingSubwalls_aux_map (r+1) h
  coords : ∀ j e q, ((maps j e).val q).val =
    (q.val.1 + (x e.2 + 8 + δ),q.val.2 + (y j e.1 + 8 + δ))

theorem flatDividingSubwalls_aux_sheets (n p h δ : ℕ) (hh : 2 ≤ h) (he : Even h) :
    ∃ r, Even r ∧ p^2+2 ≤ r ∧ Nonempty (flatDividingSubwalls_aux_sheet r h p (n+1) δ) := by
  have odd : (h+1)%2 = 1 := by obtain ⟨m,hm⟩ := he; omega
  obtain ⟨l,place⟩ := flatDividingSubwalls_aux_manyArrays n p (h+1) δ (by omega) odd
  let r := 2*(p^2 + l + δ + 3)
  obtain ⟨w,x,y,arr,sep⟩ := place (r+1) (δ+2) (by omega) (by unfold r; omega) (by omega)
  have translate (j : Fin (n+1)) (e : Fin p × Fin p) :
      ∃ f : flatDividingSubwalls_aux_map (r+1) h, ∀ q, (f.val q).val =
        (q.val.1 + (x e.2 + 8 + δ),q.val.2 + (y j e.1 + 8 + δ)) := by
    let a := x e.2 + 8 + δ
    let b := y j e.1 + 8 + δ
    have fit := (arr j).fits e.1 e.2
    have u := fit.bigX
    have v := fit.bigY
    have right := fit.right
    have bottom := fit.bottom
    have low : 0 < b := by unfold b; omega
    have wide : a + 2*(h+1) ≤ 2*(r+1) := by unfold a; omega
    have high : b+h+1 < r+1 := by unfold b; omega
    let f : Point (h+1) → Point (r+1) := fun q ↦ ⟨(q.val.1+a,q.val.2+b),by
      obtain ⟨i,j,k,l,_⟩ := q.property
      simp only [ne_eq,Prod.ext_iff]
      omega⟩
    exact ⟨⟨f,a,b,(arr j).evenX e.2,(arr j).evenY e.1,wide,high.le,fun _ ↦ rfl⟩,fun _ ↦ rfl⟩
  choose maps coords using translate
  exact ⟨r,even_two_mul _,by unfold r; omega,⟨⟨w,x,y,δ+2,l,by unfold r; omega,arr,sep,maps,coords⟩⟩⟩

theorem flatDividingSubwalls_aux_sheet.location (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (hh : 2 ≤ h) (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Fin p × Fin p)
    {v : Fin i.u} (inside : v ∈ (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i).vertices) :
    ∃ q, i.H.owns q v ∧ s.x e.2 + δ < q.val.1 ∧ q.val.1 ≤ s.x e.2 + s.side ∧
      s.y j e.1 + δ < q.val.2 ∧ q.val.2 ≤ s.y j e.1 + s.side := by
  have box (q : Point (h+1)) :
      let u := (s.maps j e).val q
      s.x e.2 + δ < u.val.1 ∧ u.val.1 ≤ s.x e.2 + s.side ∧
        s.y j e.1 + δ < u.val.2 ∧ u.val.2 ≤ s.y j e.1 + s.side := by
    obtain ⟨a,b,c,d,_⟩ := q.property
    have fit := (s.arrays j).fits e.1 e.2
    have u := fit.bigX
    have v := fit.bigY
    simp only [s.coords]
    omega
  rcases inside with ⟨q,rfl⟩|hpath
  · exact ⟨_,.inl rfl,box q⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hpath
  exact ⟨_,.inr ⟨flatDividingSubwalls_aux_routeMap i.H i.full.2.2 (s.maps j e) a.val,rfl,ha⟩,box a.val.val.1⟩

theorem flatDividingSubwalls_aux_sheet.far (s : flatDividingSubwalls_aux_sheet r h p n δ) (hh : 2 ≤ h) (i : flatDividingSubwalls_aux_inp r)
    {j k : Fin n} (ne : j ≠ k) (e f : Fin p × Fin p)
    {u v} (hu : u ∈ (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i).vertices)
    (hv : v ∈ (flatDividingSubwalls_aux_wallAt hh (s.maps k f) i).vertices) : flatDividingSubwalls_aux_gap i.H δ u v := by
  intro a b ha hb
  obtain ⟨q,hq,_,_,lo,hi⟩ := s.location hh i j e hu
  obtain ⟨t,ht,_,_,lo',hi'⟩ := s.location hh i k f hv
  obtain rfl := regularSquare_aux_owners i.H hq ha
  obtain rfl := regularSquare_aux_owners i.H ht hb
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  unfold Nat.dist
  rcases lt_or_gt_of_ne ne with lt|lt
  · have := s.separate j k lt e.1 f.1
    omega
  have := s.separate k j lt f.1 e.1
  omega

theorem flatDividingSubwalls_aux_sheet.disjoint (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (hh : 2 ≤ h) (i : flatDividingSubwalls_aux_inp r) (f : Fin n → Fin p × Fin p) :
    Pairwise (fun j k ↦ Disjoint (flatDividingSubwalls_aux_wallAt hh (s.maps j (f j)) i).vertices
      (flatDividingSubwalls_aux_wallAt hh (s.maps k (f k)) i).vertices) := by
  intro j k ne
  refine Set.disjoint_left.mpr fun v a b ↦ ?_
  obtain ⟨q,hq,_⟩ := s.location hh i j (f j) a
  have bad := s.far hh i ne (f j) (f k) a b q q hq hq
  simp [wallDist,Nat.dist] at bad

end

section

open Set Shared

variable {p t c d k δ : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

structure flatDividingSubwalls_aux_registers (c d : ℕ) (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) where
  bank : flatDividingSubwalls_aux_archive c d P
  M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1)
  idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i)
  tags : ∀ u, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = u)
  steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps)
  mask : flatDividingSubwalls_aux_maskKey P .vertices X

variable {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

theorem flatDividingSubwalls_aux_registers.limit {Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {a b : ℕ}
    (R : flatDividingSubwalls_aux_registers c d P X) (bank : flatDividingSubwalls_aux_archive a b Q)
    (keep : ∀ i w, Q i w → P i w) : Nonempty (flatDividingSubwalls_aux_registers a b Q X) :=
  ⟨⟨bank,R.M,R.idx,fun u ↦ (R.tags u).pull id (fun _ _ q ↦ ⟨keep _ _ q.1,q.2⟩),
    R.steps.restrict keep,R.mask.restrict keep⟩⟩

def flatDividingSubwalls_aux_registers.whereIs (R : flatDividingSubwalls_aux_registers c d P X) (F : flatDividingSubwalls_aux_inp r → Prop) :
    flatDividingSubwalls_aux_registers c d (fun i w ↦ P i w ∧ F i) X :=
  ⟨R.bank.condition _,R.M,R.idx,fun u ↦ (R.tags u).pull id (fun _ _ q ↦ ⟨q.1.1,q.2⟩),
    R.steps.restrict (fun _ _ q ↦ q.1),R.mask.restrict (fun _ _ q ↦ q.1)⟩

def flatDividingSubwalls_aux_samples (s : flatDividingSubwalls_aux_sheet r h p n δ) (f : Fin n → Fin p × Fin p) :=
  fun j ↦ s.maps j (f j)

-- Graph Minors XIII (9.4), step 3, and (9.7). First try every
-- subset of the recorded centres. On failure, either a whole array
-- supplies crosses or one can choose a cell without a cross in each
-- array and run the count of (9.6) on just those cells.
end

section

open Set

variable {p t k l m δ c d a b : ℕ} {P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- The number in an arm column is zero off the path and otherwise
-- one plus its position from the centre. The order is needed when
-- cutting an arm at its first intersection in (7.5).
def flatDividingSubwalls_aux_rankedArm (T : Path G) (rank : U → ℕ) :=
  (∀ j, rank (T.v j) = j.val+1) ∧ ∀ v, v ∉ range T.v → rank v = 0

structure flatDividingSubwalls_aux_saved (l m : ℕ) (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)) where
  center : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)
  rank : Fin l → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ
  read : flatDividingSubwalls_aux_maskKey P .vertices center
  arms : ∀ j, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ rank j z.1 z.2)
  spec : ∀ i w, P i w → ∃ (v : Fin i.u) (u : Fin l → Fin i.u) (T : Fin l → Path i.G),
    center i = {v} ∧ (∀ j, u j ∈ i.H.vertices ∧ v ≠ u j ∧ (T j).between v (u j) ∧
      Disjoint (T j).internal i.H.vertices ∧ range (T j).e ⊆ A i \ i.H.steps) ∧
    Pairwise (fun j k ↦ flatDividingSubwalls_aux_gap i.H m (u j) (u k)) ∧
    Pairwise (fun j k ↦ Disjoint (range (T j).v \ {v}) (range (T k).v \ {v})) ∧
    (∀ j, flatDividingSubwalls_aux_rankedArm (T j) (rank j i)) ∧
    -- The selected ends lie in the test walls. Keep their margin
    -- when passing from these walls to the smaller wall in (7.6).
    ∀ j q, i.H.owns q (u j) → m ≤ q.val.1 ∧ q.val.1 + m ≤ 2*(r+1) ∧
      m ≤ q.val.2 ∧ q.val.2 + m ≤ r+1

private def flatDividingSubwalls_aux_saved.retain {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
    (S : flatDividingSubwalls_aux_saved l m P A) (keep : ∀ i w, Q i w → P i w) :
    flatDividingSubwalls_aux_saved l m Q (fun _ ↦ univ) where
  center := S.center
  rank := S.rank
  read := S.read.restrict keep
  arms j := (S.arms j).pull id (fun _ _ q ↦ ⟨keep _ _ q.1,q.2⟩)
  spec := by
    intro i w q
    obtain ⟨v,u,T,one,arm,far,dis,key⟩ := S.spec i w (keep i w q)
    refine ⟨v,u,T,one,?_,far,dis,key⟩
    intro j
    obtain ⟨mem,diff,ends,off,steps⟩ := arm j
    exact ⟨mem,diff,ends,off,fun _ h ↦ ⟨trivial,(steps h).2⟩⟩

private theorem flatDividingSubwalls_aux_saved.fresh (pos : 0 < l)
    (S : flatDividingSubwalls_aux_saved l m P (flatDividingSubwalls_aux_allowed X)) (i w) (q : P i w) :
    ∃ v ∉ X i, S.center i = {v} := by
  obtain ⟨v,u,T,one,arm,far,dis,_⟩ := S.spec i w q
  have star : flatDividingSubwalls_aux_star i.H l (flatDividingSubwalls_aux_gap i.H m) (flatDividingSubwalls_aux_allowed X i) v :=
    ⟨u,T,arm,far,dis⟩
  exact ⟨v,(flatDividingSubwalls_aux_newCenter pos star).1,one⟩

structure flatDividingSubwalls_aux_stock (l m j : ℕ) (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) where
  entry : Fin j → flatDividingSubwalls_aux_saved l m P (fun _ ↦ univ)
  cover : ∀ i w, P i w → X i = ⋃ k, (entry k).center i
  size : ∀ i w, P i w → (X i).ncard = j

def flatDividingSubwalls_aux_stock.empty (l m : ℕ) (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) :
    flatDividingSubwalls_aux_stock l m 0 P (fun _ ↦ ∅) :=
  ⟨Fin.elim0,by simp,by simp⟩

def flatDividingSubwalls_aux_stock.add {j : ℕ} (L : flatDividingSubwalls_aux_stock l m j P X) (pos : 0 < l)
    (keep : ∀ i w, Q i w → P i w) (S : flatDividingSubwalls_aux_saved l m Q (flatDividingSubwalls_aux_allowed X)) :
    flatDividingSubwalls_aux_stock l m (j+1) Q (fun i ↦ S.center i ∪ X i) where
  entry := Fin.cons (S.retain (Q := Q) (fun _ _ q ↦ q)) (fun i ↦ (L.entry i).retain keep)
  cover := by
    intro i w q
    ext x
    simp [L.cover i w (keep i w q), Fin.exists_fin_succ, flatDividingSubwalls_aux_saved.retain]
  size := by
    intro i w q
    obtain ⟨v,hv,one⟩ := S.fresh pos i w q
    rw [one,singleton_union,ncard_insert_of_notMem hv,L.size i w (keep i w q)]

-- Graph Minors XIII (9.3)–(9.4). Only the next iteration needs
-- access to the accumulated arms. A successful clique construction
-- can terminate the computation at any step.
end

section

open Set Shared Shared.WallGraph

variable {u m p : ℕ} {Γ : Graph (Fin u) (Fin m)}

-- Graph Minors XIII (7.4) and (9.1). The branch sets start on the
-- wall channels. For each ordered pair, add the portion of the joining
-- set reachable from the first channel without entering the second.
private def flatDividingSubwalls_aux_corridor (A : Fin p → Set U) (B : Requests p → Set U) (i : Fin p) :=
  A i ∪ {v | ∃ j, v ∈ B (i,j) ∧ v ∉ A j}

def flatDividingSubwalls_aux_extendBranch (Γ : Graph (Fin u) (Fin m))
    (A : Fin p → Set (Fin u)) (B : Requests p → Set (Fin u)) (i : Fin p) :=
  flatDividingSubwalls_aux_reached Γ (flatDividingSubwalls_aux_corridor A B i) univ (A i)

private theorem flatDividingSubwalls_aux_reached.connected {D Y : Set (Fin u)}
    (sub : Y ⊆ D) (conn : Γ.connected Y univ) :
    Γ.connected (flatDividingSubwalls_aux_reached Γ D univ Y) univ := by
  let R := flatDividingSubwalls_aux_reached Γ D univ Y
  have base : Y ⊆ R := fun x hx ↦ ⟨x,hx,sub hx,sub hx,.refl⟩
  have path {x v : Fin u} (hx : x ∈ Y) (walk : Γ.reaches D univ x v) :
      Γ.reaches R univ x v := by
    have gen := walk.2.2
    clear walk
    induction gen with
    | refl => exact ⟨base hx,base hx,.refl⟩
    | @tail y z steps edge ih =>
      have hz : z ∈ R := ⟨x,hx,sub hx,edge.2.1,steps.tail edge⟩
      exact ⟨base hx,hz,ih.2.2.tail ⟨ih.2.1,hz,edge.2.2⟩⟩
  refine ⟨conn.1.mono base,?_⟩
  rintro _ ⟨x,hx,hv⟩ _ ⟨y,hy,hw⟩
  exact deepDiskOrApexGrid_aux_then (deepDiskOrApexGrid_aux_rev (path hx hv))
    (deepDiskOrApexGrid_aux_then (flatDividingSubwalls_aux_widen base (conn.2 x hx y hy)) (path hy hw))

private theorem flatDividingSubwalls_aux_extendBranch.oriented (A : Fin p → Set (Fin u)) (B : Requests p → Set (Fin u))
    (tied : ∀ i, Tied Γ.tail Γ.head univ (A i))
    (apart : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (nonempty : ∀ i, (A i).Nonempty)
    (contact : ∀ i : Requests p, i.1 < i.2 → Contacts Γ.tail Γ.head (B i) (A i.1) (A i.2))
    (disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (outside : ∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (B i) (A j)) :
    Model Γ (clique p) (flatDividingSubwalls_aux_extendBranch Γ A B) := by
  have base (i) : A i ⊆ flatDividingSubwalls_aux_extendBranch Γ A B i :=
    fun x hx ↦ ⟨x,hx,.inl hx,.inl hx,.refl⟩
  have stays (i) : flatDividingSubwalls_aux_extendBranch Γ A B i ⊆ flatDividingSubwalls_aux_corridor A B i :=
    fun _ ⟨_,_,walk⟩ ↦ walk.2.1
  have avoids (i k j : Fin p) (diff : i ≠ j) {v} (hv : v ∈ B (i,k)) (off : v ∉ A k) :
      v ∉ A j := by
    by_cases eq : k = j
    · exact eq ▸ off
    exact Set.disjoint_left.mp (outside (i,k) j diff eq) hv
  refine ⟨?_,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro v vi vj
    rcases stays i vi with a|⟨k,b,c⟩ <;> rcases stays j vj with d|⟨l,e,f⟩
    · exact Set.disjoint_left.mp (apart ne) a d
    · exact avoids j l i ne.symm e f a
    · exact avoids i k j ne b c d
    exact Set.disjoint_left.mp (disj (show (i,k) ≠ (j,l) from fun eq ↦ ne (congrArg Prod.fst eq))) b e
  · intro i
    exact flatDividingSubwalls_aux_reached.connected subset_union_left (flatDividingSubwalls_aux_connected (tied i) (nonempty i))
  intro e
  let i := e.val.1
  let j := e.val.2
  have diff : i ≠ j := e.property.ne
  obtain ⟨S,sub,ts,⟨x,xs,xa⟩,off,edge⟩ :=
    splitContact Γ.tail Γ.head (B (i,j)) (A i) (A j) (apart diff) (contact (i,j) e.property)
  have inc : S ⊆ flatDividingSubwalls_aux_corridor A B i := fun v hv ↦
    .inr ⟨j,sub hv,Set.disjoint_left.mp off hv⟩
  have useS : S ⊆ flatDividingSubwalls_aux_extendBranch Γ A B i := fun v hv ↦
    ⟨x,xa,flatDividingSubwalls_aux_widen inc ((flatDividingSubwalls_aux_connected ts ⟨x,xs⟩).2 x xs v hv)⟩
  rcases edge with ⟨f,⟨l,r⟩|⟨l,r⟩⟩
  · exact ⟨f,_,_,useS l,base j r,.inl ⟨rfl,rfl⟩⟩
  exact ⟨f,_,_,useS r,base j l,.inr ⟨rfl,rfl⟩⟩

theorem flatDividingSubwalls_aux_extendBranch.model (A : Fin p → Set (Fin u)) (B : Requests p → Set (Fin u))
    (tied : ∀ i, Tied Γ.tail Γ.head univ (A i))
    (apart : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (contact : ∀ i, Contacts Γ.tail Γ.head (B i) (A i.1) (A i.2))
    (disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (outside : ∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (B i) (A j)) :
    Model Γ (clique p) (flatDividingSubwalls_aux_extendBranch Γ A B) := by
  refine flatDividingSubwalls_aux_extendBranch.oriented A B tied apart ?_ (fun i _ ↦ contact i) disj outside
  intro i
  obtain ⟨x,_,hx⟩ := (contact (i,i)).2.1
  exact ⟨x,hx⟩

end

section

open Set Shared Shared.WallGraph

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d p t : ℕ}

-- Process one fixed finite family of reachability questions. Each
-- propagation keeps the previous results in their original columns.
private theorem flatDividingSubwalls_aux_archive.reachMany (a : flatDividingSubwalls_aux_archive c d P)
    {J : Type} {S X : J → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
    (allow : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (S j))
    (seed : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (X j))
    (sub : ∀ j i, X j i ⊆ S j i) (L : Finset J) (room : c+3*L.card ≤ d) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+3*L.card) d Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ j ∈ L, flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ flatDividingSubwalls_aux_reached i.G (S j i) univ (X j i)) := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,mul_zero,add_zero]
    exact ⟨P,(flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ q ↦ q)).schedule,a,fun _ _ q ↦ q,by simp⟩
  | @insert j L fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,Nat.mul_succ,← add_assoc] at room ⊢
    obtain ⟨R,pre,b,old,seen⟩ := ih (by omega)
    have all : flatDividingSubwalls_aux_maskKey R .edges (fun _ ↦ univ) := flatDividingSubwalls_aux_pred.const True
    obtain ⟨T,run,g,keep,read⟩ :=
      b.reach room all ((allow j).restrict old) ((seed j).restrict old) (sub j)
    refine ⟨T,pre.seq run,g,fun _ _ q ↦ old _ _ (keep _ _ q),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact read
    exact (seen k h).restrict keep

private theorem flatDividingSubwalls_aux_archive.connectors (a : flatDividingSubwalls_aux_archive c d P)
    (A : ∀ i : flatDividingSubwalls_aux_inp r, Fin p → Set (Fin i.u))
    (B : ∀ i : flatDividingSubwalls_aux_inp r, Requests p → Set (Fin i.u))
    (bases : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ A i j))
    (links : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ B i j)) :
    ∃ b e Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive b e Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ j, flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ flatDividingSubwalls_aux_extendBranch i.G (A i) (B i) j) := by
  have corridors (j) : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ flatDividingSubwalls_aux_corridor (A i) (B i) j) := by
    apply flatDividingSubwalls_aux_pred.or (bases j)
    exact flatDividingSubwalls_aux_pred.some (P := flatDividingSubwalls_aux_rowAt P .vertices)
      (fun (k : Fin p) z ↦ z.2 ∈ B z.1 (j,k) ∧ z.2 ∉ A z.1 k)
      (fun k ↦ flatDividingSubwalls_aux_pred.and (links (j,k)) (flatDividingSubwalls_aux_pred.neg (bases k)))
  obtain ⟨R,start,b,old⟩ := a.grow (c+3*p)
  obtain ⟨Q,run,g,keep,read⟩ := b.reachMany
    (S := fun j i ↦ flatDividingSubwalls_aux_corridor (A i) (B i) j) (X := fun j i ↦ A i j)
    (fun j ↦ (corridors j).restrict old) (fun j ↦ (bases j).restrict old)
    (fun _ _ ↦ subset_union_left) Finset.univ (by simp)
  exact ⟨_,_,Q,start.schedule.seq run,g,fun _ _ q ↦ old _ _ (keep _ _ q),
    fun j ↦ read j (Finset.mem_univ _)⟩

-- It suffices that the channels and joining sets, before splitting
-- them at first contact, are unions of the classes of a finite labelling.
theorem flatDividingSubwalls_aux_archive.byConnectors (a : flatDividingSubwalls_aux_archive c d P) {J : Type} [Finite J]
    (f : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → J)
    (read : ∀ k, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ f z.1 z.2 = k))
    (ok : ∀ i w, P i w → ∃ A B, Model i.G (clique p) (flatDividingSubwalls_aux_extendBranch i.G A B) ∧
      (∀ j, flatDividingSubwalls_aux_respects (f i) (A j)) ∧ ∀ j, flatDividingSubwalls_aux_respects (f i) (B j)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  let K := (Fin p → Set J) × (Requests p → Set J)
  let A (k : K) (i : flatDividingSubwalls_aux_inp r) j := f i ⁻¹' k.1 j
  let B (k : K) (i : flatDividingSubwalls_aux_inp r) j := f i ⁻¹' k.2 j
  let C (k : K) (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_extendBranch i.G (A k i) (B k i)
  let yes (k : K) (i : flatDividingSubwalls_aux_inp r) := Model i.G (clique p) (C k i)
  have both (k : K) : flatDividingSubwalls_aux_trial r P (yes k) ∧
      flatDividingSubwalls_aux_schedule r (fun i w ↦ P i w ∧ yes k i) (flatDividingSubwalls_aux_accepted p t h) := by
    obtain ⟨b,e,Q,run,g,keep,branch⟩ := a.connectors (A k) (B k)
      (fun j ↦ flatDividingSubwalls_aux_pred.table read (fun z ↦ z ∈ k.1 j))
      (fun j ↦ flatDividingSubwalls_aux_pred.table read (fun z ↦ z ∈ k.2 j))
    refine ⟨(flatDividingSubwalls_aux_trial.clique g (C k) branch).prepend run keep,?_⟩
    apply (run.restrict (yes k)).seq
    exact (g.condition _).outputClique (C k)
      (fun j ↦ (branch j).restrict (fun _ _ q ↦ q.1)) (fun _ _ q ↦ q.2)
  let _ := Fintype.ofFinite K
  apply (flatDividingSubwalls_aux_schedule.first Finset.univ yes (fun k _ ↦ (both k).1)
    (fun k _ ↦ (both k).2)).strengthen
  intro i w q
  obtain ⟨U,V,minor,left,right⟩ := ok i w q
  let k : K := (fun j ↦ f i '' U j,fun j ↦ f i '' V j)
  have first : A k i = U := funext fun j ↦ (left j).recover
  have second : B k i = V := funext fun j ↦ (right j).recover
  refine ⟨q,k,Finset.mem_univ _,?_⟩
  unfold yes C
  rwa [first,second]

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site lo hi)

variable {W : WallGraph.Drawing G.tail G.head univ r} {x y w : ℕ}

-- Record the actual three sets in the cell extension. Their membership
-- tests use the two input strands and three fixed rectangles.
theorem flatDividingSubwalls_aux_extendedCell {H K E' : Set U} (sq : WallGraph.Square r x y w)
    (right : x+w+4 < 2*r) (bottom : y+w+4 < r)
    (dis : Disjoint H K) (a : Strand W E' (laneH x y w) col x (x+w) H)
    (b : Strand W E' (laneV x y w) Tracks.row y (y+w) K) :
    Cell W E' x y w (H ∪ cloth W (gapH r x y w)) (K ∪ cloth W (gapV r x y w))
      (cloth W (rect r x (x+w) y (y+w))) := by
  obtain ⟨l,t,_,_,wide⟩ := sq
  let L := cloth W (gapH r x y w)
  let D := cloth W (gapV r x y w)
  let F := cloth W (rect r x (x+w) y (y+w))
  have connL : Tied G.tail G.head univ L :=
    (clothTied _ _ _ _ W _ (by unfold gapH; apply rectConnected <;> omega)).1
  have connD : Tied G.tail G.head univ D :=
    (clothTied _ _ _ _ W _ (by unfold gapV; apply rectConnected <;> omega)).1
  have connF : Tied G.tail G.head univ F :=
    (clothTied _ _ _ _ W _ (by apply rectConnected <;> omega)).1
  obtain ⟨u,ex,hu⟩ := a.finish
  obtain ⟨v,ey,hv⟩ := b.finish
  have h₁ : laneH x y w u := a.within _ hu
  have h₂ : laneV x y w v := b.within _ hv
  unfold laneH at h₁
  unfold laneV at h₂
  have node {z : Site r} {S : Set (Site r)} (hz : z ∈ S) : W.nodes (.inl z) ∈ cloth W S :=
    ⟨.inl z,hz,rfl⟩
  have hl : W.nodes (.inl u) ∈ L := node (by
    simp only [gapH,rect,Perimeter.box,mem_ofPred_eq]; omega)
  have hd : W.nodes (.inl v) ∈ D := node (by
    simp only [gapV,rect,Perimeter.box,mem_ofPred_eq]; omega)
  have uf : W.nodes (.inl u) ∈ F := node (by simp only [rect,Perimeter.box,mem_ofPred_eq]; omega)
  have vf : W.nodes (.inl v) ∈ F := node (by simp only [rect,Perimeter.box,mem_ofPred_eq]; omega)
  have limitsL (z) (hz : W.nodes z ∈ L) :
      x+w ≤ col (owner W.d z) ∧ col (owner W.d z) ≤ x+w+4 ∧
      y+2 ≤ Tracks.row (owner W.d z) ∧ Tracks.row (owner W.d z) ≤ y+w-2 := flatDividingSubwalls_aux_shortOwner_inside hz
  have limitsD (z) (hz : W.nodes z ∈ D) :
      x+2 ≤ col (owner W.d z) ∧ col (owner W.d z) ≤ x+w-2 ∧
      y+w ≤ Tracks.row (owner W.d z) ∧ Tracks.row (owner W.d z) ≤ y+w+4 := flatDividingSubwalls_aux_shortOwner_inside hz
  refine ⟨?_,a.tied.merge connL ⟨_,hu,hl⟩,b.tied.merge connD ⟨_,hv,hd⟩,
    ⟨connF,⟨_,uf,.inl hu⟩,_,vf,.inl hv⟩,image_subset_range _ _,?_,
    fun _ hz ↦ flatDividingSubwalls_aux_shortOwner_inside hz,?_,?_,?_,?_,subset_union_right,subset_union_right⟩
  · apply Set.disjoint_left.mpr
    rintro z (a'|a') (b'|b')
    · exact Set.disjoint_left.mp dis a' b'
    · obtain ⟨k,rfl⟩ := image_subset_range _ _ b'
      have a₀ := a.within k a'
      have := limitsD k b'
      unfold laneH at a₀
      omega
    · obtain ⟨k,rfl⟩ := image_subset_range _ _ a'
      have b₀ := b.within k b'
      have := limitsL k a'
      unfold laneV at b₀
      omega
    obtain ⟨k,rfl⟩ := image_subset_range _ _ a'
    have := limitsD k b'
    have := limitsL k a'
    omega
  · exact union_subset (union_subset a.uses ((image_subset_range _ _).trans subset_union_left))
      (union_subset b.uses ((image_subset_range _ _).trans subset_union_left))
  · rintro z (hit|hit)
    · have := a.within z hit
      unfold laneH at this
      omega
    have := limitsL z hit
    omega
  · rintro z (hit|hit)
    · have := b.within z hit
      unfold laneV at this
      omega
    have := limitsD z hit
    omega
  · obtain ⟨z,hz,ok⟩ := a.start
    exact ⟨z,hz,.inl ok⟩
  obtain ⟨z,hz,ok⟩ := b.start
  exact ⟨z,hz,.inl ok⟩

end

section

open Set Shared Shared.WallGraph
open Shared.Wall (Site Link lo hi)

variable {J : Type} {p δ : ℕ} {f : U → J}

theorem flatDividingSubwalls_aux_respects.union {S T : Set U} (a : flatDividingSubwalls_aux_respects f S)
    (b : flatDividingSubwalls_aux_respects f T) : flatDividingSubwalls_aux_respects f (S ∪ T) :=
  fun x y eq ↦ Or.imp (a x y eq) (b x y eq)

theorem flatDividingSubwalls_aux_respects.all {I : Type} {S : I → Set U} (a : ∀ i, flatDividingSubwalls_aux_respects f (S i)) :
    flatDividingSubwalls_aux_respects f (⋃ i, S i) := by
  intro x y eq hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,a i x y eq hi⟩

theorem flatDividingSubwalls_aux_respects.marked {M : WallGraph.Drawing G.tail G.head univ r}
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (P : Site r → Prop) (Q : Link r → Prop) :
    flatDividingSubwalls_aux_respects f
      (M.nodes '' {m | Sum.elim P (fun k ↦ Q k.1) m}) := by
  rintro _ y eq ⟨u,hu,rfl⟩
  have same := tags _ _ eq
  have live : y ∈ range M.nodes := by
    by_contra h
    rw [flatDividingSubwalls_aux_tagAt,(flatDividingSubwalls_aux_tagsNone _).mpr h] at same
    cases u <;> simp [flatDividingSubwalls_aux_tagOf] at same
  obtain ⟨v,rfl⟩ := live
  rw [flatDividingSubwalls_aux_tagAt,flatDividingSubwalls_aux_tagAt] at same
  refine ⟨v,?_,rfl⟩
  rcases u with i|⟨i,k⟩ <;> rcases v with j|⟨j,l⟩ <;>
    simp only [flatDividingSubwalls_aux_tagOf,Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at same
  all_goals (cases same; exact hu)

theorem flatDividingSubwalls_aux_respects.cloth {M : WallGraph.Drawing G.tail G.head univ r}
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (S : Set (Site r)) : flatDividingSubwalls_aux_respects f (WallGraph.cloth M S) :=
  flatDividingSubwalls_aux_respects.marked tags (· ∈ S) (fun k ↦ lo r k ∈ S ∧ hi r k ∈ S)

-- Graph Minors XIII (9.1). Each cross meets the original wall
-- only in its own translate. On the four rays it can meet only
-- the specified ends. Keep the two path masks separate.
theorem flatDividingSubwalls_aux_sheet.routedCell (s : flatDividingSubwalls_aux_sheet r h p n δ)
    (hh : 2 ≤ h) (he : Even h) (i : flatDividingSubwalls_aux_inp r) (j : Fin n) (e : Requests p)
    {M : WallGraph.Drawing i.G.tail i.G.head univ (r+1)} (idx : flatDividingSubwalls_aux_index i.H M)
    {f : Fin i.u → J} (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    {D : Set (Fin i.m)} {c : Fin 4 → Fin i.u} {P Q : Path i.G}
    (div : dividing i.H (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i) D)
    (cross : flatDividingSubwalls_aux_cross (flatDividingSubwalls_aux_wallAt hh (s.maps j e) i) D c P Q)
    (left : flatDividingSubwalls_aux_respects f (range P.v)) (right : flatDividingSubwalls_aux_respects f (range Q.v)) :
    ∃ A B F, Cell M (range P.v ∪ range Q.v) (s.x e.2) (s.y j e.1) s.side A B F ∧
      flatDividingSubwalls_aux_respects f A ∧ flatDividingSubwalls_aux_respects f B ∧ flatDividingSubwalls_aux_respects f F := by
  let W := flatDividingSubwalls_aux_wallAt hh (s.maps j e) i
  have sub : subwall i.H W := flatDividingSubwalls_aux_made i.H i.full.2.2 hh he _
  have fit := (s.arrays j).fits e.1 e.2
  have bx := fit.bigX
  have by' := fit.bigY
  have rx := fit.right
  have ry := fit.bottom
  have room := s.room
  have extraX : s.x e.2+s.side+4 < 2*(r+1) := by
    have := (s.arrays j).coverX e.2
    omega
  have extraY : s.y j e.1+s.side+4 < r+1 := by
    have := (s.arrays j).coverY e.1
    omega
  obtain ⟨R,align⟩ := flatDividingSubwalls_aux_shortTranslate _ _ _ _ M (h+1)
    (s.x e.2+8+δ) (s.y j e.1+8+δ) fit.high fit.odd
    (by omega) (by omega) (by omega) (by omega) fit.parity
  obtain ⟨nodes,_,ends⟩ := flatDividingSubwalls_aux_copyAt idx he align sub
    (fun q ↦ ⟨(s.maps j e).val q,s.coords j e q,rfl⟩)
  obtain ⟨corners,⟨p₀,p₂⟩,⟨q₁,q₃⟩,apart,within,_⟩ := cross
  have confined : (range P.v ∪ range Q.v) ∩ range M.nodes ⊆ range R.nodes := by
    rw [nodes,(flatDividingSubwalls_aux_ranges idx).1]
    exact fun _ h ↦ flatDividingSubwalls_aux_meet sub div ⟨within h.1,h.2⟩
  have first : joinsCorners R (range P.v) 0 2 :=
    ⟨flatDividingSubwalls_aux_tied P,⟨_,⟨_,p₀⟩,ends _ corners 0⟩,_,⟨_,p₂⟩,ends _ corners 2⟩
  have second : joinsCorners R (range Q.v) 1 3 :=
    ⟨flatDividingSubwalls_aux_tied Q,⟨_,⟨_,q₁⟩,ends _ corners 1⟩,_,⟨_,q₃⟩,ends _ corners 3⟩
  obtain ⟨dis,a,b⟩ := flatDividingSubwalls_aux_routed flatDividingSubwalls_aux_shortRays fit align confined
    subset_union_right subset_union_left subset_union_right apart first second
  have all (S) := flatDividingSubwalls_aux_respects.cloth tags S
  exact ⟨_,_,_,flatDividingSubwalls_aux_extendedCell fit.toSquare extraX extraY dis a b,
    (right.union ((all _).union (all _))).union (all _),
    (left.union ((all _).union (all _))).union (all _),all _⟩

end


section

open Set Shared Shared.WallGraph

variable {p t δ c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

theorem flatDividingSubwalls_aux_pred.pattern {Ω J : Type} [Finite J] {Q : Ω → flatDividingSubwalls_aux_mem → Prop}
    (s : J → Ω → Prop) (test : ∀ j, flatDividingSubwalls_aux_pred Q (s j)) (A : Set J) :
    flatDividingSubwalls_aux_pred Q (fun z ↦ {j | s j z} = A) := by
  apply (flatDividingSubwalls_aux_pred.finite (fun j z ↦ s j z ↔ j ∈ A) ?_).congr
  · exact fun _ ↦ by simp only [Set.ext_iff,Set.mem_ofPred_eq]
  intro j
  by_cases hj : j ∈ A
  · exact (test j).congr fun _ ↦ by simp [hj]
  exact (test j).neg.congr fun _ ↦ by simp [hj]

def flatDividingSubwalls_aux_pathSets (W : Wall G (h+1)) (D : Set E) (S T : Set U) :=
  ∃ v A B, flatDividingSubwalls_aux_cross W D v A B ∧ S = range A.v ∧ T = range B.v

-- In (9.1) every vertex is classified by its wall label and its
-- memberships in the returned paths. No path order is needed here.
end

section

open Set

-- Search in the masked graph of (9.7) after finding the compass.
-- Keep the complete reply for (9.1), including both vertex lists.
private structure flatDividingSubwalls_aux_reply (M z : flatDividingSubwalls_aux_mem) (B : ℕ) (out : Value) : Prop where
  bound : flatDividingSubwalls_aux_bound B z
  keep : ∀ j, (j < 19 ∨ j = 37 ∨ 38 < j ∧ j < M 26) → z j = M j
  clear : ∀ j, M 19+B < j → z j = 0
  words : ∃ dst, GraphRAM.Layout out dst ∧
    ∀ j v, dst[j]? = some v → z (M 37 + j) = v

private theorem flatDividingSubwalls_aux_findWall :
    ∃ (F : flatDividingSubwalls_aux_blockCode) (f g : ℕ), ∀ {u m h r B} {Γ : Graph (Fin u) (Fin m)}
      {H : Wall Γ r} {W : Wall Γ (h+1)} {A : Set (Fin m)} {c : Fin 4 → Fin u} {M}
      {T a d out}, subwall H W → flatDividingSubwalls_aux_readyWall H W A c B M →
      flatDividingSubwalls_aux_survey T a d W A c (· = out) → (u+m+2)^d ≤ B →
      ∃ z, flatDividingSubwalls_aux_runs (flatDividingSubwalls_aux_seq F T) (B^(g+d)) M ((f+a)*(u+1)*(m+u+1)) z ∧
        flatDividingSubwalls_aux_reply M z B out := by
  obtain ⟨F,f,g,div⟩ := flatDividingSubwalls_aux_divProgram
  refine ⟨F,f,g,?_⟩
  intro u m h r B Γ H W A c M T a d out sub ready search large
  obtain ⟨v,run,bv,vis,_,inside⟩ :=
    div sub ready.net ready.seed ready.bound ready.mask
  have low := ready.net.lo
  have fresh := ready.fresh
  have room := ready.room
  have reg := vis.reg ready.net
  have cols := flatDividingSubwalls_aux_columns.ofVisit ready.net vis inside
  have base : v 19 = M 19 := reg _ (by decide)
  have addr : v 26 = M 26 := reg _ (by decide)
  have args : flatDividingSubwalls_aux_terminals v c := by
    unfold flatDividingSubwalls_aux_terminals
    rw [reg 0 (by decide),reg 16 (by decide),reg 17 (by decide),reg 18 (by decide)]
    exact ready.args
  have clear (j) (hj : v 19 ≤ j) : v j = 0 :=
    (vis.fixed _ (by omega) (by omega)).trans (ready.blank _ (by omega))
  obtain ⟨z,dst,_,survey,ret,layout,rfl⟩ :=
    search cols bv ((reg _ (by decide)).trans ready.zero) (by omega) (by omega) args clear large
  have cap (k : ℕ) (le : k ≤ g+d) : B^k ≤ B^(g+d) := Nat.pow_le_pow_right (by omega) le
  have total := ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more run (cap g (by omega)))
    (flatDividingSubwalls_aux_more survey (cap d (by omega)))
  refine ⟨z,ruralDivisions_aux_runs.mono total ?_,ret.bound,?_,?_,dst,layout,?_⟩
  · rw [add_mul,add_mul]
  · intro j hj
    exact (ret.keep j (by omega) (by omega) (by omega)).trans (vis.fixed j (by omega) (by omega))
  · intro j hj
    have e := ret.clear (j-v 19) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at e
  intro j y eq
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp eq
  rw [show M 37+j = v 19+(j+1) by have := ready.pointer; omega]
  exact (ret.entry ⟨j,lt⟩).trans e

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- The reply starts in the first free word of the call. All fixed
-- columns lie strictly below this address. Keep the pointer in 37.
private structure flatDividingSubwalls_aux_page (d : ℕ) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) (out : Value) : Prop where
  low : flatDividingSubwalls_aux_slot d i ≤ w 37
  high : w 37 + flatDividingSubwalls_aux_origin i < w 38
  data : ∃ dst, GraphRAM.Layout out dst ∧ ∀ j v, dst[j]? = some v → w (w 37 + j) = v

private theorem flatDividingSubwalls_aux_reply.close {i : flatDividingSubwalls_aux_inp r} {W : Wall i.G (h+1)} {A : Set (Fin i.m)}
    {x : Fin 4 → Fin i.u} {M z : flatDividingSubwalls_aux_mem} {out : Value} (k : ℕ)
    (site : flatDividingSubwalls_aux_readyWall i.H W A x ((M 37)^2) M) (space : flatDividingSubwalls_aux_slot d i ≤ M 19)
    (s : flatDividingSubwalls_aux_reply M z ((M 37)^(k+2)) out) :
    flatDividingSubwalls_aux_retain M (flatDividingSubwalls_aux_close k z) ∧ flatDividingSubwalls_aux_page d i (flatDividingSubwalls_aux_close k z) out := by
  let w := flatDividingSubwalls_aux_close k z
  have base := site.pointer
  have pt := s.keep 37 (.inr (.inl rfl))
  have before := (flatDividingSubwalls_aux_slot.low d i).trans space
  have big := (flatDividingSubwalls_aux_slot.big d i).trans_le space
  have addr : w 38 = (M 37)^(k+2) + M 37 := by simp [w,flatDividingSubwalls_aux_close,flatDividingSubwalls_aux_nextSpace,pt]
  have stable (j : ℕ) (hj : j ≠ 3) (ne : j ≠ 38) : w j = z j := by
    simp [w,flatDividingSubwalls_aux_close,flatDividingSubwalls_aux_nextSpace,hj,ne]
  have eq : w 37 = M 37 := (stable 37 (by decide) (by decide)).trans pt
  have le : M 37 ≤ (M 37)^(k+2) := Nat.le_self_pow (by omega) _
  change flatDividingSubwalls_aux_retain M w ∧ flatDividingSubwalls_aux_page d i w out
  refine ⟨⟨⟨?_,?_⟩,by omega,?_⟩,by omega,by omega,?_⟩
  · intro j hj
    by_cases same : j = 38
    · exact le_of_eq (congrArg w same)
    rw [stable j hj same,addr]
    exact (s.bound j).trans (Nat.le_add_right _ _)
  · intro j hj
    rw [stable j (by omega) (by omega)]
    exact s.clear j (by omega)
  · intro j hj ne
    exact (stable j ne (by omega)).trans (s.keep j (by omega))
  obtain ⟨dst,L,words⟩ := s.words
  refine ⟨dst,L,?_⟩
  intro j v hv
  rw [eq,stable _ (by omega) (by omega)]
  exact words j v hv

private theorem flatDividingSubwalls_aux_archive.retrieve (a : flatDividingSubwalls_aux_archive c d P)
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m))
    (sub : ∀ i, subwall i.H (W i))
    (setup : flatDividingSubwalls_aux_schedule r P (fun i M ↦ (∃ w, P i w ∧ M 19 = w 38) ∧
      flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i) M))
    (out : flatDividingSubwalls_aux_inp r → Value) {T b e}
    (call : ∀ i w, P i w → ∀ x, (W i).corners x →
      flatDividingSubwalls_aux_survey T b e (W i) (A i) x (· = out i)) :
    flatDividingSubwalls_aux_schedule r P (fun i w ↦ P i w ∧ flatDividingSubwalls_aux_page d i w (out i)) := by
  obtain ⟨F,f,g,run⟩ := flatDividingSubwalls_aux_findWall
  let k := g+e
  let done (i : flatDividingSubwalls_aux_inp r) (z : flatDividingSubwalls_aux_mem) :=
    ∃ M, flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i) M ∧ flatDividingSubwalls_aux_slot d i ≤ M 19 ∧
      flatDividingSubwalls_aux_reply M z ((M 37)^(k+2)) (out i)
  have check : flatDividingSubwalls_aux_schedule r (fun i M ↦ (∃ w, P i w ∧ M 19 = w 38) ∧
      flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i) M) done := by
    refine ⟨flatDividingSubwalls_aux_seq F T,f+b,(k+2)*(k+1),?_⟩
    rintro i n M lo bound ⟨⟨w,p,addr⟩,ready⟩
    obtain ⟨x,hx,site⟩ := ready.1
    have space : flatDividingSubwalls_aux_slot d i ≤ M 19 := by rw [addr]; exact (a.size _ _ p).room
    have before := (flatDividingSubwalls_aux_slot.low d i).trans space
    have pt := site.pointer
    have high : i.u+i.m+2 ≤ M 37 := by unfold flatDividingSubwalls_aux_origin at before; omega
    have inc : (M 37)^2 ≤ (M 37)^(k+2) := Nat.pow_le_pow_right (by omega) (by omega)
    have wide : (i.u+i.m+2)^e ≤ (M 37)^(k+2) :=
      (Nat.pow_le_pow_left high e).trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
    obtain ⟨z,s,hz⟩ := run (sub i) (site.up inc) (call i w p x hx) wide
    have le := Nat.pow_le_pow_left (bound 37) (k+2)
    have pos : 0 < n := by unfold flatDividingSubwalls_aux_origin at lo; omega
    have larger : n^(k+2) ≤ (n^(k+2))^(k+1) := Nat.le_self_pow (by omega) _
    have cap := (Nat.pow_le_pow_left le k).trans
      (Nat.pow_le_pow_right (show 0 < n^(k+2) by positivity) (Nat.le_succ k))
    rw [pow_mul]
    exact ⟨z,flatDividingSubwalls_aux_more s cap,hz.bound.up (le.trans larger),M,ready,space,hz⟩
  refine (setup.seq check).seq (flatDividingSubwalls_aux_pass.schedule (flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_closeFast k) ?_))
  rintro i z ⟨M,⟨⟨x,_,site⟩,restore⟩,space,answer⟩
  obtain ⟨ret,page⟩ := answer.close k site space
  exact ⟨restore _ ret,page⟩

end

section

open Set

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}

private def flatDividingSubwalls_aux_duo {u m} {Γ : Graph (Fin u) (Fin m)} (A B : Path Γ) :=
  Value.pair (ruralDivisions_aux_pathCode A) (ruralDivisions_aux_pathCode B)

-- Choose the two paths actually returned by the fixed code, before
-- choosing any initial memory for its simulation. This makes the two
-- masks functions of the input alone in subsequent calls.
private theorem flatDividingSubwalls_aux_requestPaths
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m))
    (sub : ∀ i, subwall i.H (W i))
    (bad : ∀ i w, P i w → ¬ (W i).flat (A i)) :
    ∃ (T : flatDividingSubwalls_aux_blockCode) (b e : ℕ) (L R : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G), ∀ i w, P i w → ∀ x, (W i).corners x →
      flatDividingSubwalls_aux_cross (W i) (A i) x (L i) (R i) ∧
      flatDividingSubwalls_aux_survey T b e (W i) (A i) x (· = flatDividingSubwalls_aux_duo (L i) (R i)) := by
  obtain ⟨d,_,search,_,find,a,e,inspect⟩ := flatDividingSubwalls_aux_inspect
  obtain ⟨C,k,g,compile⟩ := flatDividingSubwalls_aux_compileCall search find a d e
  obtain ⟨start,f,l,prepare⟩ := flatDividingSubwalls_aux_surveyProgram
  let T := flatDividingSubwalls_aux_seq start C
  have result (i : flatDividingSubwalls_aux_inp r) : ∃ L R : Path i.G, ∀ w, P i w → ∀ x, (W i).corners x →
      flatDividingSubwalls_aux_cross (W i) (A i) x L R ∧
      flatDividingSubwalls_aux_survey T (f+k) (l+g) (W i) (A i) x (· = flatDividingSubwalls_aux_duo L R) := by
    obtain ⟨x,hx,_,_⟩ := flatDividingSubwalls_aux_corners (sub i).1
    by_cases use : ∃ w, P i w
    · obtain ⟨w,p⟩ := use
      obtain ⟨t,y,exec,cost,bits,width,prog,ram,L,R,hit,rfl⟩ :=
        (inspect (W i) (A i) x (sub i).1 hx).2 (bad i w p)
      have run : graphRun search find a d e i.u i.m (flatDividingSubwalls_aux_query (W i) (A i) x)
          (· = flatDividingSubwalls_aux_duo L R) := ⟨t,_,exec,cost,bits,width,prog,ram,rfl⟩
      refine ⟨L,R,?_⟩
      intro _ _ y hy
      rw [flatDividingSubwalls_aux_unique hy hx]
      exact ⟨hit,prepare _ _ _ (compile run)⟩
    let empty : Path i.G := ⟨0,⟨fun _ ↦ x 0,fun _ _ _ ↦ Fin.ext (by omega)⟩,
      ⟨Fin.elim0,fun j ↦ Fin.elim0 j⟩,fun j ↦ Fin.elim0 j⟩
    exact ⟨empty,empty,fun w p ↦ (use ⟨w,p⟩).elim⟩
  choose L R good using result
  exact ⟨T,f+k,l+g,L,R,good⟩

private theorem flatDividingSubwalls_aux_key.relative {Ω : Type} {Q : Ω → flatDividingSubwalls_aux_mem → Prop} {x y : Ω → ℕ}
    (offset : flatDividingSubwalls_aux_key Q x)
    (access : ∀ i w, Q i w → 38 < w 37 ∧ w 37 + x i < w 38 ∧ w (w 37 + x i) = y i) :
    flatDividingSubwalls_aux_key Q y := by
  obtain ⟨f,fast,read⟩ := offset
  refine ⟨_,(fast.comp (flatDividingSubwalls_aux_fast.plus 19 37 19)).comp (flatDividingSubwalls_aux_fast.load 19 19),?_⟩
  intro i M w p s
  obtain ⟨low,high,cell⟩ := access i M p
  have reg := s.fixed 37 (by omega) (by decide) (by decide) (by decide)
  have get := s.fixed _ high (by omega) (by omega) (by omega)
  simp [read i M w p s,reg,show M 37+x i ≠ 19 by omega,get,cell]

end

section

variable {u m d : ℕ} {Γ : Graph (Fin u) (Fin m)}

private def flatDividingSubwalls_aux_pathWords (A : Path Γ) : List ℕ :=
  3 :: ((4 :: (A.len+1) :: (List.ofFn fun j ↦ [2,(A.v j).val]).flatten) ++
    (4 :: A.len :: (List.ofFn fun j ↦ [2,(A.e j).val]).flatten))

private theorem flatDividingSubwalls_aux_pathWords.layout (A : Path Γ) :
    GraphRAM.Layout (ruralDivisions_aux_pathCode A) (flatDividingSubwalls_aux_pathWords A) :=
  .pair (.vec (a := fun j ↦ [2,(A.v j).val]) (fun _ ↦ .idx _))
    (.vec (a := fun j ↦ [2,(A.e j).val]) (fun _ ↦ .idx _))

private theorem flatDividingSubwalls_aux_pathWords.size (A : Path Γ) : (flatDividingSubwalls_aux_pathWords A).length = 7+4*A.len := by
  rw [flatDividingSubwalls_aux_pathWords,List.length_cons,List.length_append]
  simp only [List.length_cons,
    ruralDivisions_aux_rowLength (d := 2) (fun j ↦ [2,(A.v j).val]) (fun _ ↦ rfl),
    ruralDivisions_aux_rowLength (d := 2) (fun j ↦ [2,(A.e j).val]) (fun _ ↦ rfl)]
  omega

private theorem flatDividingSubwalls_aux_pathWords.vertex (A : Path Γ) (j : Fin (A.len+1)) :
    (flatDividingSubwalls_aux_pathWords A)[4+2*j.val]? = some (A.v j).val := by
  have len := ruralDivisions_aux_rowLength (d := 2) (fun j ↦ [2,(A.v j).val]) (fun _ ↦ rfl)
  rw [flatDividingSubwalls_aux_pathWords,show 4+2*j.val = 2*j.val+1+1+1+1 by omega,List.getElem?_cons_succ,
    List.getElem?_append_left (by simp only [List.length_cons]; omega),
    List.getElem?_cons_succ,List.getElem?_cons_succ,
    ruralDivisions_aux_rowEntry (d := 2) (fun j ↦ [2,(A.v j).val]) (fun _ ↦ rfl) j (by decide)]
  rfl

private theorem flatDividingSubwalls_aux_page.both {i : flatDividingSubwalls_aux_inp r} {w : flatDividingSubwalls_aux_mem} {A B : Path i.G}
    (page : flatDividingSubwalls_aux_page d i w (flatDividingSubwalls_aux_duo A B)) :
    (∀ j v, (flatDividingSubwalls_aux_pathWords A)[j]? = some v → w (w 37 + (1+j)) = v) ∧
    (∀ j v, (flatDividingSubwalls_aux_pathWords B)[j]? = some v → w (w 37 + (8+4*A.len+j)) = v) := by
  obtain ⟨dst,layout,read⟩ := page.data
  obtain rfl := ruralDivisions_aux_uniqueLayout layout
    (.pair (flatDividingSubwalls_aux_pathWords.layout A) (flatDividingSubwalls_aux_pathWords.layout B))
  constructor
  · intro j v e
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    apply read
    rwa [Nat.one_add,List.getElem?_cons_succ,List.getElem?_append_left lt]
  intro j v e
  apply read
  have len := flatDividingSubwalls_aux_pathWords.size A
  rwa [show 8+4*A.len+j = (flatDividingSubwalls_aux_pathWords A).length+j+1 by omega,List.getElem?_cons_succ,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem flatDividingSubwalls_aux_pathWords.short (A : Path Γ) : A.len+1 ≤ u := by
  simpa using Fintype.card_le_of_injective A.v A.v.injective

-- Pad each vertex list to u positions by repeating its first vertex.
-- This lets both scans use the input vertex counter without adding
-- any vertex to either of the two sets.
private def flatDividingSubwalls_aux_pad (A : Path Γ) (j : Fin u) : Fin (A.len+1) :=
  if lt : j.val < A.len+1 then ⟨j.val,lt⟩ else 0

private theorem flatDividingSubwalls_aux_pad.range (A : Path Γ) :
    Set.range (fun j ↦ A.v (flatDividingSubwalls_aux_pad A j)) = Set.range A.v := by
  ext x
  refine ⟨fun ⟨j,e⟩ ↦ ⟨_,e⟩,?_⟩
  rintro ⟨j,rfl⟩
  refine ⟨⟨j.val,j.isLt.trans_le (flatDividingSubwalls_aux_pathWords.short A)⟩,?_⟩
  simp [flatDividingSubwalls_aux_pad,j.isLt]

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A B : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}

private def flatDividingSubwalls_aux_holding (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (d : ℕ)
    (A B : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) :=
  P i w ∧ flatDividingSubwalls_aux_page d i w (flatDividingSubwalls_aux_duo (A i) (B i))

private theorem flatDividingSubwalls_aux_archive.holding (a : flatDividingSubwalls_aux_archive c d P)
    (A B : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) : flatDividingSubwalls_aux_stable (flatDividingSubwalls_aux_holding P d A B) := by
  refine ⟨fun _ _ p ↦ a.stable.heap _ _ p.1,?_⟩
  intro i w z p eq
  have l := (flatDividingSubwalls_aux_slot.big d i).trans_le p.2.low
  have reg := eq 37 (by decide) (by decide)
  refine ⟨a.stable.keep _ _ _ p.1 eq,by rw [reg]; exact p.2.low,?_,?_⟩
  · rw [reg,eq 38 (by decide) (by decide)]
    exact p.2.high
  obtain ⟨dst,layout,read⟩ := p.2.data
  refine ⟨dst,layout,?_⟩
  intro j v e
  rw [reg,eq _ (by omega) (by omega)]
  exact read j v e

private theorem flatDividingSubwalls_aux_archive.pageWrite (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    {i w j} (p : flatDividingSubwalls_aux_holding P d A B i w)
    (lo : flatDividingSubwalls_aux_slot c i ≤ j) (hi : j < flatDividingSubwalls_aux_slot (c+1) i) {v} (le : v ≤ w 38) :
    flatDividingSubwalls_aux_holding P d A B i (update w j v) := by
  have big := (flatDividingSubwalls_aux_slot.big c i).trans_le lo
  have before := hi.trans_le (flatDividingSubwalls_aux_slot.mono gap i)
  have lim := a.size _ _ p.1
  have below := before.trans_le p.2.low
  have limit := before.trans_le lim.room
  refine ⟨a.retain _ _ _ p.1 (lim.set (by omega) limit le) ?_,?_,?_,?_⟩
  · intro k hk
    unfold flatDividingSubwalls_aux_permanent at hk
    exact Function.update_of_ne (by omega) _ _
  · rw [Function.update_of_ne (by omega)]
    exact p.2.low
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact p.2.high
  obtain ⟨dst,layout,read⟩ := p.2.data
  refine ⟨dst,layout,?_⟩
  intro k x e
  rw [Function.update_of_ne (show 37 ≠ j by omega),Function.update_of_ne (by omega)]
  exact read k x e

private def flatDividingSubwalls_aux_order (A : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) (z : flatDividingSubwalls_aux_rowIndex r .vertices) :=
  (A z.1).v (flatDividingSubwalls_aux_pad (A z.1) z.2)

-- A single indirect read obtains the length. The same instruction
-- with twice the row offset then obtains the vertex at that position.
private theorem flatDividingSubwalls_aux_key.trace {L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}
    {b : flatDividingSubwalls_aux_inp r → ℕ}
    (s : flatDividingSubwalls_aux_stable P)
    (base : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ b z.1))
    (low : ∀ i w, P i w → 38 < w 37)
    (high : ∀ i w, P i w → w 37 + (b i + (4+2*i.u)) < w 38)
    (read : ∀ i w, P i w → ∀ j v, (flatDividingSubwalls_aux_pathWords (L i))[j]? = some v → w (w 37+(b i+j)) = v) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ (L z.1).len+1) ∧
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ (flatDividingSubwalls_aux_order L z).val) := by
  have size : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ (L z.1).len+1) := by
    apply (base.add (flatDividingSubwalls_aux_key.const 2)).relative
    intro z w p
    have := high _ _ p.1
    exact ⟨low _ _ p.1,by omega,read _ _ p.1 2 _ rfl⟩
  have row := s.row .vertices
  have pad : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices)
      (fun z ↦ (flatDividingSubwalls_aux_pad (L z.1) z.2).val) := by
    apply ((row.lt size).choose row (flatDividingSubwalls_aux_key.const 0)).congr
    intro z
    unfold flatDividingSubwalls_aux_pad
    split <;> simp_all only [Fin.val_zero]
  refine ⟨size,?_⟩
  apply (base.add ((flatDividingSubwalls_aux_key.const 4).add ((flatDividingSubwalls_aux_key.const 2).mul pad))).relative
  intro z w p
  have := high _ _ p.1
  have lt := (flatDividingSubwalls_aux_pad (L z.1) z.2).isLt.trans_le (flatDividingSubwalls_aux_pathWords.short _)
  exact ⟨low _ _ p.1,by omega,read _ _ p.1 _ _ (flatDividingSubwalls_aux_pathWords.vertex _ _)⟩

private theorem flatDividingSubwalls_aux_archive.orders (a : flatDividingSubwalls_aux_archive c d P)
    (A B : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt (flatDividingSubwalls_aux_holding P d A B) .vertices) (fun z ↦ (flatDividingSubwalls_aux_order A z).val) ∧
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt (flatDividingSubwalls_aux_holding P d A B) .vertices) (fun z ↦ (flatDividingSubwalls_aux_order B z).val) := by
  have low (i w) (p : flatDividingSubwalls_aux_holding P d A B i w) : 38 < w 37 :=
    (flatDividingSubwalls_aux_slot.big d i).trans_le p.2.low
  obtain ⟨len,first⟩ := flatDividingSubwalls_aux_key.trace (L := A) (b := fun _ ↦ 1)
    (a.holding A B) (flatDividingSubwalls_aux_key.const 1) low (by
      intro i w p
      have := p.2.high
      unfold flatDividingSubwalls_aux_origin at this
      omega) (fun _ _ p ↦ p.2.both.1)
  have base := (flatDividingSubwalls_aux_key.const 8).add ((flatDividingSubwalls_aux_key.const 4).mul (len.sub (flatDividingSubwalls_aux_key.const 1)))
  refine ⟨first,(flatDividingSubwalls_aux_key.trace (L := B) (b := fun i ↦ 8+4*(A i).len)
    (a.holding A B) (base.congr (fun _ ↦ by simp)) low ?_ (fun _ _ p ↦ p.2.both.2)).2⟩
  intro i w p
  have := p.2.high
  have := flatDividingSubwalls_aux_pathWords.short (A i)
  unfold flatDividingSubwalls_aux_origin at *
  omega

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {A B L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}

private def flatDividingSubwalls_aux_seenVertex (k : ℕ) (v : U) (u : ℕ) (f : Fin u → U) :=
  ∃ j : Fin u, j.val < k ∧ f j = v

private theorem flatDividingSubwalls_aux_seenVertex.next {u : ℕ} (j : Fin u) (v : U) (f : Fin u → U) :
    flatDividingSubwalls_aux_seenVertex (j.val+1) v u f ↔ f j = v ∨ flatDividingSubwalls_aux_seenVertex j.val v u f := by
  constructor
  · rintro ⟨l,lt,e⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|h
    · exact .inr ⟨l,h,e⟩
    exact .inl (by rwa [← Fin.ext h])
  rintro (e|⟨l,lt,e⟩)
  · exact ⟨j,Nat.lt_succ_self _,e⟩
  exact ⟨l,lt.trans (Nat.lt_succ_self _),e⟩

private def flatDividingSubwalls_aux_member (L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) (z : flatDividingSubwalls_aux_rowIndex r .vertices) :=
  flatDividingSubwalls_aux_flag (z.2 ∈ range (L z.1).v)

-- Clear one vertex column and scatter the returned indices into it.
-- Repetitions from padding write the same flag at the same address.
private theorem flatDividingSubwalls_aux_archive.scatterPath (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (key : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt (flatDividingSubwalls_aux_holding P d A B) .vertices) (fun z ↦ (flatDividingSubwalls_aux_order L z).val)) :
    flatDividingSubwalls_aux_pass r (flatDividingSubwalls_aux_holding P d A B)
      (flatDividingSubwalls_aux_holding (flatDividingSubwalls_aux_withColumn P c .vertices (flatDividingSubwalls_aux_member L)) d A B) := by
  let Q := flatDividingSubwalls_aux_holding P d A B
  have stable := a.holding A B
  have room (i w) (p : Q i w) := (flatDividingSubwalls_aux_slot.mono gap i).trans (a.size i w p.1).room
  have clear : flatDividingSubwalls_aux_pass r Q (flatDividingSubwalls_aux_withColumn Q c .vertices (fun _ ↦ 0)) := by
    apply flatDividingSubwalls_aux_pass.fill stable c (flatDividingSubwalls_aux_key.const 0) room (fun _ _ _ ↦ Nat.zero_le _)
    intro z w p
    have last := flatDividingSubwalls_aux_slot.ends c z.1 .vertices
    exact a.pageWrite gap p.1 (Nat.le_add_right _ _) (by have := z.2.isLt; omega) (Nat.zero_le _)
  let f (i : flatDividingSubwalls_aux_inp r) (j : Fin i.u) := (L i).v (flatDividingSubwalls_aux_pad (L i) j)
  let J (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (w : flatDividingSubwalls_aux_mem) := Q i w ∧ ∀ v : Fin i.u,
    w (flatDividingSubwalls_aux_slot c i+v.val) = flatDividingSubwalls_aux_flag (flatDividingSubwalls_aux_seenVertex k v i.u (f i))
  let dst (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_slot c z.1 + (f z.1 z.2).val
  have get : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J .vertices) dst := by
    have base := flatDividingSubwalls_aux_key.slot c (Q := flatDividingSubwalls_aux_rowAt Q .vertices) Sigma.fst
      (fun _ _ p ↦ stable.heap _ _ p.1)
    exact (base.add key).pull id fun _ _ p ↦ ⟨p.1.1,p.2⟩
  have low (z : flatDividingSubwalls_aux_rowIndex r .vertices) : 38 < dst z :=
    (flatDividingSubwalls_aux_slot.big c z.1).trans_le (Nat.le_add_right _ _)
  have high (z : flatDividingSubwalls_aux_rowIndex r .vertices) : dst z < flatDividingSubwalls_aux_slot (c+1) z.1 :=
    (Nat.add_lt_add_left (f z.1 z.2).isLt _).trans (flatDividingSubwalls_aux_slot.ends c z.1 .vertices)
  apply clear.seq
  apply flatDividingSubwalls_aux_pass.scan .vertices J dst _ get (flatDividingSubwalls_aux_key.const 1)
  · rintro i w ⟨p,zero⟩
    refine ⟨stable.keep _ _ _ p ?_,?_⟩
    · intro j _ rng
      simp [show j ≠ 20 by omega,show j ≠ 21 by omega]
    intro v
    have h := flatDividingSubwalls_aux_slot.big c i
    have b : w (flatDividingSubwalls_aux_slot c i+v.val) = 0 := zero v
    simp [flatDividingSubwalls_aux_flag,flatDividingSubwalls_aux_seenVertex,show flatDividingSubwalls_aux_slot c i+v.val ≠ 20 by omega,
      show flatDividingSubwalls_aux_slot c i+v.val ≠ 21 by omega,b]
  · exact fun _ _ _ p ↦ stable.heap _ _ p.1
  · intro z w p
    have lo := low z
    have hi := (high z).trans_le (room _ _ p.1.1)
    exact ⟨by omega,by omega,by omega,by omega,by omega,hi,by omega⟩
  · intro z w p
    have lo := low z
    have hi := (high z).trans_le (room _ _ p.1.1)
    have written : Q z.1 (update w (dst z) 1) :=
      a.pageWrite gap p.1.1 (Nat.le_add_right _ _) (high z) (by omega)
    refine ⟨stable.keep _ _ _ written ?_,?_⟩
    · intro j _ rng
      simp [flatDividingSubwalls_aux_tick,Function.update_apply,show j ≠ 19 by omega,show j ≠ 21 by omega]
    intro v
    have b := flatDividingSubwalls_aux_slot.big c z.1
    erw [flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega),flatDividingSubwalls_aux_seenVertex.next z.2 v (f z.1)]
    by_cases eq : f z.1 z.2 = v
    · simp [dst,eq,flatDividingSubwalls_aux_flag]
    have ne : flatDividingSubwalls_aux_slot c z.1+v.val ≠ dst z := fun h ↦ eq (Fin.ext (Nat.add_left_cancel h.symm))
    rw [Function.update_of_ne ne,Function.update_of_ne (by omega),p.1.2 v]
    simp [eq,flatDividingSubwalls_aux_port.len]
  rintro i w ⟨p,seen⟩
  refine ⟨⟨p.1,?_⟩,p.2⟩
  intro v
  rw [seen v]
  apply congrArg flatDividingSubwalls_aux_flag
  apply propext
  change (∃ j : Fin i.u, j.val < i.u ∧ f i j = v) ↔ v ∈ range (L i).v
  rw [← flatDividingSubwalls_aux_pad.range]
  exact ⟨fun ⟨j,_,e⟩ ↦ ⟨j,e⟩,fun ⟨j,e⟩ ↦ ⟨j,j.isLt,e⟩⟩

end

section

open Set Shared

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}

private theorem flatDividingSubwalls_aux_archive.readPath (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) :
    flatDividingSubwalls_aux_maskKey (flatDividingSubwalls_aux_withColumn P c .vertices (flatDividingSubwalls_aux_member L)) .vertices
      (fun i ↦ range (L i).v) := by
  have s := (a.append .vertices (flatDividingSubwalls_aux_member L)).stable
  exact flatDividingSubwalls_aux_column.read (c := c) (t := .vertices) (v := flatDividingSubwalls_aux_member L)
    (Q := flatDividingSubwalls_aux_rowAt (flatDividingSubwalls_aux_withColumn P c .vertices (flatDividingSubwalls_aux_member L)) .vertices) Sigma.fst
    (fun _ _ p ↦ s.heap _ _ p.1) (fun z _ p ↦
      (flatDividingSubwalls_aux_slot.mono gap z.1).trans (a.size _ _ p.1.1).room)
    (fun _ _ p ↦ p.1.2) Sigma.snd (s.row .vertices)

private theorem flatDividingSubwalls_aux_archive.recordPaths (a : flatDividingSubwalls_aux_archive c d P) (gap : c+2 ≤ d)
    (A B : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) :
    ∃ Q, flatDividingSubwalls_aux_pass r (flatDividingSubwalls_aux_holding P d A B) Q ∧ flatDividingSubwalls_aux_archive (c+2) d Q ∧
      (∀ i w, Q i w → P i w) ∧ flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ range (A i).v) ∧
      flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ range (B i).v) := by
  have b := a.append .vertices (flatDividingSubwalls_aux_member A)
  have first := a.scatterPath (L := A) (by omega) (a.orders A B).1
  have second := b.scatterPath (L := B) gap (b.orders A B).2
  refine ⟨_,(first.seq second).weaken (fun _ _ q ↦ q.1),b.append .vertices (flatDividingSubwalls_aux_member B),
    fun _ _ q ↦ q.1.1,?_,b.readPath gap B⟩
  exact (a.readPath (by omega) A).restrict fun _ _ q ↦ q.1

-- Graph Minors XIII (8.1) and (9.7). For one nonflat compass use the
-- positive search on the induced graph and index the two paths by vertex.
private theorem flatDividingSubwalls_aux_archive.twoMasks (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m))
    (sub : ∀ i, subwall i.H (W i))
    (setup : flatDividingSubwalls_aux_schedule r P (fun i M ↦ (∃ w, P i w ∧ M 19 = w 38) ∧
      flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i) M))
    (bad : ∀ i w, P i w → ¬ (W i).flat (A i)) :
    ∃ (Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (S T : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)),
      flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+2) d Q ∧
      (∀ i w, Q i w → P i w) ∧ flatDividingSubwalls_aux_maskKey Q .vertices S ∧ flatDividingSubwalls_aux_maskKey Q .vertices T ∧
      ∀ i w, Q i w → flatDividingSubwalls_aux_pathSets (W i) (A i) (S i) (T i) := by
  obtain ⟨code,b,e,L,R,spec⟩ := flatDividingSubwalls_aux_requestPaths W A sub bad
  have find : flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_holding P d L R) :=
    a.retrieve W A sub setup (fun i ↦ flatDividingSubwalls_aux_duo (L i) (R i))
      (T := code) (b := b) (e := e) (fun i w p x hx ↦ (spec i w p x hx).2)
  obtain ⟨Q,save,g,keep,left,right⟩ := a.recordPaths (by omega) L R
  refine ⟨Q,_,_,find.seq save.schedule,g,keep,left,right,?_⟩
  intro i w q
  obtain ⟨x,hx,_,_⟩ := flatDividingSubwalls_aux_corners (sub i).1
  exact ⟨x,L i,R i,(spec i w (keep i w q) x hx).1,rfl,rfl⟩

end

section

open Set Shared Shared.WallGraph

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d p t δ : ℕ}
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

def flatDividingSubwalls_aux_recorded (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (hh : 2 ≤ h)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (f : flatDividingSubwalls_aux_map (r+1) h) :=
  ∃ S T : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u), flatDividingSubwalls_aux_maskKey P .vertices S ∧
    flatDividingSubwalls_aux_maskKey P .vertices T ∧ ∀ i w, P i w →
      flatDividingSubwalls_aux_pathSets (flatDividingSubwalls_aux_wallAt hh f i) (flatDividingSubwalls_aux_allowed X i) (S i) (T i)

theorem flatDividingSubwalls_aux_registers.findCross (R : flatDividingSubwalls_aux_registers c d P X)
    (hh : 2 ≤ h) (he : Even h) (f : flatDividingSubwalls_aux_map (r+1) h)
    (bad : ∀ i w, P i w → ¬ (flatDividingSubwalls_aux_wallAt hh f i).flat (flatDividingSubwalls_aux_allowed X i)) :
    ∃ a b Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive a b Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_recorded Q hh X f := by
  obtain ⟨T,pre,g,prior,_,ready⟩ := R.bank.equipped hh he R.M R.idx R.tags R.steps R.mask f
  have inner (i : flatDividingSubwalls_aux_inp r) : subwall i.H (flatDividingSubwalls_aux_wallAt hh f i) := flatDividingSubwalls_aux_made i.H i.full.2.2 hh he f
  obtain ⟨Q,S,U,run,a,keep,left,right,hit⟩ := g.twoMasks (by omega)
    (flatDividingSubwalls_aux_wallAt hh f) (flatDividingSubwalls_aux_allowed X) inner ready (fun i w q ↦ bad i w (prior i w q))
  exact ⟨_,_,Q,pre.schedule.seq run,a,fun i w q ↦ prior _ _ (keep i w q),S,U,left,right,hit⟩

-- Graph Minors XIII (9.1) and (9.7). A full array of nonflat
-- dividing subwalls yields a labelled clique with the stated time bound.
end

-- The packing argument also gives an unrestricted arithmetic search.
-- The index algorithm below has its own operation and storage estimates.
-- The two star constructions used by (9.4). The height and all
-- parameters are fixed before the input graph is read.
section

open Set Shared Shared.WallGraph
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (owner margin inside far Clear)

variable {p u m : ℕ} {Γ : Graph (Fin u) (Fin m)} {J : Type}

-- Graph Minors XIII (7.4) uses one chord per unordered pair.
-- Number the pairs by increasing larger end, then smaller end.
private theorem flatDividingSubwalls_aux_triangle {a b : ℕ} (lt : a < b) :
    b.choose 2 + a < (b+1).choose 2 := by
  rw [Nat.choose_succ_succ' b 1,Nat.choose_one_right]
  change b.choose 2 + a < b + b.choose 2
  omega

def flatDividingSubwalls_aux_pairNumber (p : ℕ) : CliqueEdge p ↪ Fin (p.choose 2) where
  toFun e := ⟨e.val.2.val.choose 2 + e.val.1.val,
    (flatDividingSubwalls_aux_triangle e.property).trans_le (Nat.choose_le_choose 2 e.val.2.isLt)⟩
  inj' := by
    intro e f eq
    have same : e.val.2.val.choose 2 + e.val.1.val = f.val.2.val.choose 2 + f.val.1.val :=
      congrArg Fin.val eq
    rcases lt_trichotomy e.val.2.val f.val.2.val with h|h|h
    · have := (flatDividingSubwalls_aux_triangle e.property).trans_le (Nat.choose_le_choose 2 h)
      omega
    · rw [h] at same
      exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel same)) (Fin.ext h))
    have := (flatDividingSubwalls_aux_triangle f.property).trans_le (Nat.choose_le_choose 2 h)
    omega

private def flatDividingSubwalls_aux_upper (S : CliqueEdge p → Set U) (q : Requests p) :=
  if h : q.1 < q.2 then S ⟨q,h⟩ else ∅

private theorem flatDividingSubwalls_aux_upper.model (A : Fin p → Set (Fin u)) (S : CliqueEdge p → Set (Fin u))
    (tied : ∀ i, Tied Γ.tail Γ.head univ (A i))
    (apart : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (live : ∀ i, (A i).Nonempty)
    (contact : ∀ e, Contacts Γ.tail Γ.head (S e) (A e.val.1) (A e.val.2))
    (disj : Pairwise (fun e f ↦ Disjoint (S e) (S f)))
    (outside : ∀ e j, e.val.1 ≠ j → e.val.2 ≠ j → Disjoint (S e) (A j)) :
    Model Γ (clique p) (flatDividingSubwalls_aux_extendBranch Γ A (flatDividingSubwalls_aux_upper S)) := by
  apply flatDividingSubwalls_aux_extendBranch.oriented A _ tied apart live
  · intro q hq
    rw [flatDividingSubwalls_aux_upper,dif_pos hq]
    exact contact ⟨q,hq⟩
  · intro q w ne
    unfold flatDividingSubwalls_aux_upper
    split_ifs with h k
    · exact disj (fun eq ↦ ne (congrArg Subtype.val eq))
    all_goals simp
  intro q j a b
  unfold flatDividingSubwalls_aux_upper
  split
  · exact outside ⟨q,by assumption⟩ j a b
  simp

private theorem flatDividingSubwalls_aux_upper.read {f : U → J} {S : CliqueEdge p → Set U}
    (read : ∀ e, flatDividingSubwalls_aux_respects f (S e)) (q : Requests p) :
    flatDividingSubwalls_aux_respects f (flatDividingSubwalls_aux_upper S q) := by
  unfold flatDividingSubwalls_aux_upper
  split
  · exact read _
  exact fun _ _ _ h ↦ h

-- Contract the internal vertices of each wall link to its first
-- end. These fibres are determined by the wall label of a vertex.
def flatDividingSubwalls_aux_liftSites (M : WallGraph.Drawing G.tail G.head univ r) (S : Set (Site r)) :=
  {x | ∃ q ∈ S, flatDividingSubwalls_aux_own M x = some q}

variable {M : WallGraph.Drawing G.tail G.head univ r}

theorem flatDividingSubwalls_aux_liftSites.atNode (S : Set (Site r)) (x : Tracks.Mark M.d) :
    M.nodes x ∈ flatDividingSubwalls_aux_liftSites M S ↔ owner M.d x ∈ S := by
  simp only [flatDividingSubwalls_aux_liftSites,mem_setOf_eq,flatDividingSubwalls_aux_ownAt,Option.some.injEq]
  exact ⟨fun ⟨_,h,e⟩ ↦ e.symm ▸ h,fun h ↦ ⟨_,h,rfl⟩⟩

theorem flatDividingSubwalls_aux_liftSites.tied {S : Set (Site r)}
    (conn : BoxGrid.Tied (lo r) (hi r) S) :
    Tied G.tail G.head univ (flatDividingSubwalls_aux_liftSites M S) := by
  apply liftTied M _ S {e | lo r e ∈ S}
  · rintro v ⟨q,_,hq⟩
    obtain ⟨x,hx,_⟩ := flatDividingSubwalls_aux_ownSome hq
    exact ⟨x,hx⟩
  · exact fun v ↦ flatDividingSubwalls_aux_liftSites.atNode _ (.inl v)
  · exact fun i j ↦ flatDividingSubwalls_aux_liftSites.atNode _ (.inr ⟨i,j⟩)
  · exact fun _ l _ ↦ l
  · exact fun _ l ↦ Or.inl l
  exact conn

theorem flatDividingSubwalls_aux_liftSites.disjoint {S T : Set (Site r)} (dis : Disjoint S T) :
    Disjoint (flatDividingSubwalls_aux_liftSites M S) (flatDividingSubwalls_aux_liftSites M T) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨q,hq,h⟩ ⟨u,hu,k⟩
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact Set.disjoint_left.mp dis hq hu

theorem flatDividingSubwalls_aux_liftSites.read {f : U → J}
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (S : Set (Site r)) : flatDividingSubwalls_aux_respects f (flatDividingSubwalls_aux_liftSites M S) := by
  rintro x y eq ⟨q,hq,k⟩
  exact ⟨q,hq,(congrArg flatDividingSubwalls_aux_owner (tags x y eq)).symm.trans k⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {p g u m : ℕ} {Γ : Graph (Fin u) (Fin m)} {J : Type}

-- Route the prescribed terminal pairs in the elementary wall. The
-- resulting connected classes of sites can be expanded in a subdivision
-- without inspecting the positions of vertices internal to a link.
private theorem flatDividingSubwalls_aux_siteChannels (q : CliqueEdge p × Bool → Site g)
    (large : 2*spacing p ≤ g)
    (deep : ∀ i, inside (q i) (spacing p))
    (sep : ∀ i j, far (spacing p) (q i) (q j) → i = j) :
    ∃ A : Fin p → Set (Site g), Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ i, (A i).Nonempty ∧ BoxGrid.Tied (lo g) (hi g) (A i)) ∧
      ∀ i, q i ∈ A (part i.1.val i.2) := by
  let d : Link g → ℕ := fun _ ↦ 0
  let x (i : CliqueEdge p × Bool) : Tracks.Mark d := .inl (q i)
  have inj : Injective x := by
    intro i j eq
    apply sep
    have : q i = q j := Sum.inl.inj eq
    rw [this]
    unfold far within close
    omega
  have below : Fintype.card (CliqueEdge p) ≤ p*p := by
    simpa using Fintype.card_le_of_injective
      (Subtype.val : CliqueEdge p → Fin p × Fin p) Subtype.val_injective
  have small : Fintype.card (CliqueEdge p × Bool) + Fintype.card (Fin p) ≤ widthNeed p := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,widthNeed,mul_assoc]
    omega
  have loc : ∀ v ∈ range x, inside (owner d v) (spacing p) := by
    rintro _ ⟨i,rfl⟩
    exact deep i
  have apart : Switch.Apart (owner d) (far (spacing p)) (range x) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ near
    exact congrArg x (sep _ _ near)
  obtain ⟨_,choose⟩ := wallMobile g (widthNeed p) d _ large loc apart small x
    (fun i ↦ part i.1.val i.2) inj Subset.rfl
  obtain ⟨t,star,_,ends⟩ := choose (fun _ ↦ true)
  let A (j : Fin p) := {v : Site g | t (.inl v) = some j}
  refine ⟨A,?_,?_,fun i ↦ ends i⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun v a b ↦ ne (Option.some.inj
      ((show t (.inl v) = some i from a).symm.trans b))
  intro j
  constructor
  · obtain ⟨v,hv⟩ := star.1 (some j)
    rcases v with v|⟨e,k⟩
    · exact ⟨v,hv⟩
    exact Fin.elim0 k
  intro w eq a ha b hb
  let W : Bits (Tracks.Mark d) := Sum.elim w (fun _ ↦ 0)
  refine star.2.1 (some j) W ?_ (.inl a) ha (.inl b) hb
  rintro ⟨e,k⟩
  have zero : k = 0 := Subsingleton.elim (α := Fin 1) k 0
  subst k
  have last : (0 : Fin (d e+1)) = Fin.last (d e) := rfl
  have right : Subdivision.target (hi g) d ⟨e,0⟩ = .inl (hi g e) := by
    unfold Subdivision.target
    dsimp only
    rw [last,Fin.lastCases_last]
  rw [right]
  exact eq e

end

section

open Set Shared Shared.WallGraph
open Shared.Wall (Site Link lo hi)

variable {u m g p : ℕ} {Γ : Graph (Fin u) (Fin m)} {J : Type}

-- The role of the smaller wall in (7.6) is to keep its connected
-- sets clear of the star centres. A connected branch for each site
-- and contacts for the links suffice for this use of (7.4).
structure flatDividingSubwalls_aux_mesh (g : ℕ) (Γ : Graph U E) (f : U → J) where
  block : Site g → Set U
  live : ∀ q, (block q).Nonempty
  tied : ∀ q, Tied Γ.tail Γ.head univ (block q)
  dis : Pairwise (fun q q' ↦ Disjoint (block q) (block q'))
  edge : ∀ e, BoxGrid.Bridge Γ.tail Γ.head (block (lo g e)) (block (hi g e))
  read : ∀ q, flatDividingSubwalls_aux_respects f (block q)

variable {f : Fin u → J}

private def flatDividingSubwalls_aux_mesh.lift (F : flatDividingSubwalls_aux_mesh g Γ f) (S : Set (Site g)) :=
  {v | ∃ q ∈ S, v ∈ F.block q}

private theorem flatDividingSubwalls_aux_mesh.together (F : flatDividingSubwalls_aux_mesh g Γ f) {S : Set (Site g)}
    (tied : BoxGrid.Tied (lo g) (hi g) S) :
    Tied Γ.tail Γ.head univ (F.lift S) := by
  choose x mem using F.live
  intro w hw
  have same (q) (hq : q ∈ S) (v) (hv : v ∈ F.block q) :
      w v = w (x q) :=
    F.tied q w (fun _ a _ b ↦ hw _ ⟨q,hq,a⟩ _ ⟨q,hq,b⟩) _ hv _ (mem q)
  have move (e) (l : lo g e ∈ S) (r : hi g e ∈ S) :
      w (x (lo g e)) = w (x (hi g e)) := by
    obtain ⟨a,⟨s,t⟩|⟨s,t⟩⟩ := F.edge e
    · rw [← same _ l _ s,← same _ r _ t]
      exact hw _ ⟨_,l,s⟩ _ ⟨_,r,t⟩ ⟨a,trivial,.inl ⟨rfl,rfl⟩⟩
    rw [← same _ l _ t,← same _ r _ s]
    exact hw _ ⟨_,l,t⟩ _ ⟨_,r,s⟩ ⟨a,trivial,.inr ⟨rfl,rfl⟩⟩
  rintro v ⟨q,hq,hv⟩ y ⟨s,hs,hy⟩
  exact (same _ hq _ hv).trans ((tied (w ∘ x) move q hq s hs).trans (same _ hs _ hy).symm)

theorem flatDividingSubwalls_aux_mesh.assemble (F : flatDividingSubwalls_aux_mesh g Γ f)
    (q : CliqueEdge p × Bool → Site g) (S : CliqueEdge p → Set (Fin u))
    (large : 2*spacing p ≤ g)
    (deep : ∀ i, Tracks.inside (q i) (spacing p))
    (sep : ∀ i j, Tracks.far (spacing p) (q i) (q j) → i = j)
    (conn : ∀ e, Tied Γ.tail Γ.head univ (S e))
    (contact : ∀ e b, (S e ∩ F.block (q (e,b))).Nonempty)
    (only : ∀ e z, (S e ∩ F.block z).Nonempty → ∃ b, z = q (e,b))
    (apart : Pairwise (fun e j ↦ Disjoint (S e) (S j)))
    (read : ∀ e, flatDividingSubwalls_aux_respects f (S e)) :
    ∃ A B, Model Γ (clique p) (flatDividingSubwalls_aux_extendBranch Γ A B) ∧
      (∀ i, flatDividingSubwalls_aux_respects f (A i)) ∧ ∀ e, flatDividingSubwalls_aux_respects f (B e) := by
  obtain ⟨A,dis,good,ends⟩ := flatDividingSubwalls_aux_siteChannels q large deep sep
  refine ⟨F.lift ∘ A,flatDividingSubwalls_aux_upper S,?_,?_,flatDividingSubwalls_aux_upper.read read⟩
  · refine flatDividingSubwalls_aux_upper.model _ _ (fun i ↦ F.together (good i).2) ?_ ?_ ?_ apart ?_
    · intro i j ne
      apply Set.disjoint_left.mpr
      rintro v ⟨x,hx,vx⟩ ⟨y,hy,vy⟩
      have diff : x ≠ y := fun eq ↦ Set.disjoint_left.mp (dis ne) (eq ▸ hx) hy
      exact Set.disjoint_left.mp (F.dis diff) vx vy
    · intro i
      obtain ⟨x,hx⟩ := (good i).1
      obtain ⟨v,hv⟩ := F.live x
      exact ⟨v,x,hx,hv⟩
    · intro e
      obtain ⟨x,u,v⟩ := contact e false
      obtain ⟨y,s,t⟩ := contact e true
      exact ⟨conn e,⟨x,u,_,ends (e,false),v⟩,y,s,_,ends (e,true),t⟩
    intro e j l r
    apply Set.disjoint_left.mpr
    rintro v hv ⟨z,hz,mem⟩
    obtain ⟨b,rfl⟩ := only e z ⟨v,hv,mem⟩
    have ne : part e.val b ≠ j := by cases b; exact l; exact r
    exact Set.disjoint_left.mp (dis ne) (ends (e,b)) hz
  rintro i x y eq ⟨z,hz,hx⟩
  exact ⟨z,hz,F.read z _ _ eq hx⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {g b : ℕ}

theorem flatDividingSubwalls_aux_liftSites.bridge {M : WallGraph.Drawing G.tail G.head univ r}
    {S T : Set (Site r)} (e : Link r) (l : lo r e ∈ S) (h : hi r e ∈ T) :
    BoxGrid.Bridge G.tail G.head (flatDividingSubwalls_aux_liftSites M S) (flatDividingSubwalls_aux_liftSites M T) := by
  have left (j : Fin (M.d e+1)) : M.nodes (Subdivision.source (lo r) M.d ⟨e,j⟩)
      ∈ flatDividingSubwalls_aux_liftSites M S := by
    rw [flatDividingSubwalls_aux_liftSites.atNode]
    cases j using Fin.cases
    · exact l
    simp only [Subdivision.source,Fin.cases_succ]
    exact l
  have right : M.nodes (Subdivision.target (hi r) M.d ⟨e,Fin.last _⟩)
      ∈ flatDividingSubwalls_aux_liftSites M T := by
    simp only [Subdivision.target,Fin.lastCases_last]
    exact (flatDividingSubwalls_aux_liftSites.atNode _ (.inl _)).mpr h
  refine ⟨M.steps ⟨e,Fin.last _⟩,?_⟩
  rcases M.reads ⟨e,Fin.last _⟩ with ⟨a,z⟩|⟨a,z⟩ <;> rw [a,z]
  · exact .inl ⟨left _,right⟩
  exact .inr ⟨right,left _⟩

-- Graph Minors XIII (7.6). A block avoiding the exceptional set
-- is used whole. In each remaining block retain one clean horizontal
-- row and a clean pair of consecutive columns, for the vertical steps.
structure flatDividingSubwalls_aux_lanes (r g b : ℕ) (D : Set (Site r)) where
  width : 2 ≤ b
  room : b*(g+1) ≤ r
  x : ℕ → ℕ
  y : ℕ → ℕ
  columns : ∀ i, b*i ≤ x i ∧ x i + 1 < b*(i+1)
  rows : ∀ j, b*j ≤ y j ∧ y j < b*(j+1)
  freeX : ∀ i v, v ∈ D → x i ≤ col v → col v ≤ x i + 1 → False
  freeY : ∀ j v, v ∈ D → Tracks.row v ≠ y j

def flatDividingSubwalls_aux_tile (b : ℕ) (q : Site g) : Set (Site r) :=
  rect r (b*col q) (b*(col q+1)-1) (b*Tracks.row q) (b*(Tracks.row q+1)-1)

variable {D : Set (Site r)}

def flatDividingSubwalls_aux_lanes.cell (C : flatDividingSubwalls_aux_lanes r g b D) (q : Site g) : Set (Site r) :=
  {v ∈ flatDividingSubwalls_aux_tile b q | Disjoint (flatDividingSubwalls_aux_tile b q) D ∨ Tracks.row v = C.y (Tracks.row q) ∨
    C.x (col q) ≤ col v ∧ col v ≤ C.x (col q)+1}

theorem flatDividingSubwalls_aux_lanes.bounds (C : flatDividingSubwalls_aux_lanes r g b D) (q : Site g) :
    2 ≤ b*col q ∧ b*(col q+1) ≤ 2*r ∧
    2 ≤ b*Tracks.row q ∧ b*(Tracks.row q+1) ≤ r := by
  obtain ⟨x,X,y,Y,_⟩ := (wallPoints g).1 q
  have high : b*(col q+1) ≤ b*(g+1)*2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have low : b*(Tracks.row q+1) ≤ b*(g+1) := Nat.mul_le_mul_left _ (by omega)
  have := C.room
  exact ⟨C.width.trans (Nat.le_mul_of_pos_right _ x),by omega,
    C.width.trans (Nat.le_mul_of_pos_right _ y),by omega⟩

theorem flatDividingSubwalls_aux_lanes.spot (C : flatDividingSubwalls_aux_lanes r g b D) (q : Site g) (i j : ℕ)
    (a : b*col q ≤ i) (z : i < b*(col q+1))
    (c : b*Tracks.row q ≤ j) (d : j < b*(Tracks.row q+1)) :
    ∃ v ∈ (flatDividingSubwalls_aux_tile b q : Set (Site r)), col v = i ∧ Tracks.row v = j := by
  obtain ⟨xl,xr,yt,yb⟩ := C.bounds q
  obtain ⟨v,h,k⟩ := (wallPoints r).2.1 i j (by unfold Tracks.Point; split_ifs <;> omega)
  exact ⟨v,⟨by omega,by omega,by omega,by omega⟩,h,k⟩

theorem flatDividingSubwalls_aux_lanes.clear (C : flatDividingSubwalls_aux_lanes r g b D) (q : Site g) :
    Disjoint (C.cell q) D := by
  apply Set.disjoint_left.mpr
  rintro v ⟨hv,a|a|⟨a,z⟩⟩ hd
  · exact Set.disjoint_left.mp a hv hd
  · exact C.freeY _ _ hd a
  exact C.freeX _ _ hd a z

end
end GroupOptimization.DeltaModularIP.Disk
end
