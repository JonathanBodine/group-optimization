import GroupOptimization.RAM.Registers

/-!
# Reading a rational LP in the prescribed memory order

The scalar bank starts with the matrix rows, then the right-hand
side and objective. Other slots initially hold zero. Only dimension
indices are present in the address bank.
-/

namespace GroupOptimization.GroupSFM

open OAI.Optimization.LinearProgramming RAMSim

namespace Machine.Value

variable {m d : ℕ}

theorem list_fn {α : Type*} (e : α → Value) (x : Fin m → α) :
    list e (List.ofFn x) = vec m (fun i ↦ e (x i)) := by
  refine vec_eq List.length_ofFn fun i j h ↦ ?_
  rw [List.get_eq_getElem, List.getElem_ofFn]
  rw [show (⟨i.val, _⟩ : Fin m) = j from Fin.ext h]

theorem totals (xs : List ℚ) :
    RAM.totalBits xs ≤ xs.length * ((list rat xs).width + 2) := by
  have h := (xs.map RAM.ratBits).sum_le_length_nsmul ((list rat xs).width + 2) ?_
  · simpa only [RAM.totalBits, List.length_map, smul_eq_mul] using h
  intro n hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
  exact (sizes q).2.trans (Nat.add_le_add_right (list_mem (enc := rat) hq).2 2)

/-- A suffix accumulator during flattening. -/
def entries (xs : List (Fin d → ℚ)) : Value :=
  list rat (xs.map List.ofFn).flatten

theorem entries_words (xs : List (Fin d → ℚ)) :
    (entries xs).words = xs.length * d + xs.length * d + 1 := by
  have h : (xs.map List.ofFn).flatten.length = xs.length * d := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, add_mul, add_comm]
  simp [entries, list, words, h]

theorem entries_width {xs ys : List (Fin d → ℚ)} (h : ys ⊆ xs) :
    (entries ys).width ≤ (list rats xs).width := by
  apply list_width
  intro q hq
  obtain ⟨r, hr, hm⟩ := List.mem_flatten.mp hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
  exact (rats_entry x j).trans (list_mem (enc := rats) (h hx)).2

end Machine.Value

namespace Machine.Run

variable {Ω : Type*} {E : Env Ω} {m d U j : Ω → ℕ}
  {A : ∀ u, Matrix (Fin (m u)) (Fin (d u)) ℚ}
  {b : ∀ u, Fin (m u) → ℚ} {c : ∀ u, Fin (d u) → ℚ}

theorem toList {α : Ω → Type*} {e : ∀ u, α u → Value} {x : ∀ u, Fin (m u) → α u}
    (h : SP E (fun u ↦ .vec (m u) fun i ↦ e u (x u i))) :
    SP E (fun u ↦ .list (e u) (List.ofFn (x u))) :=
  h.congr fun _ ↦ (Value.list_fn ..).symm

theorem flattenRows {xs : ∀ u, List (Fin (d u) → ℚ)}
    (hx : SP E (fun u ↦ .list Value.rats (xs u)))
    (hd : SP E (fun u ↦ .idx (d u))) :
    SP E (fun u ↦ .entries (xs u)) := by
  refine hx.share fun D l h hw ↦ ?_
  have hs := h.len.idx_time.mul (l.time hd.idx_time)
  refine h.scan (g := fun _ ↦ Value.entries)
    (nil D (A := fun _ ↦ ℚ) (fun _ ↦ .rat)) ⟨?_, ?_⟩ ?_
  · refine (((hs.add hs).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    rw [Value.entries_words, List.length_drop]
    gcongr <;> first | exact Nat.sub_le .. | exact le_rfl
  · exact ((hw.pull Sigma.fst).restrict fun _ _ hy ↦ hy.1).mono fun _ ↦
      Value.entries_width (List.drop_sublist ..).subset
  · intro F p x ys ha hb
    have hv := ha.toList (e := fun _ ↦ .rat) (x := x)
    exact hv.append hb

theorem scalarInput (hd : SP E (fun u ↦ .idx (d u)))
    (hA : SP E (fun u ↦ .mat (A u))) (hb : SP E (fun u ↦ .rats (b u)))
    (hc : SP E (fun u ↦ .rats (c u))) :
    SP E (fun u ↦ .list .rat (lpInput (A u) (b u) ++ List.ofFn (c u))) := by
  have ha := hA.toList (e := fun _ ↦ .rats) (x := fun u i ↦ A u i)
  have hm := ha.flattenRows hd
  have h := hm.append (hb.toList (e := fun _ ↦ .rat) (x := b))
  exact (h.append (hc.toList (e := fun _ ↦ .rat) (x := c))).congr fun _ ↦ by
    simp only [List.map_ofFn, Function.comp_def, lpInput]

variable {xs : Ω → List ℚ}

theorem loadScalar (hx : SP E (fun u ↦ .list .rat (xs u)))
    (hj : SP E (fun u ↦ .idx (j u))) :
    SP E (fun u ↦ .rat ((xs u)[j u]?.getD 0)) := by
  refine (hj.lt hx.len).branchOn ?_ ?_
  · intro D l
    refine ((hx.pull l).listGet (i := fun i ↦ ⟨_, i.2⟩) (hj.pull l)).congr fun i ↦ ?_
    rw [List.getElem?_eq_getElem i.2]
    rfl
  · intro D _
    refine (zeroQ D).congr fun i ↦ ?_
    rw [List.getElem?_eq_none (le_of_not_gt i.2)]
    rfl

private theorem twoDimensions (m d j : ℕ) :
    (if j = 0 then m else if j = 1 then d else 0) = [m,d][j]?.getD 0 := by
  cases j with
  | zero => rfl
  | succ j => cases j <;> rfl

theorem initialRAM (hu : SP E (fun u ↦ .idx (U u)))
    (hm : SP E (fun u ↦ .idx (m u))) (hd : SP E (fun u ↦ .idx (d u)))
    (hx : SP E (fun u ↦ .list .rat (xs u))) :
    SP E (fun u ↦ .registers (U u) (RAM.start [m u,d u] (xs u))) := by
  have hdata : SP E (fun u ↦ .rats fun i : Fin (U u) ↦ (xs u)[i.val]?.getD 0) :=
    hu.vector fun _ l hi ↦ (hx.pull l).loadScalar hi
  have haddr : SP E (fun u ↦ .vec (U u) fun i ↦ .idx ([m u,d u][i.val]?.getD 0)) := by
    refine hu.vec fun D l hi ↦ ?_
    have h := (hi.eq (one D)).iteIdx (hd.pull l) (zero D)
    exact ((hi.eq (zero D)).iteIdx (hm.pull l) h).congr fun _ ↦ by rw [twoDimensions]
  exact ((zero E).both ((no E).both (const E 3))).both (hdata.both haddr)

end Machine.Run

end GroupOptimization.GroupSFM
