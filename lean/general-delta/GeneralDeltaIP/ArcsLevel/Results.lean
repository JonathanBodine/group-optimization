import GeneralDeltaIP.ArcsLevel.Basic

/-! # Connecting a perimeter interval and turning both endpoints inwards -/

namespace GroupOptimization.GeneralDeltaIP.Arcs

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

theorem level : Level := by
  intro n d a b le ha hb x h
  exact connect le ha hb x h

theorem turn : Turn := by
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

end GroupOptimization.GeneralDeltaIP.Arcs
