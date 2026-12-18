import GroupOptimization.CongruencySubmodular.Offers.Replies

noncomputable section

namespace GroupOptimization.CongruencySubmodular.Offers

open GroupSFM GroupSFM.Machine Tables

structure Instance (G : Type) (d : ℕ) where
  n : ℕ
  k : ℕ
  g : Fin n → G
  a : G
  r : G
  T : Fin k → Tables.Table (Fin n) G ℚ d
  bound : ∀ j row, row ∈ (T j).rows → ∀ i, row.lengths i ≤ ((T j).chains i).length

variable {G : Type} {d : ℕ}

def dim (I : Instance G d) := Tables.size I.T

theorem n_le (I : Instance G d) : I.n ≤ dim I := by unfold dim Tables.size; omega
theorem k_le (I : Instance G d) : I.k ≤ dim I := by unfold dim Tables.size; omega

theorem sizes (I : Instance G d) (j : Fin I.k) :
    (∀ i, ((I.T j).chains i).length ≤ dim I) ∧
    (I.T j).rows.length ≤ dim I ∧ ∀ r ∈ (I.T j).rows, r.others.length ≤ dim I := by
  let s := fun j ↦ (∑ i, ((I.T j).chains i).length) +
    ((I.T j).rows.map fun row ↦ 1 + row.others.length).sum
  have h : s j ≤ dim I :=
    (Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Nat.le_add_left ..)
  unfold s at h
  constructor
  · intro i
    exact (Finset.single_le_sum (f := fun i ↦ ((I.T j).chains i).length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans ((Nat.le_add_right ..).trans h)
  · suffices h' : ∀ l : List (Row G ℚ d), (l.map fun row ↦ 1 + row.others.length).sum ≤ dim I →
        l.length ≤ dim I ∧ ∀ r ∈ l, r.others.length ≤ dim I from h' _ ((Nat.le_add_left ..).trans h)
    have aux (l : List (Row G ℚ d)) :
        l.length ≤ (l.map fun row ↦ 1 + row.others.length).sum ∧
        ∀ r ∈ l, r.others.length ≤ (l.map fun row ↦ 1 + row.others.length).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons,List.map_cons,List.sum_cons,List.mem_cons]
        refine ⟨by omega,?_⟩
        rintro r (rfl|hr)
        · omega
        · exact (ih.2 _ hr).trans (Nat.le_add_left ..)
    exact fun l hl ↦ ⟨(aux l).1.trans hl,fun r hr ↦ ((aux l).2 r hr).trans hl⟩

def vol (n w : ℕ) := n*w+n+1

theorem vector {s n w : ℕ} {v : Fin n → Value}
    (hn : n ≤ s) (hw : ∀ i, (v i).words ≤ w) :
    (Value.vec n v).words ≤ vol s w := by
  have h : ∑ i, (v i).words ≤ n*w := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hw i)
  have := Nat.mul_le_mul_right w hn
  simp only [Value.words,vol]
  omega

theorem sizeVol {Ω : Type*} {N x y : Ω → ℕ} (h : Time N x) (g : Time N y) :
    Time N (fun u ↦ vol (x u) (y u)) := ((h.mul g).add h).add (.const 1)

theorem pairVol {Ω : Type*} {N x y : Ω → ℕ} (h : Time N x) (g : Time N y) :
    Time N (fun u ↦ x u + y u + 1) := (h.add g).add (.const 1)

variable [Fintype G] [AddCommGroup G] (e : Fin (Fintype.card G) ≃ G)

def raw (I : Instance G d) := Tables.input e I.g I.a I.r I.T
def initial (I : Instance G d) := Value.pair
  (.pair (.pair (.groupIndex e I.a) (.groupIndex e I.r)) (.vec I.k fun j ↦ tableInput e (I.T j)))
  (.pair (.fixedTable e) (.labels e I.g))

theorem width (I : Instance G d) : (initial e I).width = (raw e I).width := max_comm .. 

def rowBound (m d s : ℕ) := vol d (s+1) + (m + vol s (m+1+1) + 1) + 1
def tableBound (m d s : ℕ) := vol d (vol s s) + vol s (rowBound m d s) + 1

omit [AddCommGroup G] in
theorem groupWords (x : G) : (Value.groupIndex e x).words ≤ Fintype.card G :=
  (e.symm x).isLt

theorem pw {x y : Value} {r s : ℕ} (a : x.words ≤ r) (b : y.words ≤ s) :
    (x.pair y).words ≤ r+s+1 := Nat.succ_le_succ (Nat.add_le_add a b)

omit [AddCommGroup G] in
theorem tableWords (I : Instance G d) (j : Fin I.k) :
    (tableInput e (I.T j)).words ≤ tableBound (Fintype.card G) d (dim I) := by
  obtain ⟨hc,hl,ho⟩ := sizes I j
  refine pw (vector le_rfl ?_) (vector hl ?_)
  · intro i
    refine vector (hc i) fun t ↦ ?_
    exact Nat.le_trans (List.get ((I.T j).chains i) t).isLt (n_le I)
  · intro i
    have hr := (I.T j).rows.get_mem i
    refine pw (vector le_rfl fun l ↦ Nat.succ_le_succ ((I.bound j _ hr l).trans (hc l)))
      (pw (groupWords e _) (vector (ho _ hr) ?_))
    intro t
    exact pw (groupWords e _) le_rfl

theorem sourceWords : Time (@dim G d) (fun I ↦ (initial e I).words) := by
  have m : Time (@dim G d) (fun _ ↦ Fintype.card G) := .const _
  have s : Time (@dim G d) dim := .base
  have v : Time (@dim G d) (fun _ ↦ d) := .const _
  have row : Time (@dim G d) (fun I ↦ rowBound (Fintype.card G) d (dim I)) :=
    pairVol (sizeVol v (s.add (.const 1))) (pairVol m (sizeVol s (pairVol m (.const 1))))
  have t : Time (@dim G d) (fun I ↦ tableBound (Fintype.card G) d (dim I)) :=
    pairVol (sizeVol v (sizeVol s s)) (sizeVol s row)
  exact (pairVol (pairVol (pairVol m m) (sizeVol s t))
    (pairVol (.const (Value.fixedTable e).words) (sizeVol s m))).mono fun I ↦
      pw (pw (pw (groupWords e _) (groupWords e _)) (vector (k_le I) (tableWords e I)))
        (pw le_rfl (vector (n_le I) fun _ ↦ groupWords e _))

end GroupOptimization.CongruencySubmodular.Offers
