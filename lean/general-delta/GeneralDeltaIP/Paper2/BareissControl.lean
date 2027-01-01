import GeneralDeltaIP.Paper2.BareissRank

/-! # Exact integer steps and bounded control in the pivot loop -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix Finset

variable {p q n K : ℕ} {h : p ≤ q} {M : Grid p q} {T : Tableau p q}
  {i : Fin p} {j : Fin q}

theorem product_bound {x y : ℤ} {w : ℕ} (a : x.natAbs ≤ w) (b : y.natAbs ≤ w) :
    (x*y).natAbs ≤ w^2 := by
  rw [Int.natAbs_mul,sq]
  exact Nat.mul_le_mul a b

theorem cell_cost {A C : Grid p n} (e : raw T i j A = T.d • C) (hn : T.d ≠ 0)
    (hd : T.d.natAbs ≤ minorBound p K) (hb : Fits T.B (minorBound p K))
    (ha : Fits A (minorBound p K)) (x : Fin p) (y : Fin n) :
    (cell T i j A x y).Within 34 (space p K) := by
  rw [cell]
  have le := minorBound_le p K
  have h2 : minorBound p K ^ 2 ≤ space p K := Nat.le_mul_of_pos_left _ (by decide)
  by_cases hx : x = i
  · rw [ite_eq_left hx]
    exact ((Run.control_cost 2 ()).seq (Run.load_cost ((ha i y).trans le))).time (by decide)
  rw [ite_eq_right hx]
  have eq := congrArg (fun X : Grid p n ↦ X x y) e
  change (if x = i then T.d * A i y else T.B i j * A x y - T.B x j * A i y) = _ at eq
  rw [ite_eq_right hx] at eq
  have dvd : T.d ∣ T.B i j * A x y - T.B x j * A i y := ⟨C x y,eq⟩
  have u := product_bound (hb i j) (ha x y)
  have v := product_bound (hb x j) (ha i y)
  have w : (T.B i j * A x y - T.B x j * A i y).natAbs ≤ space p K :=
    (Int.natAbs_sub_le _ _).trans (by unfold space; omega)
  exact (Run.control_cost 2 ()).seq
    ((Run.mul_cost ((hb i j).trans le) ((ha x y).trans le) (u.trans h2)).seq
      ((Run.mul_cost ((hb x j).trans le) ((ha i y).trans le) (v.trans h2)).seq
        ((Run.sub_cost (u.trans h2) (v.trans h2) w).seq (Run.exact_cost w (hd.trans le) hn dvd))))

theorem pivot_cost (hp : 1 ≤ p) (a : Invariant h M T) (b : Fits M K) (hk : 1 ≤ K)
    (f : Found T.B T.R (i,j)) : (pivot h T i j).Within (160*(p*q)) (space p K) := by
  have hq := hp.trans h
  have hd := a.fits_d b hk
  have hb := a.fits_B b hk
  have hu := a.fits_U b hk
  have B := Run.dense_cost hq (cell_cost (a.raw_block f) a.nz hd hb hb)
  have U := Run.dense_cost hp (cell_cost (a.raw_adj f) a.nz hd hb hu)
  unfold pivot
  refine (B.seq (U.seq (Run.control_cost _ _))).time ?_
  have p1 : p ≤ p*q := Nat.le_mul_of_pos_right _ hq
  have q1 : q ≤ p*q := Nat.le_mul_of_pos_left _ hp
  have pp := Nat.mul_le_mul_left p h
  omega

theorem loop_correct (hp : 1 ≤ p) (a : Invariant h M T) (b : Fits M K) (hk : 1 ≤ K)
    (t : ℕ) (fuel : T.R.card + t = p) :
    let e := eliminate h 0 t T
    Invariant h M e.val ∧ stopped e.val ∧ e.Within (256*(p*q)*t+8) (space p K) := by
  induction t generalizing T with
  | zero =>
    have eq := T.R.eq_univ_of_card (by simpa using fuel)
    refine ⟨a,?_,(Run.control_cost _ _).time (by simp)⟩
    change stopped T
    intro i j hi
    exact False.elim (hi (eq.symm ▸ mem_univ i))
  | succ t ih =>
    have searchOK := search_cost ((a.fits_B b hk).mono (minorBound_le _ _)) T.R
    have pos : 1 ≤ p*q := hp.trans (Nat.le_mul_of_pos_right _ (hp.trans h))
    simp only [eliminate]
    cases eq : (search T.B 0 T.R).val with
    | none =>
      refine ⟨a,search_none eq,(searchOK.seq (Run.control_cost 8 T)).time ?_⟩
      rw [Nat.mul_succ]
      omega
    | some c =>
      rcases c with ⟨i,j⟩
      have f := search_some eq
      have fuel' : (pivot h T i j).val.R.card + t = p := by
        change (insert i T.R).card + t = p
        rw [card_insert_of_notMem (show i ∉ T.R from f.1)]
        omega
      obtain ⟨inv,halt,cost⟩ := ih (a.step f) fuel'
      refine ⟨inv,halt,
        (searchOK.seq ((pivot_cost hp a b hk f).seq ((Run.control_cost 8 ()).seq cost))).time ?_⟩
      rw [Nat.mul_succ]
      omega

def Outcome (h : p ≤ q) (M : Grid p q) : Option (Tableau p q) → Prop
  | none => M = 0
  | some T => Invariant h M T ∧ stopped T

theorem core_correct (h : p ≤ q) (hp : 1 ≤ p) (b : Fits M K) (hk : 1 ≤ K) :
    Outcome h M (core h M 0).val ∧ (core h M 0).Within (512*p*q*p) (space p K) := by
  have hw := height_le_space hp K
  have searchOK := search_cost (b.mono hw) ∅
  have p1 : p ≤ p*q := Nat.le_mul_of_pos_right _ (hp.trans h)
  have q1 : q ≤ p*q := Nat.le_mul_of_pos_left _ hp
  have pp := Nat.mul_le_mul_left p h
  have area : p*q ≤ p*q*p := Nat.le_mul_of_pos_right _ hp
  have limit : 512*p*q*p = 512*(p*q*p) := by ring
  rw [limit]
  unfold core
  dsimp only
  cases eq : (search M 0 ∅).val with
  | none =>
    refine ⟨?_,(searchOK.seq (Run.control_cost 8 none)).time (by omega)⟩
    change M = 0
    ext i j
    exact search_none eq i j (by simp)
  | some c =>
    rcases c with ⟨i,j⟩
    have nz : M i j ≠ 0 := (search_some eq).2
    dsimp only
    rw [unit_val nz,identity_val]
    obtain ⟨inv,halt,cost⟩ := loop_correct hp (inv_initial h M) b hk p (by simp [initial])
    have o := unit_cost ((b i j).trans hw) nz
    have I := identity_cost hp (hk.trans hw)
    refine ⟨⟨inv,halt⟩,(searchOK.seq (o.seq (I.seq
      ((Run.control_cost _ ()).seq (cost.seq (Run.control_cost 4 _)))))).time ?_⟩
    rw [Nat.mul_assoc 256]
    omega

theorem report_spec (h : p ≤ q) {x : Option (Tableau p q)} (a : Outcome h M x) :
    (report h x).val.spec M := by
  cases x with
  | none => rw [show M = 0 from a]; exact report_none h
  | some T => exact report_some a.1 a.2

theorem report_cost (h : p ≤ q) (x : Option (Tableau p q)) (w : ℕ) :
    (report h x).Within (8+12*p) w := by
  cases x with
  | none => exact (Run.control_cost _ _).time (by omega)
  | some T => exact Run.control_cost _ _

theorem basis_correct (h : p ≤ q) (hp : 1 ≤ p) (hq : 1 ≤ q) (b : Fits M K) (hk : 1 ≤ K) :
    (basisOf M hp hq h).val.spec M ∧
    (basisOf M hp hq h).Within (640*p*q*p) (space p K) := by
  unfold basisOf
  dsimp only
  rw [zero_val]
  obtain ⟨spec,cost⟩ := core_correct h hp b hk
  have z := zero_cost hp hq (b.mono (height_le_space hp _))
  refine ⟨report_spec h spec,(z.seq (cost.seq (report_cost h _ _))).time ?_⟩
  have le : p ≤ p*q*p := (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hp)
  rw [show 512*p*q*p = 512*(p*q*p) by ring,show 640*p*q*p = 640*(p*q*p) by ring]
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
