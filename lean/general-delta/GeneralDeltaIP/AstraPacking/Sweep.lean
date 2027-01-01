import GeneralDeltaIP.AstraPacking.PeelBands

/-! # The strip estimate for all marked upsets -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def price (q L : ℕ) (r C : ℝ) :=
  (q : ℝ)*q*(4*length q L+r+C*length q L)

variable {r C z : ℝ} {A : Finset V}

theorem sweep (groups : ContainsGroups S H) (card : Fintype.card G ≤ q)
    (ctl : Control X w f H h r C) (up : ∀ i, Up (X i)) (nn : ∀ i, 0 ≤ w i)
    (pos : 0 < C) (pr : 0 < r) (feas : Feasible f h S q L)
    (start : Safe h f S H z)
    (ess : ∀ x ∈ A, f x ∉ H) (sep : Spaced A h L) (below : ∀ x ∈ A, h x + 2*L < z)
    (n : ℕ) (len : A.card + n = q*q) :
    mass w (above X f H h z) ≤ n * price q L r C := by
  induction n using Nat.strong_induction_on generalizing A z with
  | ind n ih =>
    by_cases ex : ∃ x, f x ∉ H ∧ z < h x
    · obtain ⟨x,a,b,mx,gt,za,ax,xb,wid,lo,hi,gap⟩ :=
        chooseStrip groups card ctl.mono feas start ex
      have far (y) (hy : y ∈ A) : h y + 2*L < h x := (below y hy).trans gt
      have out : x ∉ A := by intro hit; linarith [far x hit, Nat.cast_nonneg (α := ℝ) L]
      have ess' : ∀ y ∈ insert x A, f y ∉ H := by
        intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact mx
        exact ess y h
      have sep' : Spaced (insert x A) h L := by
        intro y hy t ht ne
        rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp ht with rfl|v
        · exact (ne rfl).elim
        · exact lt_abs.mpr (.inl (by linarith [far _ v]))
        · exact lt_abs.mpr (.inr (by linarith [far _ u]))
        exact sep y u t v ne
      have low : ∀ y ∈ insert x A, h y + 2*L < b := by
        intro y hy
        rcases mem_insert.mp hy with rfl|u
        · exact xb
        linarith [far y u,Nat.cast_nonneg (α := ℝ) L]
      have count := spacing groups feas card ctl.mono _ ess' sep'
      have inc := card_insert_of_notMem out
      have left := ih (n-1) (by omega) hi ess' sep' low (by omega)
      have ab : a ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) L]
      have charge := cost groups card ctl up nn pos.le ab wid lo hi (by
        unfold length width; positivity)
      refine (union nn (cover za ab gap)).trans ((add_le_add charge left).trans_eq ?_)
      change price q L r C + _ = _
      rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,sub_mul,one_mul]
      ring
    have zero (i) : ¬ above X f H h z i := fun h ↦ ex (essentialAbove h)
    have : mass w (above X f H h z) = 0 := by simp [mass,zero]
    rw [this]
    unfold price length width
    positivity

theorem strips : StripBound := by
  intro q L
  obtain ⟨C,pos,separate⟩ := heightSeparation (q*q+1)
  let r := C*(2*L+1 : ℝ)
  let R₀ := 2*r+C*(2*r)
  have pr : 0 < R₀ := by unfold R₀ r; positivity
  obtain ⟨b,big⟩ := exists_nat_gt (((q*q : ℕ) : ℝ) * price q L R₀ C)
  refine ⟨b,?_⟩
  intro V G R _ _ _ _ _ _ card S H groups f X w up mark nn feas
  obtain ⟨h,ctl,ok⟩ := controls groups card up nn feas pos (separate X w nn)
  obtain ⟨d,hd⟩ := (Set.finite_range h).bddBelow
  obtain ⟨z,_,uz,start⟩ := enough ok groups card ctl.mono (d - width q L - 1)
  have capall : cap h z = univ := by
    ext x
    have := hd (Set.mem_range_self x)
    exact iff_of_true (mem_cap.mpr (by linarith)) (mem_univ _)
  have all (i) : above X f H h z i := by simpa [above,capall] using mark i
  have out := (sweep groups card ctl up nn pos pr ok start
    (A := ∅) (by simp) (by simp [Spaced]) (by simp) (q*q) (by simp)).trans big.le
  simpa [mass,all] using out

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
