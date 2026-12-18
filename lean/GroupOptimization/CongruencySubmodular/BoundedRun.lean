import GroupOptimization.CongruencySubmodular.RequestLists
import GroupOptimization.Minimization.Seed.Silent

/-! # Costs of enumeration without register arithmetic

Indices and vector lengths may be as large as the whole enumeration. A bound on
loop state sizes suffices for polynomial time in that parameter. Comparisons
and copying preserve the original register width independently of this bound.
-/

namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM.Machine

def budget : Code → ℕ → ℕ
  | .prim _, s | .ask, s => (s+(s+2)^2+1)^2
  | .pair p q, s =>
    budget p s + budget q s + 1 + (2*budget p s + 2*budget q s + 2)^2
  | .comp p q, s => budget p s + budget q (s + budget p s) + 1
  | .branch p q r, s => budget p s + (budget q s + budget r s) + 1
  | .tab p q, s => budget p s + (s * budget q (3*s+4) + (s+1)^2) + 1
  | .loop p q r, s => budget p s + (budget q s + (s * budget r (3*s+4) + (s+1)^2) + 1) + 1

theorem budgetTime {Ω : Type*} {N x : Ω → ℕ} (p : Code) (h : Time N x) :
    Time N (fun i ↦ budget p (x i)) := by
  induction p generalizing x with
  | prim | ask => exact ((h.add ((h.add (.const 2)).pow 2)).add (.const 1)).pow 2
  | pair _ _ a b =>
    have z := Small.const (N := N) (P := fun _ _ ↦ True) 2
    exact (((a h).add (b h)).add (.const 1)).add ((((z.mul (a h)).add (z.mul (b h))).add z).pow 2)
  | comp _ _ a b => exact ((a h).add (b (h.add (a h)))).add (.const 1)
  | branch _ _ _ a b c => exact ((a h).add ((b h).add (c h))).add (.const 1)
  | tab _ _ a b =>
    have r := h.mul (b (((Small.const 3).mul h).add (.const 4)))
    exact ((a h).add (r.add ((h.add (.const 1)).pow 2))).add (.const 1)
  | loop _ _ _ a b c =>
    have r := h.mul (c (((Small.const 3).mul h).add (.const 4)))
    exact ((a h).add (((b h).add (r.add ((h.add (.const 1)).pow 2))).add (.const 1))).add (.const 1)

def Limited (N : ℕ) (p : Code) (x y : Value) : Prop :=
  ∀ s, N ≤ s → x.words ≤ s → ∃ t, Exec silent p x t y ∧
    t.time ≤ budget p s ∧ t.bits ≤ x.width ∧ y.words ≤ t.time ∧ y.width ≤ x.width

namespace Limited

variable {N n k : ℕ} {p q r : Code} {x y z : Value}

theorem prim {a : Prim} (h : a.eval x = some y)
    (hw : y.words ≤ (x.words+2)^2) (hb : y.width ≤ x.width) :
    Limited N (.prim a) x y := by
  intro s _ hs
  exact ⟨_,.prim h, Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.add_le_add hs (hw.trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hs _) _)))) _,
    max_le le_rfl hb, le_trans (by omega : y.words ≤ x.words+y.words+1)
      (Nat.le_self_pow (by decide) _),hb⟩

theorem fst : Limited N left (.pair x y) x :=
  prim rfl (le_trans (by simp only [Value.words]; omega) (Nat.le_self_pow (by decide) _)) (le_max_left ..)

theorem snd : Limited N right (.pair x y) y :=
  prim rfl (le_trans (by simp only [Value.words]; omega) (Nat.le_self_pow (by decide) _))
    (le_max_right ..)

theorem comp (a : Limited N p x y) (b : Limited N q y z) : Limited N (.comp p q) x z := by
  intro s hn hs
  obtain ⟨t,ht,tt,tb,tw,ty⟩ := a s hn hs
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b (s + budget p s) (by omega) (by omega)
  exact ⟨_,.comp ht hu,Nat.succ_le_succ (Nat.add_le_add tt ut),max_le tb (ub.trans ty),
    uw.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)),uy.trans ty⟩

theorem pair (a : Limited N p x y) (b : Limited N q x z) : Limited N (.pair p q) x (.pair y z) := by
  intro s hn hs
  obtain ⟨t,ht,tt,tb,tw,ty⟩ := a s hn hs
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b s hn hs
  refine ⟨_,.pair ht hu, Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add tt ut))
    (Nat.pow_le_pow_left ?_ _),max_le (max_le tb ub) (max_le ty uy),?_,max_le ty uy⟩
  · simp only [Value.words]; omega
  · simp only [Value.words,Cost.pair,Cost.join]; omega

theorem yes (a : Limited N p x (.bit true)) (b : Limited N q x y) :
    Limited N (.branch p q r) x y := by
  intro s hn hs
  obtain ⟨t,ht,tt,tb,_⟩ := a s hn hs
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b s hn hs
  exact ⟨_,.branchT ht hu,Nat.succ_le_succ (Nat.add_le_add tt (ut.trans (Nat.le_add_right ..))),
    max_le tb ub,uw.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)),uy⟩

theorem no (a : Limited N p x (.bit false)) (b : Limited N r x y) :
    Limited N (.branch p q r) x y := by
  intro s hn hs
  obtain ⟨t,ht,tt,tb,_⟩ := a s hn hs
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b s hn hs
  exact ⟨_,.branchF ht hu,Nat.succ_le_succ (Nat.add_le_add tt (ut.trans (Nat.le_add_left ..))),
    max_le tb ub,uw.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)),uy⟩

private theorem block {s : ℕ} {c : Fin n → Cost} (hn : n ≤ s)
    (h : ∀ i, (c i).time ≤ budget q (3*s+4)) :
    (Cost.many c).time ≤ s * budget q (3*s+4) + (s+1)^2 := by
  refine Nat.add_le_add (le_trans (Finset.sum_le_sum fun i _ ↦ h i) ?_)
    (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
  simpa using Nat.mul_le_mul_right (budget q (3*s+4)) hn

theorem tab {v : Fin n → Value} (a : Limited N p x (.idx n)) (hn : n ≤ N)
    (body : ∀ i : Fin n, Limited N q (.pair x (.idx i.val)) (v i)) :
    Limited N (.tab p q) x (.vec n v) := by
  intro s h hs
  obtain ⟨t,ht,tt,tb,_⟩ := a s h hs
  choose c he hc hb hw hv using fun i ↦ body i (3*s+4) (by omega)
    (by simp only [Value.words]; omega)
  simp only [Value.width,max_zero] at hb hv
  refine ⟨_,.tab ht he,Nat.succ_le_succ (Nat.add_le_add tt (block (hn.trans h) hc)),
    max_le tb (Finset.sup_le (s := Finset.univ) fun i _ ↦ hb i),?_,Finset.sup_le (s := Finset.univ) fun i _ ↦ hv i⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hw i
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (n+1)
  simp only [Value.words,Cost.join,Cost.many]
  omega

theorem loop {v : ℕ → Value} (a : Limited N p x (.idx n)) (hn : n ≤ N)
    (b : Limited N q x (v 0)) (store : ∀ i < n, (v i).words ≤ N)
    (body : ∀ i, i < n → Limited N r (.pair x (.pair (.idx i) (v i))) (v (i+1))) :
    Limited N (.loop p q r) x (v n) := by
  intro s h hs
  obtain ⟨t,ht,tt,tb,_⟩ := a s h hs
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b s h hs
  choose c he hc hb hw hv using fun i : Fin n ↦ body i.val i.isLt (3*s+4) (by omega)
    (by have := store i.val i.isLt; simp only [Value.words]; omega)
  simp only [Value.width,zero_max] at hb hv
  have width (k) (hk : k ≤ n) : (v k).width ≤ x.width := by
    induction k with
    | zero => exact uy
    | succ k ih => exact (hv ⟨k,hk⟩).trans (max_le le_rfl (ih (by omega)))
  refine ⟨_,.loop (y := v) ht hu he,Nat.succ_le_succ (Nat.add_le_add tt
    (Nat.succ_le_succ (Nat.add_le_add ut (block (hn.trans h) hc)))),max_le tb (max_le ub
      (Finset.sup_le (s := Finset.univ) fun i _ ↦ (hb i).trans (max_le le_rfl (width _ i.isLt.le)))),?_,width _ le_rfl⟩
  cases n with
  | zero => simp only [Cost.join]; omega
  | succ n =>
    have ht := (hw (Fin.last n)).trans (Cost.many_le (a := c) (Fin.last n)).1
    simp only [Fin.val_last,Cost.join] at *
    omega

end Limited
end GroupOptimization.CongruencySubmodular.Requests
