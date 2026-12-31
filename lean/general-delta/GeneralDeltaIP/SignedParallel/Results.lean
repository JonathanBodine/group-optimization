import GeneralDeltaChallenges.SignedAlternative
import GeneralDeltaIP.SignedPaths.Results

/-! # Preservation of path closure under relabeling and switching -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G H J : Net V} {S B : Set V} {x y : V} {b : ZMod 2}
  {w : Cost V} {d k : ℕ} {p q : V → ZMod 2}

theorem Parallel.symm (h : Parallel G H) : Parallel H G :=
  fun x y ↦ (h x y).symm

theorem Parallel.trans (h : Parallel G H) (g : Parallel H J) : Parallel G J :=
  fun x y ↦ (h x y).trans (g x y)

theorem Trip.relabel (h : Trip G w x y b S d) (par : Parallel G H) :
    ∃ c, Trip H w x y c S d := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | step edge away _ ih =>
    obtain ⟨_,adj⟩ := (par _ _).mp ⟨_,edge⟩
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.step adj away tail⟩

theorem Path.relabel (h : Path G x y b S) (par : Parallel G H) :
    ∃ c, Path H x y c S := Trip.relabel h par

theorem parallelClosure : ParallelClosure := by
  intro V G H par D B closed x hx y hy b S path sub
  obtain ⟨c,original⟩ := path.relabel par.symm
  exact closed x hx y hy c S original sub

theorem Net.shift_adj (h : G.adj x y b) (p : V → ZMod 2) :
    (G.shift p).adj x y (p x + b + p y) := by
  change G.adj x y (p x + (p x + b + p y) + p y)
  rwa [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem Net.parallel_shift (G : Net V) (p : V → ZMod 2) : Parallel G (G.shift p) := by
  intro x y
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,Net.shift_adj h p⟩
  · rintro ⟨b,h⟩
    exact ⟨p x + b + p y,h⟩

theorem Net.shift_shift (G : Net V) (p q : V → ZMod 2) :
    (G.shift p).shift q = G.shift (p + q) := by
  unfold shift
  congr 1
  funext x y b
  simp only [Pi.add_apply]
  congr 1
  ac_rfl

theorem Extra.unshift (h : Extra (G.shift p) k) : Extra G k := by
  obtain ⟨q,A,model,extra⟩ := h
  rw [Net.shift_shift] at model extra
  exact ⟨p + q,A,model,extra⟩

theorem Balanced.unshift (h : Balanced (G.shift p) B q) : Balanced G B (p + q) := by
  intro x hx y hy b adj
  have label := h x hx y hy _ (Net.shift_adj adj p)
  simp only [Pi.add_apply]
  calc
    b = p x + (p x + b + p y) + p y := by
      rw [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    _ = p x + q x + (p y + q y) := by rw [label]; ac_rfl

end GroupOptimization.GeneralDeltaIP.Signed
