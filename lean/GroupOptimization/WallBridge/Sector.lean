module

public import GroupOptimization.WallBridge.Span

/-!
# Sectors of the large wall

For a p-cluster cycle of width w, split the 2pw columns into p
sectors of 2w consecutive columns. Use the first w horizontal rings
at both interfaces. The w spokes of each parity allow all changes
of row in the appropriate direction.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Sector

open DirectedPaths LinkageWall

variable {p w : ℕ} (hw : 2 ≤ w) (i : Fin p)

private theorem limits (i : Fin p) (w : ℕ) :
    2*w*i.val + 2*w ≤ 2*(p*w) := by
  have h := Nat.mul_le_mul_left (2*w) i.isLt
  rw [Nat.mul_succ] at h
  exact h.trans_eq (by ring)

def lo : Fin (2*(p*w)) := ⟨2*w*i.val,by have := hw; have := limits i w; omega⟩
def hi : Fin (2*(p*w)) := ⟨2*w*i.val+2*w-1,by have := hw; have := limits i w; omega⟩

theorem width : (lo hw i).val < (hi hw i).val := by
  change 2*w*i.val < 2*w*i.val+2*w-1
  omega

theorem progress : (lo hw (after i)).val = ((hi hw i).val+1) % (2*(p*w)) := by
  change 2*w*((i.val+1)%p) = (2*w*i.val+2*w-1+1)%(2*(p*w))
  rw [Nat.sub_add_cancel (by omega),← Nat.mul_succ]
  by_cases h : i.val+1 < p
  · have ht := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*w by omega)
    rw [show 2*w*p = 2*(p*w) by ring] at ht
    rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt ht]
  have he : i.val+1 = p := by omega
  rw [Nat.succ_eq_add_one,he,show 2*w*p = 2*(p*w) by ring,Nat.mod_self,Nat.mod_self,Nat.mul_zero]

def range (j : Fin (2*(p*w))) := (lo hw i).val ≤ j.val ∧ j.val ≤ (hi hw i).val

theorem start : range hw i (lo hw i) := ⟨le_rfl,(width hw i).le⟩
theorem finish : range hw i (hi hw i) := ⟨(width hw i).le,le_rfl⟩

theorem unique {i j : Fin p} {c : Fin (2*(p*w))} (h : range hw i c) (h' : range hw j c) :
    i = j := by
  change 2*w*i.val ≤ c.val ∧ c.val ≤ 2*w*i.val+2*w-1 at h
  change 2*w*j.val ≤ c.val ∧ c.val ≤ 2*w*j.val+2*w-1 at h'
  rcases lt_trichotomy i j with hi|he|hj
  · have := Nat.mul_le_mul_left (2*w) (show i.val+1 ≤ j.val from hi)
    rw [Nat.mul_succ] at this
    omega
  · exact he
  have := Nat.mul_le_mul_left (2*w) (show j.val+1 ≤ i.val from hj)
  rw [Nat.mul_succ] at this
  omega

theorem next_ne (hp : 2 ≤ p) : after i ≠ i := by
  intro h
  have e : (i.val+1)%p = i.val := congrArg Fin.val h
  by_cases hh : i.val + 1 < p
  · rw [Nat.mod_eq_of_lt hh] at e
    omega
  rw [show i.val+1 = p by omega,Nat.mod_self] at e
  omega

theorem next_injective : Function.Injective (@after p) := by
  intro i j h
  have he : (i.val+1)%p = (j.val+1)%p := congrArg Fin.val h
  by_cases hi : i.val+1 < p
  · rw [Nat.mod_eq_of_lt hi] at he
    by_cases hj : j.val+1 < p
    · rw [Nat.mod_eq_of_lt hj] at he
      exact Fin.ext (by omega)
    rw [show j.val+1 = p by omega,Nat.mod_self] at he
    omega
  rw [show i.val+1 = p by omega,Nat.mod_self] at he
  by_cases hj : j.val+1 < p
  · rw [Nat.mod_eq_of_lt hj] at he
    omega
  exact Fin.ext (by omega)

theorem distinct_ends (j : Fin p) : lo hw i ≠ hi hw j := by
  intro h
  have he : i = j := unique hw (start hw i) (by rw [h]; exact finish hw j)
  subst j
  exact (width hw i).ne (congrArg Fin.val h)

def region := {v : WallVert (p*w) | range hw i v.1.2}

theorem disjoint : Pairwise fun i j : Fin p ↦ Disjoint (region hw i) (region hw j) :=
  fun _ _ ne ↦ Set.disjoint_left.mpr (fun _ hi hj ↦ ne (unique hw hi hj))

def line (i : Fin p) (a : Fin w) : Fin (p*w) :=
  ⟨a.val,a.isLt.trans_le (Nat.le_mul_of_pos_left _ i.pos)⟩

def horizontal (a : Fin w) := {v ∈ region hw i | v.1.1 = line i a}

theorem row_disjoint :
    Pairwise fun a b : Fin w ↦ Disjoint (horizontal hw i a) (horizontal hw i b) := by
  intro a b ne
  apply Set.disjoint_left.mpr
  intro v ha hb
  have he := congrArg Fin.val (ha.2.symm.trans hb.2)
  exact ne (Fin.ext he)

def lane (a b u : Fin w) : Fin (2*(p*w)) :=
  ⟨2*w*i.val + 2*u.val + (if a.val ≤ b.val then 0 else 1),
    by have := limits i w; split <;> omega⟩

theorem registered (a b u : Fin w) : range hw i (lane (w := w) i a b u) := by
  unfold range lo lane hi
  dsimp
  split <;> omega

def vertical (a b u : Fin w) := {v : WallVert (p*w) | v.1.2 = lane i a b u}

theorem placed (a b u : Fin w) : vertical i a b u ⊆ region hw i := by
  intro v hv
  change range hw i v.1.2
  rw [show v.1.2 = lane i a b u from hv]
  exact registered hw i a b u

theorem col_disjoint (a b : Fin w) :
    Pairwise fun u t ↦ Disjoint (vertical i a b u) (vertical i a b t) := by
  intro u t ne
  apply Set.disjoint_left.mpr
  intro v hv hv'
  have he := congrArg Fin.val (show lane i a b u = lane i a b t from
    (show v.1.2 = lane i a b u from hv).symm.trans hv')
  unfold lane at he
  exact ne (Fin.ext (by dsimp at he; omega))

def entry : Fin w ↪ WallVert (p*w) where
  toFun a := inNail (line i a,lo hw i)
  inj' _ _ h := Fin.ext (congrArg (fun v : WallVert (p*w) ↦ v.1.1.val) h)

def exit : Fin w ↪ WallVert (p*w) where
  toFun a := outNail (line i a,hi hw i)
  inj' _ _ h := Fin.ext (congrArg (fun v : WallVert (p*w) ↦ v.1.1.val) h)

theorem edge (a : Fin w) :
    (CylindricalWall (p*w)).Adj (exit hw i a) (entry hw (after i) a) :=
  Or.inr ⟨Or.inl ⟨rfl,progress hw i⟩,rfl,rfl⟩

end GroupOptimization.WallBridge.Sector
