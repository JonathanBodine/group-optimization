import GeneralDeltaIP.AstraRegular.GTrack

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

/-- Symmetric edge costs singling out a family of vertex-disjoint tracks.
A zero cost connection from one terminal to another is nonzero, and its
other endpoint is uniquely determined. -/
structure Selective (G : Net Γ V) (A : Set V) (p : V → Γ) (w : Cost Γ V) : Prop where
  sym : ∀ u v d, w u v d = w v u (-d)
  different : ∀ {x y d S}, Trip G w x y d S 0 → x ∈ A → y ∈ A → x ≠ y → p x + d ≠ p y
  unique : ∀ {x y z d S e T}, Trip G w x y d S 0 → Trip G w x z e T 0 →
    x ∈ A → y ∈ A → z ∈ A → x ≠ y → x ≠ z → y = z

theorem Trip.potential {x y : V} {S d n} (h : Trip G w x y d S n) :
    ∃ f : V → Γ, f x + d = f y ∧ ∀ v : Cost Γ V,
      (∀ i ∈ S, ∀ j ∈ S, ∀ e, f i + e = f j → v i j e = 0) → Trip G v x y d S 0 := by
  induction h with
  | nil x => exact ⟨0,add_zero _,fun _ _ ↦ .nil _⟩
  | @step x u y e d S n adj away tail ih =>
    obtain ⟨g,eq,ih⟩ := ih
    let f : V → Γ := Function.update g x (g u - e)
    have old : ∀ i ∈ S, f i = g i := fun i hi ↦
      Function.update_of_ne (show i ≠ x from fun h ↦ away (h ▸ hi)) _ _
    have init : f x + e = f u := by simp [old u tail.left, show f x = g u - e by simp [f]]
    refine ⟨f, by rw [← add_assoc,init,old u tail.left,old y tail.right,eq], ?_⟩
    intro v hv
    have sub := Set.subset_insert x S
    have ht := ih v (fun i hi j hj b hb ↦ hv i (sub hi) j (sub hj) b
      (by rw [old i hi,old j hj,hb]))
    simpa [hv x (Set.mem_insert _ _) u (sub tail.left) e init] using Trip.step adj away ht

section
variable {ι : Type} (T : ι → Track G 0) (f : ι → V → Γ)

def toll (x y : V) (d : Γ) : ℕ :=
  if ∃ i, x ∈ (T i).S ∧ y ∈ (T i).S ∧ f i x + d = f i y then 0 else 1

theorem toll.travel (sep : Pairwise fun i j ↦ Disjoint (T i).S (T j).S)
    {x y d S} (h : Trip G (toll T f) x y d S 0) (e : x ≠ y) :
    ∃ i, x ∈ (T i).S ∧ y ∈ (T i).S ∧ f i x + d = f i y := by
  generalize he : 0 = n at h
  induction h with
  | nil => exact False.elim (e rfl)
  | @step x u y a d S n adj away tail ih =>
    obtain ⟨zero,hn⟩ := Nat.add_eq_zero_iff.mp he.symm
    simp [toll] at zero
    obtain ⟨i,hx,hu,eq⟩ := zero
    by_cases eu : u = y
    · subst y
      exact ⟨i,hx,hu,by rw [(tail.same rfl).1,add_zero,eq]⟩
    obtain ⟨j,hj,hy,eq'⟩ := ih eu hn.symm
    have ij : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) hu hj
    subst j
    exact ⟨i,hx,hy,by rw [← add_assoc,eq,eq']⟩

theorem chooseCost (sep : Pairwise fun i j ↦ Disjoint (T i).S (T j).S)
    (only : ∀ i, Marked D A (T i))
    (diff : ∀ i, (T i).y ∈ A → (T i).x ≠ (T i).y → p (T i).x + (T i).gain ≠ p (T i).y) :
    ∃ v : Cost Γ V, Selective G A p v ∧
      ∀ i, Trip G v (T i).x (T i).y (T i).gain (T i).S 0 := by
  choose g eq hh using fun i ↦ (T i).trip.potential
  refine ⟨toll T g,⟨?_,?_,?_⟩,fun i ↦ hh i _ ?_⟩
  · intro u v d
    have h : (∃ i, u ∈ (T i).S ∧ v ∈ (T i).S ∧ g i u + d = g i v) ↔
        (∃ i, v ∈ (T i).S ∧ u ∈ (T i).S ∧ g i v + -d = g i u) := by
      simp only [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm (a := g _ v)]
      grind
    simp only [toll,h]
  · intro x y d S h hx hy e he
    obtain ⟨i,ux,uy,m⟩ := toll.travel T g sep h e
    have base := eq i
    rcases (only i).only x hx ux with rfl|rfl <;>
      rcases (only i).only y hy uy with rfl|rfl
    · exact e rfl
    · exact diff i hy e (by rw [← add_left_cancel (m.trans base.symm),he])
    · apply diff i hx e.symm
      rw [← he, add_assoc, show d + (T i).gain = 0 by
        apply add_left_cancel (a := g i (T i).y)
        rw [← add_assoc,m,base,add_zero],add_zero]
    · exact e rfl
  · intro x y z d S e R h k hx hy hz xy xz
    obtain ⟨i,ix,iy,_⟩ := toll.travel T g sep h xy
    obtain ⟨j,jx,jz,_⟩ := toll.travel T g sep k xz
    have eq : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) ix jx
    subst j
    have := (only i).only x hx ix
    have := (only i).only y hy iy
    have := (only i).only z hz jz
    grind
  · intro x hx y hy d hd
    rw [toll, ite_eq_left (show ∃ j, x ∈ (T j).S ∧ y ∈ (T j).S ∧ g j x + d = g j y from ⟨i,hx,hy,hd⟩)]
end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
