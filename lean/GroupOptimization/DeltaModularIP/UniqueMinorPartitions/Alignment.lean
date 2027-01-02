import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.AlignmentHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.SwitchesOnInducedPathsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Two enumerations of a line by distinct vertices differ by translation
and possibly reversal. Put the tie between the two neighboring sites. -/
private theorem alignment_aux_index (g : ℤ → ℤ) (inj : Injective g)
    (step : ∀ x, g (x+1) = g x - 1 ∨ g (x+1) = g x + 1) :
    ConsecutiveIndex (fun x ↦ 2 * g x) (fun x ↦ g x + g (x+1)) := by
  have dir : ∀ x, g (x+1) - g x = g (0+1) - g 0 := by
    apply alignment_aux_constant (fun x ↦ g (x+1) - g x)
    intro i
    have ne : g (i+1+1) ≠ g i := inj.ne (by omega)
    have := step i
    have := step (i+1)
    omega
  simp only [ConsecutiveIndex]
  constructor
  · intro x
    refine ⟨even_two_mul _, ?_⟩
    rcases step x with h | h
    · exact ⟨g x - 1, by omega⟩
    · exact ⟨g x, by omega⟩
  rcases step 0 with h | h
  · right; intro x; have := dir x; constructor <;> omega
  · left; intro x; have := dir x; constructor <;> omega

open Shared Shared.Alignment in
/-- Lemma D.41 (Alignment). Disjoint induced two-way infinite paths fall into classes.
There are no cross-class edges. Within a class align the paths consecutively, with
rows even and columns odd, so cross-path adjacency is exactly index difference one. -/
theorem alignment {R C S T : Type} [Fintype S] [Fintype T] (P : Data R C S T)
    (hP : Admissible P) (K : ℕ) (L : Fin K → InducedPath P)
    (_disjoint : Pairwise fun i j ↦ Disjoint (Set.range (L i).site) (Set.range (L j).site) ∧
      Disjoint (Set.range (L i).tie) (Set.range (L j).tie)) :
    ∃ (classes : Setoid (Fin K)) (u v : Fin K → ℤ → ℤ),
      (∀ i, ConsecutiveIndex (u i) (v i)) ∧
      ∀ i j, i ≠ j → ∀ a b,
        P.jump ((L i).site a) ((L j).tie b) = 1 ↔ classes.r i j ∧ |u i a - v j b| = 1 := by
  let A := asTimed P
  have loc := switchesOnInducedPaths_aux_local P hP
  have rev : Local (Timed.reversed A) := ⟨loc.across, loc.bound, loc.back, loc.test⟩
  have line (i : Fin K) : Cross.line A (L i).site (L i).tie := (L i).induced
  -- Compare jump rows only on columns carried by the family.
  let f (i : Fin K) (a : ℤ) (w : Fin K × ℤ) := P.jump ((L i).site a) ((L w.1).tie w.2)
  have own (i : Fin K) (a b : ℤ) : f i a (i,b) = 1 ↔ a = b ∨ a = b+1 :=
    (L i).induced a b
  have inj (i) : Injective (f i) := by
    intro a b eq
    have ab := (own i a b).mp (by rw [eq]; exact (own i b b).mpr (.inl rfl))
    have ba := (own i b a).mp (by rw [← eq]; exact (own i a a).mpr (.inl rfl))
    omega
  have hit (i j : Fin K) (a b : ℤ) :
      f i a (j,b) = 1 ↔ f i a = f j b ∨ f i a = f j (b+1) := by
    have twin (x : ℤ) (left : f i a (j,x-1) = 1) (right : f i a (j,x) = 1) :
        f i a = f j x := by
      funext w
      exact twins A loc _ _ (line j) ((L i).site a) x ⟨left,right⟩ _
        ⟨_, _, line w.1, w.2, rfl⟩
    constructor
    · intro h
      have row : carried (Timed.reversed A) ((L i).site a) :=
        ⟨_, _, reverseLine A _ _ (line i), a-1, by simp⟩
      rcases second _ rev _ _ (reverseLine A _ _ (line j)) _ row b h with l | r
      · exact .inl (twin b l h)
      · exact .inr (twin (b+1) (by simpa using h) r)
    · rintro (e|e) <;> rw [e, own] <;> simp
  have step (i j : Fin K) (x y : ℤ) (e : f i x = f j y) :
      (f i (x+1) = f j (y-1) ∨ f i (x+1) = f j (y+1)) ∧
      (f i (x-1) = f j (y-1) ∨ f i (x-1) = f j (y+1)) := by
    have adj (b : ℤ) (h : f i x (i,b) = 1) :
        f j (y-1) (i,b) = 1 ∨ f j (y+1) (i,b) = 1 := by
      rw [e] at h
      exact second A loc _ _ (line j) _ ⟨_,_,line i,b,rfl⟩ y h
    have other (t z : ℤ) (ne : t ≠ y) (h : f j t = f i z ∨ f j t = f i x) :
        f i z = f j t := (h.resolve_right (fun q ↦ ne (inj j (q.trans e)))).symm
    constructor
    · have p := adj x ((own i x x).mpr (.inl rfl))
      rw [hit, hit] at p
      exact p.imp (fun h ↦ other _ _ (by omega) h.symm) (fun h ↦ other _ _ (by omega) h.symm)
    · have p := adj (x-1) ((own i x _).mpr (.inr (by omega)))
      rw [hit, hit, sub_add_cancel] at p
      exact p.imp (fun h ↦ other _ _ (by omega) h) (fun h ↦ other _ _ (by omega) h)
  have cover (i j : Fin K) (x y : ℤ) (e : f i x = f j y) : Set.range (f i) ⊆ Set.range (f j) := by
    have both (a : ℤ) (h : f i a ∈ Set.range (f j)) :
        f i (a+1) ∈ Set.range (f j) ∧ f i (a-1) ∈ Set.range (f j) := by
      obtain ⟨b,hb⟩ := h
      have aux (z) (hz : z = f j (b-1) ∨ z = f j (b+1)) : z ∈ Set.range (f j) :=
        hz.elim (fun q ↦ ⟨_,q.symm⟩) (fun q ↦ ⟨_,q.symm⟩)
      exact (step i j a b hb.symm).imp (aux _) (aux _)
    have fixed := alignment_aux_constant (fun a ↦ f i a ∈ Set.range (f j)) (fun a ↦
      propext ⟨fun h ↦ by simpa using (both (a+1) h).2, fun h ↦ (both a h).1⟩)
    rintro _ ⟨a,rfl⟩
    rw [fixed a, ← fixed x]
    exact ⟨y,e.symm⟩
  let C := Setoid.ker (fun i ↦ Set.range (f i))
  let r (i : Fin K) := (Quotient.mk C i).out
  have eq (i : Fin K) : Set.range (f (r i)) = Set.range (f i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk C i))
  have lift (i : Fin K) (a : ℤ) : ∃ b, f (r i) b = f i a := by
    change f i a ∈ Set.range (f (r i))
    rw [eq]
    exact ⟨a,rfl⟩
  choose g hg using lift
  have same (i j : Fin K) (a b : ℤ) :
      f i a = f j b ↔ C.r i j ∧ g i a = g j b := by
    constructor
    · intro h
      have rel : C.r i j := Set.Subset.antisymm (cover i j a b h) (cover j i b a h.symm)
      have re : r i = r j := congrArg Quotient.out (Quotient.sound rel)
      refine ⟨rel, inj (r i) ?_⟩
      rw [hg, re, hg, h]
    · rintro ⟨rel,h⟩
      have re : r i = r j := congrArg Quotient.out (Quotient.sound rel)
      rw [← hg i a, ← hg j b, re, h]
  have unit (i : Fin K) (x : ℤ) : g i (x+1) = g i x - 1 ∨ g i (x+1) = g i x + 1 := by
    have q := (step i (r i) x (g i x) (hg i x).symm).1
    rw [← hg i (x+1)] at q
    exact q.imp (fun e ↦ inj (r i) e) (fun e ↦ inj (r i) e)
  refine ⟨C, fun i a ↦ 2*g i a, fun i b ↦ g i b + g i (b+1), ?_, ?_⟩
  · intro i
    exact alignment_aux_index _ (fun a b h ↦ inj i ((same i i a b).mpr ⟨C.refl _, h⟩)) (unit i)
  · intro i j _ a b
    rw [show P.jump ((L i).site a) ((L j).tie b) = f i a (j,b) from rfl,
      hit, same, same, abs_eq_max_neg]
    have := unit j b
    by_cases c : C.r i j <;> simp only [c, true_and, false_and, or_self]
    omega

end GroupOptimization.DeltaModularIP
end
