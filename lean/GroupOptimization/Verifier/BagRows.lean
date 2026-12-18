import GroupOptimization.Verifier.Local
import GroupOptimization.Verifier.SparseRows

/-!
# Equations for a signed display

Global slot names denote shared primal variables. A vertex potential
is identified by a bag ID and a vertex name. Conservation is checked
only at endpoints actually appearing, and repeated vertices may
supply repeated equations. No vertex count is used as a loop bound.
-/

namespace GroupOptimization.Verifier

open StarRefinement Polyhedra Matrix

def label (i : ℕ) : Symbol := (false,i,0)

def vertex (b i : ℕ) : Symbol := (true,b,i)

def primal (w : Assignment) (i : ℕ) := w (label i)

def realize (x : Vector) (p : ℕ → Vector) (s : Symbol) :=
  if s.1 then p s.2.1 s.2.2 else x s.2.1

theorem primal_realize (x : Vector) (p : ℕ → Vector) : primal (realize x p) = x := rfl

variable {e v r : ℕ}

def weighted (a : Fin e → ℕ) (s : Fin e → Bool) (c : Vec ℤ e) : Row :=
  (List.ofFn fun i ↦ (label (a i), signed (s i) (c i)), 0)

def cutRow (b : ℕ) (a : Fin e → ℕ) (s : Fin e → Bool) (H : Graph v e) (i : Fin e) : Row :=
  ([(label (a i), signed (s i) 1), (vertex b (H.tail i).val,1),
    (vertex b (H.head i).val,-1)], 0)

def displayRows (b : ℕ) (a : Fin e → ℕ) (s : Fin e → Bool) : Display e → Rows
  | .graphic _ G =>
    List.ofFn (fun i ↦ weighted a s (G.incidence (G.tail i))) ++
      List.ofFn (fun i ↦ weighted a s (G.incidence (G.head i)))
  | .cographic _ H => List.ofFn (cutRow b a s H)
  | .matrix _ A => List.ofFn (fun i ↦ weighted a s (A i))

def bagRows (b : Bag) := displayRows b.id b.label b.neg b.rep

def treeRows (T : SumTree) := T.bags.flatMap bagRows

variable {q : ℕ} {w : Assignment} {x : Vector} {b : Bag}

theorem holds_append {R S : Rows} :
    Holds q w (R ++ S) ↔ Holds q w R ∧ Holds q w S := by simp [Holds,or_imp,forall_and]

theorem holds_ofFn (f : Fin r → Row) :
    Holds q w (List.ofFn f) ↔ ∀ i, value w (f i).1 = (q : ℤ) * (f i).2 := by
  simp [Holds, List.mem_ofFn]

theorem weighted_value (w : Assignment) (a : Fin e → ℕ) (s : Fin e → Bool) (c : Vec ℤ e) :
    value w (weighted a s c).1 = c ⬝ᵥ (fun i ↦ signed (s i) (primal w (a i))) := by
  rw [value, weighted, List.map_ofFn, List.sum_ofFn, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> simp [signed, primal, hs]

theorem cut_value (w : Assignment) (b : ℕ) (a : Fin e → ℕ) (s : Fin e → Bool)
    (H : Graph v e) (i : Fin e) :
    value w (cutRow b a s H i).1 = 0 ↔
    signed (s i) (primal w (a i)) =
      w (vertex b (H.head i).val) - w (vertex b (H.tail i).val) := by
  cases h : s i <;> simp [value, cutRow, h, signed, primal] <;> omega

theorem tail_head (G : Graph v e) (y : Vec ℤ e) :
    ((∀ i, G.incidence (G.tail i) ⬝ᵥ y = 0) ∧
      (∀ i, G.incidence (G.head i) ⬝ᵥ y = 0)) ↔ G.incidence *ᵥ y = 0 := by
  constructor
  · rintro ⟨ht,hh⟩
    ext k
    by_cases ha : ∃ i, G.tail i = k
    · obtain ⟨i,rfl⟩ := ha
      exact ht i
    by_cases hb : ∃ i, G.head i = k
    · obtain ⟨i,rfl⟩ := hb
      exact hh i
    push Not at ha hb
    simp [Digraph.incidence, mulVec, dotProduct, ha, hb]
  intro h
  exact ⟨fun i ↦ congrFun h (G.tail i), fun i ↦ congrFun h (G.head i)⟩

theorem bag_implies (h : Holds q w (bagRows b)) : Local b.rep (coords b (primal w)) := by
  rcases b with ⟨id,e,d,a,s⟩
  simp only [bagRows] at h
  cases d with
  | graphic _ G =>
    simp only [displayRows, holds_append, holds_ofFn, weighted_value] at h
    exact (tail_head G (fun i ↦ signed (s i) (primal w (a i)))).mp
      ⟨fun i ↦ (h.1 i).trans (mul_zero _),fun i ↦ (h.2 i).trans (mul_zero _)⟩
  | cographic _ H =>
    simp only [displayRows, holds_ofFn] at h
    refine ⟨fun j ↦ w (vertex id j.val), fun i ↦ (cut_value w id a s H i).mp ?_⟩
    exact (h i).trans (mul_zero _)
  | matrix _ A =>
    simp only [displayRows, holds_ofFn, weighted_value] at h
    exact funext fun i ↦ (h i).trans (mul_zero _)

theorem local_to_rows (q : ℕ) (h : Local b.rep (coords b x)) :
    ∃ p : Vector, ∀ z, z b.id = p → Holds q (realize x z) (bagRows b) := by
  rcases b with ⟨id,e,d,a,s⟩
  cases d with
  | graphic _ G =>
    obtain ⟨ht,hh⟩ := (tail_head _ _).mpr h
    refine ⟨0,fun z _ ↦ ?_⟩
    rw [bagRows, displayRows, holds_append, holds_ofFn, holds_ofFn]
    simp only [weighted_value, primal_realize]
    exact ⟨fun i ↦ (ht i).trans (mul_zero _).symm, fun i ↦ (hh i).trans (mul_zero _).symm⟩
  | cographic v H =>
    obtain ⟨p,hp⟩ := h
    let f : Vector := Function.extend Fin.val p 0
    have hf (i : Fin v) : f i.val = p i := Fin.val_injective.extend_apply ..
    refine ⟨f, fun z hz ↦ ?_⟩
    rw [bagRows, displayRows, holds_ofFn]
    intro i
    refine ((cut_value _ _ _ _ _ _).mpr ?_).trans (mul_zero _).symm
    change signed (s i) (x (a i)) = z id (H.head i).val - z id (H.tail i).val
    change z id = f at hz
    rw [hz, hf, hf]
    exact hp i
  | matrix _ A =>
    refine ⟨0,fun z _ ↦ ?_⟩
    rw [bagRows, displayRows, holds_ofFn]
    simp only [weighted_value, primal_realize]
    exact fun i ↦ (congrFun h i).trans (mul_zero _).symm

variable {T : SumTree}

theorem holds_tree : Holds q w (treeRows T) ↔ ∀ b ∈ T.bags, Holds q w (bagRows b) := by
  constructor
  · exact fun h b hb r hr ↦ h r (List.mem_flatMap.mpr ⟨b,hb,hr⟩)
  intro h r hr
  obtain ⟨b,hb,hu⟩ := List.mem_flatMap.mp hr
  exact h b hb r hu

theorem ker_of_rows (h : Holds q w (treeRows T)) : Ker T (primal w) :=
  fun _ hb ↦ bag_implies ((holds_tree.mp h) _ hb)

theorem rows_of_ker (h : (T.bags.map Bag.id).Nodup) (q : ℕ) (hx : Ker T x) :
    ∃ w, primal w = x ∧ Holds q w (treeRows T) := by
  let f : {b // b ∈ T.bags} → ℕ := fun b ↦ b.val.id
  have hf : Function.Injective f := fun b c he ↦
    Subtype.ext (List.inj_on_of_nodup_map h b.property c.property he)
  choose p hp using fun b : {b // b ∈ T.bags} ↦ local_to_rows q (hx b.val b.property)
  let z := Function.extend f p 0
  refine ⟨realize x z, rfl, holds_tree.mpr (fun b hb ↦ hp ⟨b,hb⟩ z ?_)⟩
  exact hf.extend_apply ..

end GroupOptimization.Verifier
