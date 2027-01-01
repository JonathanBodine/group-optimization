import GeneralDeltaIP.AstraPacking.Companions

/-! # Every strip between safe boundaries admits the two pin tests -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def band (h : V → ℝ) (a b : ℝ) := cap h a \ cap h b

variable {a b : ℝ} {U : Finset V}

@[simp] theorem band_mem {x : V} : x ∈ band h a b ↔ a < h x ∧ h x ≤ b := by
  simp [band]

def trim (B : Finset V) (U : Finset V) := univ.filter (fun x : B ↦ x.val ∈ U)

@[simp] theorem trim_mem {B : Finset V} {x : B} : x ∈ trim B U ↔ x.val ∈ U := by simp [trim]

theorem trim_up {B : Finset V} (up : Up U) : Up (trim B U) := by
  intro x hx y hy
  exact trim_mem.mpr (up _ (trim_mem.mp hx) _ hy)

omit [Fintype G] in
theorem split (le : a ≤ b) (U : Finset V) (f : V → G) :
    value f (U ∩ cap h a) =
      value f (U ∩ cap h b) + value (fun x : band h a b ↦ f x) (trim _ U) := by
  let B := band h a b
  let E := (trim B U).image (fun x : B ↦ x.val)
  have mem (x : V) : x ∈ E ↔ x ∈ U ∧ a < h x ∧ h x ≤ b := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact ⟨trim_mem.mp hy,band_mem.mp y.property⟩
    · rintro ⟨hu,hx⟩
      exact mem_image.mpr ⟨⟨x,band_mem.mpr hx⟩, trim_mem.mpr hu,rfl⟩
  have eq : U ∩ cap h a = (U ∩ cap h b) ∪ E := by
    ext x
    simp only [mem_inter,mem_cap,mem_union,mem]
    grind
  have dj : Disjoint (U ∩ cap h b) E := by
    rw [disjoint_left]
    intro x hx he
    exact (mem x |>.mp he).2.2.not_gt (mem_cap.mp (mem_inter.mp hx).2)
  unfold value
  rw [eq,sum_union dj,sum_image (fun _ _ _ _ he ↦ Subtype.ext he)]

def join (h : V → ℝ) (a b : ℝ) (Y : Finset (band h a b)) : Finset V :=
  cap h b ∪ Y.image (fun x ↦ x.val)

omit [Fintype G] in
theorem joins (mono : Monotone h) (le : a ≤ b)
    {Y : Finset (band h a b)} (up : Up Y) :
    Clip h a b (join h a b Y) ∧
      value f (join h a b Y) = value f (cap h b) + value (fun x : band h a b ↦ f x) Y := by
  have dj : Disjoint (cap h b) (Y.image (fun x ↦ x.val)) := by
    rw [disjoint_left]
    rintro _ hx he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact (band_mem.mp x.property).2.not_gt (mem_cap.mp hx)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hxy
    rcases mem_union.mp hx with top|inY
    · exact mem_union_left _ (mem_cap.mpr ((mem_cap.mp top).trans_le (mono hxy)))
    obtain ⟨u,hu,rfl⟩ := mem_image.mp inY
    by_cases above : b < h y
    · exact mem_union_left _ (mem_cap.mpr above)
    have hy : y ∈ band h a b :=
      band_mem.mpr ⟨(band_mem.mp u.property).1.trans_le (mono hxy),le_of_not_gt above⟩
    exact mem_union_right _ (mem_image.mpr ⟨⟨y,hy⟩,up u hu _ hxy,rfl⟩)
  · intro x hx
    rcases mem_union.mp hx with top|inY
    · exact le.trans (mem_cap.mp top).le
    obtain ⟨u,_,rfl⟩ := mem_image.mp inY
    exact (band_mem.mp u.property).1.le
  · exact fun x hx ↦ le_of_not_gt fun gt ↦ hx (mem_union_left _ (mem_cap.mpr gt))
  · unfold value join
    rw [sum_union dj,sum_image (fun _ _ _ _ he ↦ Subtype.ext he)]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
