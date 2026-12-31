import GeneralDeltaChallenges.Subdivision
import GeneralDeltaIP.Cap.Duality

/-! # Subdividing rows replicates the transposed kernel

Each link column equates consecutive coordinates of one fiber. Once
they agree, both endpoint contributions in each original column add
up to the original entry, even for a singleton fiber.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open Finset Matrix Replication
open scoped Classical

variable {N n m : ℕ} {π : Fin N → Fin n} {e f : Fin N}

theorem exists_next (h : ¬ last π e) : ∃ f, next π e f := by
  unfold last at h
  push Not at h
  let S := univ.filter fun g ↦ π g = π e ∧ e < g
  have ne : S.Nonempty := h.imp fun _ hg ↦ mem_filter.mpr ⟨mem_univ _,hg⟩
  have ok := (mem_filter.mp (min'_mem S ne)).2
  exact ⟨S.min' ne,ok.1.symm,ok.2,fun g hg lt ↦
    min'_le S g (mem_filter.mpr ⟨mem_univ _,hg,lt⟩)⟩

theorem exists_first (surj : Function.Surjective π) (i : Fin n) :
    ∃ e, π e = i ∧ first π e := by
  let S := univ.filter fun e ↦ π e = i
  have ne : S.Nonempty := (surj i).imp fun _ he ↦ mem_filter.mpr ⟨mem_univ _,he⟩
  have hi := (mem_filter.mp (min'_mem S ne)).2
  exact ⟨S.min' ne,hi,fun f hf ↦ min'_le S f (mem_filter.mpr ⟨mem_univ _,hf.trans hi⟩)⟩

private theorem terminal (surj : Function.Surjective π) (i : Fin n) :
    ∃ e, π e = i ∧ last π e := by
  let S := univ.filter fun e ↦ π e = i
  have ne : S.Nonempty := (surj i).imp fun _ he ↦ mem_filter.mpr ⟨mem_univ _,he⟩
  have hi := (mem_filter.mp (max'_mem S ne)).2
  exact ⟨S.max' ne,hi,fun f hf ↦ le_max' S f (mem_filter.mpr ⟨mem_univ _,hf.trans hi⟩)⟩

private theorem pair (i : Fin (bridges π).card) (h : next π (slot π i) f) (g : Fin N) :
    link π g i = (if g = slot π i then 1 else 0) - (if g = f then 1 else 0) := by
  have test : next π (slot π i) g ↔ g = f := by
    refine ⟨fun t ↦ le_antisymm (t.2.2 _ h.1.symm h.2.1) (h.2.2 _ t.1.symm t.2.1),?_⟩
    rintro rfl
    exact h
  by_cases he : g = slot π i
  · subst g
    simp [link,h.2.1.ne]
  simp only [link,ite_eq_right he,test]
  split <;> simp

theorem link_sum (π : Fin N → Fin n) (i : Fin n) (j : Fin (bridges π).card) :
    ∑ e ∈ univ.filter (fun e ↦ π e = i), link π e j = 0 := by
  have notLast : ¬ last π (slot π j) :=
    (mem_filter.mp ((bridges π).orderEmbOfFin_mem rfl j)).2
  obtain ⟨f,hf⟩ := exists_next notLast
  simp only [pair j hf, sum_sub_distrib]
  simp [hf.1]

theorem base_sum (surj : Function.Surjective π)
    (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e ↦ π e = i), base π A e j = A i j := by
  obtain ⟨a,ha,lo⟩ := exists_first surj i
  obtain ⟨b,hb,hi⟩ := terminal surj i
  simp only [base,sum_add_distrib]
  rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_univ _,ha⟩),
    sum_eq_single_of_mem b (mem_filter.mpr ⟨mem_univ _,hb⟩)]
  · rw [ite_eq_left lo,ite_eq_left hi,ha,hb]
    ring
  · intro g hg ne
    have eq := (mem_filter.mp hg).2.trans hb.symm
    exact ite_eq_right fun t ↦ ne (le_antisymm (hi g eq) (t b eq.symm))
  intro g hg ne
  have eq := (mem_filter.mp hg).2.trans ha.symm
  exact ite_eq_right fun t ↦ ne (le_antisymm (t a eq.symm) (lo g eq))

private theorem propagate {e f : Fin N} {x : Fin N → ℚ}
    (h : ∀ i, ∑ g, (link π g i : ℚ) * x g = 0)
    (same : π e = π f) (le : e ≤ f) : x e = x f := by
  rcases le.eq_or_lt with rfl | lt
  · rfl
  have notLast : ¬ last π e := fun t ↦ lt.not_ge (t f same.symm)
  obtain ⟨g,hg⟩ := exists_next notLast
  have mem : e ∈ Set.range (slot π) := by
    change e ∈ Set.range ((bridges π).orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact mem_filter.mpr ⟨mem_univ _,notLast⟩
  obtain ⟨i,rfl⟩ := mem
  have step := h i
  simp [pair i hg,sub_mul,ite_mul,sum_sub_distrib] at step
  exact (sub_eq_zero.mp step).trans
    (propagate h (hg.1.symm.trans same) (hg.2.2 _ same.symm lt))
termination_by f.val - e.val
decreasing_by
  have := hg.2.1
  omega

private theorem fiber_read (π : Fin N → Fin n) (v : Fin N → ℤ) (x : Fin n → ℚ) :
    ∑ e, (v e : ℚ) * read ℚ π x e =
      ∑ i, ((∑ e ∈ univ.filter (fun e ↦ π e = i), v e : ℤ) : ℚ) * x i := by
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_sum,sum_mul]
  exact sum_congr rfl fun e he ↦ by simp [Replication.read,(mem_filter.mp he).2]

private theorem columns (A : Matrix (Fin n) (Fin m) ℤ) (x : Fin n → ℚ) :
    x ∈ space A ↔ ∀ j, ∑ e, (A e j : ℚ) * x e = 0 := by
  rw [space,Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  rfl

private theorem expanded (A : Matrix (Fin n) (Fin m) ℤ) (x : Fin N → ℚ) :
    x ∈ space (expand π A) ↔
      (∀ j, ∑ e, (base π A e j : ℚ) * x e = 0) ∧
      (∀ i, ∑ e, (link π e i : ℚ) * x e = 0) := by
  rw [columns]
  constructor
  · intro h
    exact ⟨fun j ↦ by simpa [expand] using h (j.castAdd (bridges π).card),
      fun i ↦ by simpa [expand] using h (i.natAdd m)⟩
  rintro ⟨left,right⟩ k
  cases k using Fin.addCases with
  | left j => simpa [expand] using left j
  | right i => simpa [expand] using right i

private theorem read_iff (surj : Function.Surjective π) (A : Matrix (Fin n) (Fin m) ℤ)
    (y : Fin n → ℚ) : read ℚ π y ∈ space (expand π A) ↔ y ∈ space A := by
  rw [expanded,columns]
  simp [fiber_read,base_sum surj,link_sum]

theorem space_eq : Space := by
  intro N n m π A surj
  ext x
  constructor
  · intro hx
    have links := ((expanded A x).mp hx).2
    choose a ha lo using exists_first surj
    let y := fun i ↦ x (a i)
    have eq : read ℚ π y = x := funext fun e ↦
      propagate links (ha (π e)) (lo (π e) e (ha (π e)).symm)
    exact ⟨y,(read_iff surj A y).mp (eq.symm ▸ hx),eq⟩
  rintro ⟨y,hy,rfl⟩
  exact (read_iff surj A y).mpr hy

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path
