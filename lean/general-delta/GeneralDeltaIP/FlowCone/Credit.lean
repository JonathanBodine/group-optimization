import GeneralDeltaIP.FlowCone.Joint

/-! # One shared integer price for each possible second crossing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

def Shape (f : I → Dart V) (S : Finset V) (e i : I) (x : I → ℤ) :=
  x e = 1 ∧ ∀ j ∈ light f S e, x j = if j = i then 1 else 0

theorem least (P : (I → ℤ) → Prop) (h : ∃ u, bits u ∧ P u) (c : I → ℤ) :
    ∃ u, bits u ∧ P u ∧ ∀ v, bits v → P v → c ⬝ᵥ u ≤ c ⬝ᵥ v := by
  let A := univ.image (fun U : Finset I ↦ fun i ↦ if i ∈ U then (1:ℤ) else 0)
  have mem (v : I → ℤ) : v ∈ A ↔ bits v := by
    constructor
    · intro hv
      obtain ⟨U,_,rfl⟩ := mem_image.mp hv
      intro i
      by_cases hi : i ∈ U <;> simp [hi]
    intro b
    refine mem_image.mpr ⟨univ.filter (fun i ↦ v i = 1),mem_univ _,?_⟩
    funext i
    rcases b i with h|h <;> simp [h]
  obtain ⟨u,b,a⟩ := h
  obtain ⟨x,hx,lo⟩ := (A.filter P).exists_min_image (fun v ↦ c ⬝ᵥ v)
    ⟨u,mem_filter.mpr ⟨(mem u).mpr b,a⟩⟩
  exact ⟨x,(mem x).mp (mem_filter.mp hx).1,(mem_filter.mp hx).2,fun v bv pv ↦
    lo v (mem_filter.mpr ⟨(mem v).mpr bv,pv⟩)⟩

theorem credit (P Q : (I → ℤ) → Prop) (a b : I → ℤ)
    (h : ∀ x y, bits x → P x → bits y → Q y → 0 ≤ a ⬝ᵥ x + b ⬝ᵥ y) :
    ∃ t : ℤ, (∀ x, bits x → P x → t ≤ a ⬝ᵥ x) ∧ (∀ y, bits y → Q y → -t ≤ b ⬝ᵥ y) := by
  by_cases f : ∃ x, bits x ∧ P x
  · obtain ⟨x,bx,px,lo⟩ := least P f a
    exact ⟨_,lo,fun y by' qy ↦ by have := h x y bx px by' qy; omega⟩
  have none (x) (hx : bits x) (p : P x) : False := f ⟨_,hx,p⟩
  by_cases g : ∃ y, bits y ∧ Q y
  · obtain ⟨y,_,_,lo⟩ := least Q g b
    exact ⟨-(b ⬝ᵥ y),fun x hx p ↦ (none x hx p).elim,by simpa⟩
  exact ⟨0,fun x hx p ↦ (none x hx p).elim,fun y hy q ↦ (g ⟨_,hy,q⟩).elim⟩

variable [Fintype V]

theorem light_compl (f : I → Dart V) (S : Finset V) (e : I) :
    light f Sᶜ e = light f S e := by simp [light,crosses_compl]

theorem credits (loc : localPrice f z c) (S : Finset V) (e : I) :
    ∃ t : I → ℤ, (∀ i x, Part f S e z x → Shape f S e i x → t i ≤ owner f S c ⬝ᵥ x) ∧
      (∀ i y, Part f Sᶜ e z y → Shape f Sᶜ e i y → -(t i) ≤ (c-owner f S c) ⬝ᵥ y) := by
  have h (i) := credit (fun x ↦ Part f S e z x ∧ Shape f S e i x)
    (fun y ↦ Part f Sᶜ e z y ∧ Shape f Sᶜ e i y) (owner f S c) (c-owner f S c)
  have go (i) : ∃ t : ℤ, (∀ x, Part f S e z x → Shape f S e i x → t ≤ owner f S c ⬝ᵥ x) ∧
      (∀ y, Part f Sᶜ e z y → Shape f Sᶜ e i y → -t ≤ (c-owner f S c) ⬝ᵥ y) := by
    obtain ⟨t,l,r⟩ := h i (by
      rintro x y _ ⟨hx,ex,px⟩ _ ⟨hy,ey,py⟩
      rw [light_compl] at py
      refine joint_nonneg hx hy ?_ loc
      intro j hj
      by_cases a : j = e
      · rw [a,ex,ey]
      have hj' : j ∈ light f S e := by simp [light,a,hj]
      rw [px j hj',py j hj'])
    exact ⟨t,fun x hx p ↦ l x hx.bit ⟨hx,p⟩,fun y hy p ↦ r y hy.bit ⟨hy,p⟩⟩
  choose t l r using go
  exact ⟨t,l,r⟩

def pay (f : I → Dart V) (S : Finset V) (e : I) (t : I → ℤ) :=
  fun i ↦ if i ∈ light f S e then t i else 0

theorem pay_compl (f : I → Dart V) (S : Finset V) (e : I) (t : I → ℤ) :
    pay f Sᶜ e (-t) = -pay f S e t := by
  funext i
  by_cases h : i ∈ light f S e <;> simp [pay,light_compl,h]

omit [Fintype V] in
theorem pay_cost (f : I → Dart V) (S : Finset V) (e : I) (t x : I → ℤ) :
    pay f S e t ⬝ᵥ x = ∑ i ∈ light f S e, t i * x i := by
  simp [pay,dotProduct,ite_mul]

omit [Fintype V] in
theorem shifted {t : I → ℤ} (hit : crosses S (f e))
    (left : ∀ i x, Part f S e z x → Shape f S e i x → t i ≤ c ⬝ᵥ x)
    (nil : ∀ x, Part f S e z x → (∀ i, crosses S (f i) → x i = 0) → 0 ≤ c ⬝ᵥ x)
    (hx : Part f S e z x) : 0 ≤ (c - pay f S e t) ⬝ᵥ x := by
  rw [sub_dotProduct,pay_cost,sub_nonneg]
  rcases hx.pattern hit with h|⟨i,hi,u,b⟩
  · rw [sum_eq_zero (fun j hj ↦ by rw [h j (mem_filter.mp hj).2,mul_zero])]
    exact nil x hx h
  rw [sum_eq_single_of_mem i hi (fun j hj ne ↦ by rw [b j hj,ite_eq_right ne,mul_zero]),
    b i hi,ite_eq_left rfl,mul_one]
  exact left i x hx ⟨u,b⟩

end GroupOptimization.GeneralDeltaIP.Flow.Cone
