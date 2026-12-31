import GeneralDeltaIP.Glue.Markers

/-! # Linear forms on the binary markers

A form that kills the private words depends only on the markers. For an
edge or a triangle, each nonzero such form reads a single coordinate.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary.Port

variable {ι κ μ : Type} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V : Submodule (ZMod 2) (κ → ZMod 2)}

/-- Every nonzero functional on the marker image is a coordinate reading. -/
def Reads (P : Submodule (ZMod 2) (ι → ZMod 2)) (a : μ → ι) : Prop :=
  ∀ g : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    (∀ x ∈ P, (∀ j, x (a j) = 0) → g x = 0) →
    (∀ x ∈ P, g x = 0) ∨ ∃ j, ∀ x ∈ P, g x = x (a j)

/-- Every word on the current space has a matching word in the added piece. -/
def Lifts (P : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))
    (a : μ → ι) (b : μ → κ) : Prop :=
  ∀ y ∈ V, ∃ x ∈ P, ∀ j, x (a j) = y (b j)

private theorem bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem reads_edge {i : ι} (hi : Nonloop P i) : Reads P (fun _ : Unit ↦ i) := by
  intro g hg
  obtain ⟨u,hu,he⟩ := hi 1
  have h (x) (hx : x ∈ P) : g x = x i * g u := by
    have hz := hg (x - x i • u) (P.sub_mem hx (P.smul_mem _ hu)) (by simp [he])
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz
  rcases bit (g u) with hz | ho
  · exact Or.inl (fun x hx ↦ by simpa [hz] using h x hx)
  · exact Or.inr ⟨(),fun x hx ↦ by simpa [ho] using h x hx⟩

theorem reads_triangle {a : Fin 3 → ι} (ha : Triangle P a) : Reads P a := by
  intro g hg
  obtain ⟨u,hu,hu₀,hu₁,_⟩ := (ha.2 1 0 1).mpr (by simp)
  obtain ⟨v,hv,hv₀,hv₁,_⟩ := (ha.2 0 1 1).mpr (by simp)
  have h (x) (hx : x ∈ P) : g x = x (a 0) * g u + x (a 1) * g v := by
    let w := x - (x (a 0) • u + x (a 1) • v)
    have hw : w ∈ P := P.sub_mem hx (P.add_mem (P.smul_mem _ hu) (P.smul_mem _ hv))
    have h₀ : w (a 0) = 0 := by simp [w,hu₀,hv₀]
    have h₁ : w (a 1) = 0 := by simp [w,hu₁,hv₁]
    have h₂ : w (a 2) = 0 := by rw [ha.relation hw,h₀,h₁,add_zero]
    have hz := hg w hw (by intro j; fin_cases j <;> assumption)
    simpa only [w,map_sub,map_add,map_smul,smul_eq_mul,sub_eq_zero] using hz
  rcases bit (g u) with x₀ | x₁ <;> rcases bit (g v) with y₀ | y₁
  · exact Or.inl (fun x hx ↦ by simpa [x₀,y₀] using h x hx)
  · exact Or.inr ⟨1,fun x hx ↦ by simpa [x₀,y₁] using h x hx⟩
  · exact Or.inr ⟨0,fun x hx ↦ by simpa [x₁,y₀] using h x hx⟩
  · exact Or.inr ⟨2,fun x hx ↦ by simpa [x₁,y₁,ha.relation hx] using h x hx⟩

theorem lifts_edge {i : ι} (hi : Nonloop P i) (j : κ) :
    Lifts P V (fun _ : Unit ↦ i) (fun _ ↦ j) := by
  intro y _
  obtain ⟨x,hx,h⟩ := hi (y j)
  exact ⟨x,hx,fun _ ↦ h⟩

theorem lifts_triangle {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle P a)
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) : Lifts P V a b := by
  intro y hy
  obtain ⟨x,hx,h₀,h₁,h₂⟩ := (ha.2 _ _ _).mpr (hb y hy)
  exact ⟨x,hx,by intro j; fin_cases j <;> assumption⟩

end GroupOptimization.GeneralDeltaIP.Binary.Port
