import GroupOptimization.Verifier.Shape

/-!
# Normalizing the parity on every overlap

Among lifts of a fixed projected vector choose one with the fewest
odd virtual keys. Toggling the common line of a triangle then forces
at most one odd key on each link.
-/

namespace GroupOptimization.Verifier

open StarRefinement

variable {T : SumTree} {n : ℕ} {x : Vector}

def oddKeys (T : SumTree) (x : Vector) :=
  (T.links.flatMap Link.keys).toFinset.filter fun a ↦ x a % 2 = 1

theorem odd_mem {l : Link} (hl : l ∈ T.links) {a : ℕ} (ha : a ∈ l.keys)
    (ho : x a % 2 = 1) : a ∈ oddKeys T x :=
  Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨l, hl, ha⟩), ho⟩

private theorem third {ks : List ℕ} {a b : ℕ} (ha : a ∈ ks) (hb : b ∈ ks)
    (hne : a ≠ b) (hk : ks.length ≤ 3) :
    2 ≤ ks.length ∧ ∃ c, ∀ d ∈ ks, d = a ∨ d = b ∨ d = c := by
  have hp : {a,b} ⊆ ks.toFinset := by simp [Finset.insert_subset_iff, ha, hb]
  have hh : ks.toFinset.card ≤ ks.length := List.toFinset_card_le _
  have he : ({a,b} : Finset ℕ).card = 2 := by simp [hne]
  have hn := Finset.card_le_card hp
  refine ⟨by omega, ?_⟩
  let s := ks.toFinset \ {a,b}
  have hs : s.card ≤ 1 := by
    unfold s
    rw [Finset.card_sdiff_of_subset hp]
    omega
  by_cases h : s.Nonempty
  · obtain ⟨c,hc⟩ := h
    refine ⟨c,fun d hd ↦ ?_⟩
    by_cases hd' : d ∈ ({a,b} : Finset ℕ)
    · exact Or.imp_right Or.inl (by simpa using hd')
    exact .inr (.inr (Finset.card_le_one.mp hs d
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hd, hd'⟩) c hc))
  refine ⟨a,fun d hd ↦ ?_⟩
  have hd' : d ∈ ({a,b} : Finset ℕ) :=
    Classical.byContradiction fun h' ↦ h ⟨d, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hd,h'⟩⟩
  exact Or.imp_right Or.inl (by simpa using hd')

private theorem fewer {l : Link} {w : Vector} {a b c : ℕ}
    (ha : a ∈ oddKeys T x) (hb : b ∈ oddKeys T x) (hne : a ≠ b)
    (hc : ∀ d ∈ l.keys, d = a ∨ d = b ∨ d = c)
    (hwa : w a % 2 = 1) (hwb : w b % 2 = 1) (hw : ∀ d ∉ l.keys, w d = 0) :
    (oddKeys T (x+w)).card < (oddKeys T x).card := by
  let s := ((oddKeys T x).erase a).erase b
  have hs : oddKeys T (x+w) ⊆ insert c s := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hd
    rw [Pi.add_apply] at h₂
    have hd₁ : d ≠ a := by
      rintro rfl
      have := (Finset.mem_filter.mp ha).2
      omega
    have hd₂ : d ≠ b := by
      rintro rfl
      have := (Finset.mem_filter.mp hb).2
      omega
    by_cases hm : d ∈ l.keys
    · exact Finset.mem_insert.mpr (.inl (((hc d hm).resolve_left hd₁).resolve_left hd₂))
    rw [hw d hm, add_zero] at h₂
    exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨hd₂,
      Finset.mem_erase.mpr ⟨hd₁,Finset.mem_filter.mpr ⟨h₁,h₂⟩⟩⟩))
  have hh := (Finset.card_le_card hs).trans (Finset.card_insert_le c s)
  have hm := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
  have h' : 0 < ((oddKeys T x).erase a).card := Finset.card_pos.mpr ⟨b, hm⟩
  unfold s at hh
  rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem ha] at hh
  rw [Finset.card_erase_of_mem ha] at h'
  omega

theorem Shape.normalize (h : Shape T n) (hx : Ker T x) :
    ∃ y, Ker T y ∧ (∀ a, a < n → y a = x a) ∧ Sparse T y := by
  classical
  let P (k : ℕ) := ∃ y, Ker T y ∧ (∀ a, a < n → y a = x a) ∧ (oddKeys T y).card = k
  have hex : ∃ k, P k := ⟨_, x, hx, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨y,hy,he,hk⟩ := Nat.find_spec hex
  refine ⟨y, hy, he, ?_⟩
  intro l hl a ha b hb ho h'
  by_contra hne
  obtain ⟨hs,c,hc⟩ := third ha hb hne (h.length _ hl)
  obtain ⟨w,hw,hd,hz⟩ := h.toggle _ hl hs
  have hless := fewer (odd_mem hl ha ho) (odd_mem hl hb h') hne hc (hd _ ha) (hd _ hb) hz
  rw [hk] at hless
  refine Nat.find_min hex hless ⟨y+w, hy.add hw, fun i hi ↦ ?_, rfl⟩
  rw [Pi.add_apply, hz i (fun t ↦ hi.not_ge (h.fresh _ hl _ t)), add_zero, he i hi]

end GroupOptimization.Verifier
