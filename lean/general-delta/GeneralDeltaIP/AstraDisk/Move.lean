import GeneralDeltaChallenges.AstraDiskContract

/-! # Moving one owned vertex while keeping all specified choices (D.6) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Subdivision Tracks Function
open scoped Classical

variable {K E I H V W : Type} [Field K]
  {a z : E → V} {l r : I → W} {q : V → Option W} {D : E → ℕ}
  {c : (e : E) → Fin (D e + 1)}


theorem moveOwned : MoveOwned := by
  intro E V W a z D σ Q g hg hn hs ho v c hv
  rcases v with v | ⟨e,j⟩
  · change v = σ at hv
    subst v
    let d : (e : E) → Fin (D e + 1) := fun e ↦
      if a e = σ then 0 else if z e = σ then Fin.last _ else c e
    have cov (u : V) : Q true u ≠ none ↔ Q false u ≠ none := by
      by_cases hu : u = σ
      · simp [hu,hg]
      · rw [hs _ hu]
    refine ⟨true,false,d,d,g false,hn.symm,?_,?_,?_,?_⟩
    · simp [assign,Covered,pull,hg]
    · simp [assign,Covered,pull,hg]
    · rintro (u|⟨e,j⟩) hu
      · have he : u ≠ σ := by rintro rfl; contradiction
        simp [assign,Covered,pull,hs _ he]
      · have hp : pull a z D d (.inr ⟨e,j⟩) ≠ σ := by
          by_cases ha : a e = σ
          · simpa [pull,d,ha] using (ho e ha).1
          by_cases hz : z e = σ
          · simp [pull,d,ha,hz,j.isLt]
          · simp only [pull,Sum.elim_inr]; split <;> assumption
        have hc : Covered a z D (Q true) (.inr ⟨e,j⟩) ↔ Covered a z D (Q false) (.inr ⟨e,j⟩) :=
          and_congr (cov (a e)) (cov (z e))
        simp only [assign,hc,hs _ hp]
    · intro e ha hz
      simp [d,ha,hz]
  · change a e = σ at hv
    obtain ⟨hσ,hk⟩ := ho e hv
    obtain ⟨k,hk'⟩ := Option.ne_none_iff_exists'.mp hk
    have hq (b : Bool) : Q b (z e) = some k := by
      cases b
      · rw [← hs _ hσ]; exact hk'
      · exact hk'
    obtain ⟨b,hb⟩ : ∃ b, k ≠ g b := by
      by_cases h : k = g true
      · exact ⟨false,h ▸ hn⟩
      · exact ⟨true,h⟩
    let d := update c e j.succ
    let d' := update c e j.castSucc
    have hc : Covered a z D (Q b) (.inr ⟨e,j⟩) := by simp [Covered,hv,hg,hq]
    refine ⟨b,b,d,d',k,hb,?_,?_,?_,?_⟩
    · simp [assign,hc,pull,d,hv,hg]
    · simp [assign,hc,pull,d',hq]
    · rintro (x|⟨f,i⟩) hx
      · rfl
      by_cases hf : f = e
      · subst f
        have hi : i ≠ j := by rintro rfl; contradiction
        have ht : i ≤ j ↔ i < j := by omega
        simp [assign,pull,d,d',ht]
      · simp [assign,pull,d,d',hf]
    · intro f ha _
      have hf : f ≠ e := fun h ↦ ha (h.symm ▸ hv)
      simp [d,d',hf]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
