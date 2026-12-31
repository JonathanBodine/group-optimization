import GeneralDeltaChallenges.PanelSites
import GeneralDeltaIP.TerminalLayout.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

open Finset PortMinor
open private back_eq from GeneralDeltaIP.PortSolid.Results

theorem panelBijective (part : Shore.Partition S) :
    Function.Bijective (fun j : Σ i, Shore.Domain S i ↦ Shore.label S j.1 j.2) := by
  have h := Shore.columns S part
  constructor
  · exact fun _ _ eq ↦ Sum.inl.inj (h.1 (a₁ := Sum.inl _) (a₂ := Sum.inl _) eq)
  intro j
  obtain ⟨a|a,eq⟩ := h.2 j
  · exact ⟨a,eq⟩
  exact a.elim

namespace SiteProof

variable {e : Fin n ≃ Shore.Cells S}

private theorem chosen (he : ⇑e.symm = Shore.physical S) (i : Fin n) (j : Shore.Domain S i) :
    e (Shore.label S i j) = .inl ⟨i,j⟩ := by
  have eq := e.apply_symm_apply (.inl ⟨i,j⟩)
  rw [he] at eq
  exact eq

private theorem privateEntry (he : ⇑e.symm = Shore.physical S)
    {ρ : Fin f ≃ Rows p} (hρ : F.M = (privateMat (base D) Empty).submatrix ρ e)
    (v : Fin f → ℝ) (i : Fin n) (j : Shore.Domain S i) :
    ((realMatrix F.M)ᵀ *ᵥ v) (Shore.label S i j) =
      ((realMatrix (D i).T)ᵀ *ᵥ (fun k ↦ v (ρ.symm ⟨i,k⟩))) j := by
  simp only [mulVec,dotProduct,transpose_apply,realMatrix,map_apply,hρ,submatrix_apply,chosen he]
  rw [← Equiv.sum_comp ρ.symm,Fintype.sum_sigma,sum_eq_single i]
  · simp [privateMat,base]
  · intro l _ ne
    simp [privateMat,ne]
  simp

theorem privateImage (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (w : Fin n → ℤ) :
    (∃ v, (realMatrix F.M)ᵀ *ᵥ v = realGain w) ↔
      ∀ i, ∃ u, (realMatrix (D i).T)ᵀ *ᵥ u = realGain (w ∘ Shore.label S i) := by
  obtain ⟨ρ,hρ⟩ := hm.1
  constructor
  · rintro ⟨v,eq⟩ i
    exact ⟨fun k ↦ v (ρ.symm ⟨i,k⟩), funext fun j ↦
      (privateEntry he hρ v i j).symm.trans (congrFun eq _)⟩
  intro h
  choose u hu using h
  let v (j) := u (ρ j).1 (ρ j).2
  refine ⟨v,?_⟩
  funext j
  obtain ⟨⟨i,k⟩ | b,hb⟩ := e.symm.surjective j
  · rw [he] at hb
    change Shore.label S i k = j at hb
    subst j
    rw [privateEntry he hρ]
    have eq : (fun l ↦ v (ρ.symm ⟨i,l⟩)) = u i := by
      funext l
      exact congrArg (fun r : Rows p ↦ u r.1 r.2) (ρ.apply_symm_apply ⟨i,l⟩)
    rw [eq]
    exact congrFun (hu i) k
  exact b.elim

theorem pin_dot (P : Placement t) (h : Fin t → ℤ) (j : Fin 3) :
    Terminals.pin (P j) ⬝ᵥ h = place P h j := by
  unfold place
  cases P j with
  | none => simp [Terminals.pin]
  | some a =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [Terminals.pin,Gain.Reading.unit,dotProduct,Stable.Box.act]

private theorem backEntry (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (h : Fin t → ℤ) (i) (j : Shore.Domain S i) :
    ((F.back A)ᵀ *ᵥ h) (Shore.label S i j) =
      (rows A i 0 ⬝ᵥ h) * (D i).a j + (rows A i 1 ⬝ᵥ h) * (D i).b j := by
  rw [back_eq hm A 0]
  simp only [mulVec,dotProduct,transpose_apply,submatrix_apply,chosen he,PortLinks.expand,
    Matrix.of_apply,Sum.elim_inl,parts,rows,id_eq,add_mul,sum_add_distrib,sum_mul]
  congr 1 <;> exact sum_congr rfl fun l _ ↦ by ring

theorem difference (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (placed : ∀ i, Placed (rows A i) (P i))
    (x z : Fin n → ℤ) (h : Fin t → ℤ) (i : Fin n) :
    (x - z - (F.back A)ᵀ *ᵥ h) ∘ Shore.label S i =
      x ∘ Shore.label S i - shift (D i).a (D i).b (z ∘ Shore.label S i) 1 (place (P i) h) := by
  funext j
  simp only [Function.comp_apply,Pi.sub_apply,backEntry he hm,← (placed i).first,
    ← (placed i).second,sub_dotProduct,pin_dot,shift,Nat.cast_one,one_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

end SiteProof

theorem accepts_iff {e : Fin n ≃ Shore.Cells S} (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports n) e F)
    (placed : ∀ i, Placed (rows A i) (P i)) (I : Gain.Box n) (z c x : Fin n → ℤ) (h : Fin t → ℤ) :
    (panelFarm S D P z I c).accepts h (fun i ↦ x ∘ Shore.label S i) ↔
      I.Contains x ∧ ∃ v, (realMatrix F.M)ᵀ *ᵥ v = realGain (x - z - (F.back A)ᵀ *ᵥ h) := by
  rw [SiteProof.privateImage he hm]
  simp only [SiteProof.difference he hm placed]
  constructor
  · intro ok
    refine ⟨fun j ↦ ?_,fun i ↦ (ok i).2⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := (panelBijective part).2 j
    exact (ok i).1 k
  exact fun ⟨box,himage⟩ i ↦ ⟨fun j ↦ box (Shore.label S i j),himage i⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
