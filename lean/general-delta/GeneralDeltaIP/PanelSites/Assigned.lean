import GeneralDeltaIP.PanelSites.Physical
import GeneralDeltaIP.PanelSites.Canonical

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

namespace Farm

def recover (U : Farm t n) (π : ∀ i, Fin (U.N i) → Fin n) (x : U.Word) (j : Fin n) : ℤ :=
  ∑ i, ∑ k, if π i k = j then x i k else 0

theorem parts_recover {U : Farm t n} {π : ∀ i, Fin (U.N i) → Fin n}
    (bij : Function.Bijective (fun j : Σ i, Fin (U.N i) ↦ π j.1 j.2)) (x : U.Word) :
    U.parts π (U.recover π x) = x := by
  funext i j
  change (∑ l, ∑ k, if π l k = π i j then x l k else 0) = _
  rw [← Fintype.sum_sigma' (fun l k ↦ if π l k = π i j then x l k else 0)]
  rw [Finset.sum_eq_single (⟨i,j⟩ : Σ a, Fin (U.N a))]
  · simp
  · intro a _ ne
    exact ite_eq_right (mt (@bij.1 a ⟨i,j⟩) ne)
  simp

end Farm

namespace SiteProof

private theorem sum_parts {G : Type} [AddCommMonoid G]
    (part : Shore.Partition S) (x : Fin n → G) :
    ∑ i, ∑ j, x (Shore.label S i j) = ∑ j, x j := by
  let e := Equiv.ofBijective _ (panelBijective part)
  rw [← Equiv.sum_comp e x,Fintype.sum_sigma]
  rfl

private theorem box_bound {I : Gain.Box n} {x : Fin n → ℤ} (hx : I.Contains x) :
    ∀ i, |x i| ≤ ((1 : ℕ) : ℤ) := by
  intro i
  have h := I.bounds i
  have g := hx i
  rw [abs_le]
  omega

theorem assigned {J : Base} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Placement t}
    {e : Fin J.n ≃ Shore.Cells S} {R : Matrix (Fin (t+f)) (Fin J.n) ℤ}
    (part : Shore.Partition S) (hv : ∀ i, (D i).Valid) (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports J.n) e F)
    (pack : Stable.Clause.Packing (Reading.physical A) q)
    (placed : ∀ i, Placed (rows A i) (P i))
    (ok : PanelInverse F A R) (space : Cap.rowSpace J.T = Cap.rowSpace (panelChart F A R).proj)
    (z : Fin J.n → ℤ) (offset : ∀ x, J.T *ᵥ x = J.f → (panelChart F A R).proj *ᵥ x = z)
    (I : Gain.Box J.n) (c : Fin J.n → ℤ) :
    Assigned q J I c (panelFarm S D P ((panelChart F A R).proj *ᵥ z) I c) (Shore.label S) := by
  let b := (panelChart F A R).proj *ᵥ z
  let U := panelFarm S D P b I c
  have eq (x) (hx : J.T *ᵥ x = J.f) : (panelChart F A R).proj *ᵥ x = b := by
    unfold b
    rw [← offset x hx, fixed ok]
  have bij : Function.Bijective (fun j : Σ i, Fin (U.N i) ↦ Shore.label S j.1 j.2) :=
    panelBijective part
  refine ⟨bij,fun i ↦ ⟨0,0,0,(hv i).model 0 0 (fun _ ↦ rfl) (fun _ ↦ rfl)⟩,
    ⟨A,pack,placed⟩,?_,?_,?_,?_,?_⟩
  · intro h y acc i
    let x := U.recover (Shore.label S) y
    have hy : U.parts (Shore.label S) x = y := Farm.parts_recover (U := U) bij y
    have use : U.accepts h (U.parts (Shore.label S) x) := by rw [hy]; exact acc
    obtain ⟨box,mem⟩ := (accepts_iff part he hm placed I b c x h).mp use
    rw [← (canonical ok (normalize ok z) mem).2]
    simpa [panelBound] using ok.bound (box_bound box) i
  · intro x box hx
    exact ⟨_,(accepts_iff part he hm placed I b c x _).mpr ⟨box,decompose x b (eq x hx)⟩⟩
  · rintro ⟨y,hy⟩ h x use
    obtain ⟨box,mem⟩ := (accepts_iff part he hm placed I b c x h).mp use
    have same := (canonical ok (normalize ok z) mem).1.trans (eq y hy).symm
    exact ⟨box,(equations space same).trans hy⟩
  · intro x
    have sum := sum_parts part (fun j ↦ (-c) j * x j)
    change _ = -(c ⬝ᵥ x)
    exact sum.trans (neg_dotProduct _ _)
  intro G _ γ x
  exact sum_parts part (fun j ↦ x j • γ j)

end SiteProof
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
