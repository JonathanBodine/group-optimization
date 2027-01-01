import GeneralDeltaIP.AstraStars.History
import GeneralDeltaIP.FabricTied.Results

/-! # Restoration attains the maximum count only with triple separators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP Polyhedra StarRefinement Assembly Signed Matrix Finset
open PortChart (Bin Triple)
open scoped Classical

variable {n b k p e : ℕ} {S : SignedTree n b k}

open Fabric
open private point point_some coord cover mates pairAt from GeneralDeltaIP.FabricTied.Results

def refs (h : S.Placement) : Fin n ⊕ (Bool × Fin k × Fin 3) → Option (Site S)
  | .inl i => some (location h i)
  | .inr (s,j,i) => point S (if s then S.tree.parent j else S.tree.child j) j i

theorem full (h : S.Placement) (count : (∑ u, S.cols u) = n + 6*k) :
    ∀ u j, S.incident u j → arity (S.slot u j) = 3 := by
  have read (x : Site S) : ∃ l, refs h l = some x := by
    obtain ⟨_,(⟨j,i,p,_⟩|⟨j,i,_,p⟩)|⟨_,a,rfl⟩⟩ := cover h x
    · exact ⟨.inr (true,j,i),p⟩
    · exact ⟨.inr (false,j,i),p⟩
    exact ⟨.inl a,rfl⟩
  choose f hits using read
  have inj : Function.Injective f := fun x y eq ↦ Option.some.inj
    ((hits x).symm.trans ((congrArg (refs h) eq).trans (hits y)))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by
    simp [Site,Fintype.card_sigma,count]
    ring⟩
  intro u j inc
  obtain ⟨x,hx⟩ := bij.2 (.inr (true,j,2))
  have actual := hits x
  rw [hx] at actual
  have big := (point_some S (S.tree.parent j) j 2).mp ⟨x,actual⟩
  rcases inc with rfl|rfl
  · cases he : S.slot (S.tree.parent j) j <;> simp [arity,he] at big ⊢
  rw [h.paired] at big
  cases he : S.slot (S.tree.child j) j <;> simp [arity,he] at big ⊢

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
