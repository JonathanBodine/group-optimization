import GeneralDeltaIP.RepairMatch.Results
import GeneralDeltaIP.RepairQuotient.Results
import GeneralDeltaIP.RepairCollapse.Results
import GeneralDeltaIP.RepairDescend.Results

/-! # Pair joins by matching two relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem null_even [Fintype M] (even : EvenMarks T) :
    ∀ x ∈ nullMarks T, ∑ i, x i = 0 := by
  rintro _ ⟨x,hx,rfl⟩
  exact even x (cut_le _ _ hx)

theorem matchJoin : MatchJoin := by
  intro E M _ _ T R S left right et genT er genR
  let W := nullMarks T ⊔ nullMarks R
  have evenW : ∀ x ∈ W, ∑ i, x i = 0 := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    simp only [Pi.add_apply,Finset.sum_add_distrib,null_even et a ha,null_even er b hb,add_zero]
  obtain ⟨h,⟨ker,weight⟩,parity⟩ := collapseEven W (collapseSum T R genT genR) evenW
  obtain ⟨f,rf⟩ := descend T h (by rw [ker]; exact le_sup_left)
  obtain ⟨g,rg⟩ := descend R h (by rw [ker]; exact le_sup_right)
  refine ⟨M,inferInstance,domain T,domain R,f,g,left,right,
    pairMap T h f genT et weight parity rf,pairMap R h g genR er weight parity rg,?_⟩
  intro z
  rw [matchQuotient T R h ker z]
  constructor
  · rintro ⟨x,hx,y,hy,eq,out⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,out,?_⟩
    rw [rf x hx,rg y hy,eq]
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,out,eq⟩
  exact ⟨x,hx,y,hy,by rwa [← rf x hx,← rg y hy],out⟩

theorem matchNear : MatchNear := matchNear_of_join matchJoin

end GroupOptimization.GeneralDeltaIP.PairRepair
