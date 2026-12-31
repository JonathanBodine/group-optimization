import GeneralDeltaChallenges.RingsJoins
import GeneralDeltaIP.RingsRinged.Results
import GeneralDeltaIP.TerraceJoins.Results
import GeneralDeltaIP.ExteriorDisk.Results
import GeneralDeltaIP.RepairDisk.Results
import GeneralDeltaIP.LinkagePrepare.Results

/-! # Uniform repair and pair joins from sufficiently many rings -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open PairRepair Exterior Scenery

private theorem enough {s w t N n l : ℕ} (scaleBound : scale s w t ≤ N)
    (low : N ≤ n) (high : n + N ≤ l) :
    (2*s+1)*(2*w+2) < n ∧ depth n w t ≤ l := by
  obtain ⟨a,b⟩ := max_le_iff.mp scaleBound
  exact ⟨a.trans low,(Nat.add_le_add_left b n).trans high⟩

theorem site : Rings.Site := by
  rintro E _ N _ S s w t ⟨V,_,d,m,n,l,G,p,u,D,f,rfl,div,order,layers,lo,hi⟩ bound
  obtain ⟨width,height⟩ := enough bound lo hi
  exact Scenery.site G S p D div (Or.inr ⟨order,ringed layers width height⟩)

theorem test : Rings.Test := by
  intro s
  obtain ⟨w,prep⟩ := Linkage.prepare (s + (s+1))
  refine ⟨w,?_⟩
  intro E _ k m e t price T strips D _ J _ q inj _ size l i bound v spec
  have small : Fintype.card (Fin (l+1)) ≤ s+1 := by
    rw [Fintype.card_fin]
    exact Nat.add_le_add_right bound 1
  obtain ⟨A,B,dis,off,get⟩ := strips q v D inj size small
  obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo v T) D A B q
    (Nat.add_le_add size small) dis off
  rw [← same]
  exact ReturnTest.returnDisk price T i v D A B P q spec inj off (get P sub cut)

theorem uniform : Uniform := by
  intro k
  obtain ⟨e,t,_,price⟩ := ReturnTest.uniform k
  obtain ⟨b,h,applyBound⟩ := diskBound e
  let s := max h (2^(h+1))
  obtain ⟨w,trial⟩ := test s
  refine ⟨scale s w t,b,?_⟩
  intro E V _ _ d m n l G S u p D f div layers lo hi flags
  obtain ⟨width,height⟩ := enough (le_refl (scale s w t)) lo hi
  obtain ⟨_,shift,free,_⟩ := splitResult G S p D div
  have windows := ringed layers width height
  have small := trial (ReturnTest.pricesOf price flags) (shore G S p)
    (applyWindows G S p _ _ s w windows (toRing G S p))
  apply applyBound _ shift free
  intro A base J _ q inj sub few r j size v spec
  exact small A base q inj sub (few.trans (le_max_right _ _)) j
    (size.trans (le_max_left _ _)) v spec

theorem joins : Joins := by
  intro k
  obtain ⟨N,b,bound⟩ := uniform k
  refine ⟨N,b,?_⟩
  rintro E _ _ S ⟨V,_,d,m,n,l,G,p,u,D,f,rfl,div,order,layers,lo,hi⟩ flags
  obtain ⟨support,_,_,eq⟩ := splitResult G S p D div
  rw [eq]
  rcases bound G S u p D f div layers lo hi flags with vertex | gaps
  · obtain ⟨Z,join,cost⟩ := vertexJoin G.a G.b p S _ _ support (Terrace.pin _ _ _ vertex)
    exact ⟨Z,join,Or.inl cost⟩
  obtain ⟨Z,join,cost⟩ := diskJoin G.a G.b S m p _ _ order support gaps
  exact ⟨Z,join,Or.inr cost⟩

end GroupOptimization.GeneralDeltaIP.Rings
