import GeneralDeltaIP.AstraDisk.RuralPicture

/-! # Equivalence of the finite and geometric forms for a rural compass -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Set Function Paper.S3
open scoped Classical

namespace Extraction

variable {I : Type} {U : Space I} {h : ℕ}
open WallGraph

lemma topological [Fintype I] : Rural U h ↔ Topological U h := by
  constructor
  · rintro ⟨k,ev,J,V,j,v,i,a,b,o,P,inj,off,read,con,G,rfl,_,p,d,m,g⟩
    have odd : (h+1)%2 = 1 := by obtain ⟨u,rfl⟩ := ev; omega
    obtain ⟨t,g⟩ := (Village.apexField (by omega) odd m d con).draw d g
    exact ⟨k,ev,J,V,j,v,i,a,b,o,_,inj,off,read,con,G,rfl,p,t,d,m,g⟩
  rintro ⟨k,ev,J,V,j,v,i,a,b,o,P,inj,off,read,con,G,rfl,p,t,d,m,g⟩
  have odd : (h+1)%2 = 1 := by obtain ⟨u,rfl⟩ := ev; omega
  have f := Village.apexField (by omega) odd m d con
  have no := f.flat (by omega) odd m g
  refine ⟨k,ev,J,V,j,v,i,a,b,o,_,inj,off,read,con,G,rfl,no,p,d,m,Flap.divide f.all.le d f.corners ?_⟩
  intro S hs T ht ts tt dis i j l n ij jl ln si tj sl tn
  have ei : i = 0 := by omega
  have ej : j = 1 := by omega
  have el : l = 2 := by omega
  have en : n = 3 := by omega
  subst i j l n
  exact no ⟨S,hs,T,ht,dis,⟨ts.more (subset_univ _),⟨_,si,m 0⟩,_,sl,m 2⟩,
    tt.more (subset_univ _),⟨_,tj,m 1⟩,_,tn,m 3⟩

end Extraction

theorem topologicalDivision : TopologicalDivision := by
  intro h k ev E V _ _ a b W no
  obtain ⟨p,d,m,g⟩ := ruralDivision h k ev a b W no
  have odd : (h+1)%2 = 1 := by obtain ⟨u,rfl⟩ := ev; omega
  obtain ⟨t,l⟩ := (Village.yardField (by omega) odd m d).draw d g
  exact ⟨_,_,d,m,l⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
