import GeneralDeltaChallenges.AstraRegularStability
import GeneralDeltaIP.Paper3.Exclusion

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Device DeviceClique Clique Paper.S3
open scoped Classical

theorem liftCliques : LiftCliques := by
  intro b n large
  obtain ⟨k,h⟩ := chooseThin n
  obtain ⟨live,co⟩ := gradientActive n large
  refine ⟨max ((2*b+1)*n) k, ?_, ?_⟩
  · intro E _ U V edit big
    exact RationalWall.nearClique U V n b edit (smaller_clique (le_max_left _ _) big)
  intro E M _ _ U V device
  obtain ⟨C,_,t,s,Y,f,fr,real,rfl⟩ := Device.normalize U V device
  obtain ⟨I,_,r,P,l,ap,ev,inj,dis,eq⟩ := Device.extract t s Y f fr U real
  have sub := Survivor.minor (U := U) (q := l) (P := P)
    (R := (U.map f).comap (turn r Finset.univ)) ⟨inj,dis.symm,eq⟩
  constructor
  · intro big
    obtain ⟨q,Q,spec,thin⟩ := h _ r _ ap (smaller_clique (le_max_right _ _) big)
    exact sub.trans (recover _ q Q _ r _ ap ev spec thin live)
  intro big
  obtain ⟨q,Q,spec,thin⟩ := h _ r _ ap (smaller_clique (le_max_right _ _) big)
  have raw : Survivor (dual (U.map f)) q Q (gradient n) := spec
  have spec' := raw.opposite
  rw [dual_dual] at spec'
  have m := (recover _ _ _ _ r _ ap ev spec' thin co).dual
  rw [dual_dual] at m
  exact sub.dual.trans m

theorem stability : Stability :=
  ⟨compressionStability,firstRank,excludeJoins,liftCliques⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
