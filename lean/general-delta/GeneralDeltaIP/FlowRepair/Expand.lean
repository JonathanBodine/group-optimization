import GeneralDeltaIP.FlowRepair.Network
import GeneralDeltaIP.FlowEquality.Walk

/-! # Expanding a cycle through the private copies without losing gain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

open GainGraphs PackingTransversals WallAccess

def site (J : Instance G) : J.Wide → Fin J.n
  | .inl v => v
  | .inr p => (loc p).1

namespace Roots

variable {U : Finset E} {H : AddSubgroup G} {X : Finset J.Wide}

private def triple (R : J.Roots E) (u : U) (b : Bool) : List (J.Edge U × Bool) :=
  [(.inr ((if b then R.src u else R.dst u),!b),false),
   (.inl u,b),
   (.inr ((if b then R.dst u else R.src u),b),true)]

private theorem triple_path (R : J.Roots E) (H : AddSubgroup G) (u : U) (b : Bool) :
    Follows (R.large U H) (J.embed (R.graph.tail (u,b))) (R.triple u b)
      (J.embed (R.graph.head (u,b))) := by
  cases b <;> simp [Follows,triple,graph,large,gainLift,network,join,link,
    port,embed,mate,src_eq,dst_eq]

private theorem triple_safe (R : J.Roots E) (H : AddSubgroup G) (u : U) (b : Bool)
    (ht : (R.graph.tail (u,b)).1 ∉ X.image J.site)
    (hh : (R.graph.head (u,b)).1 ∉ X.image J.site)
    (a) (ha : a ∈ R.triple u b) : ((R.large U H).head a).1 ∉ X := by
  intro mem
  have bad := mem_image_of_mem J.site mem
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> cases b <;>
    simp only [graph,large,gainLift,network,join,link,port,embed,mate,site,src_eq,dst_eq,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at ht hh bad <;>
    contradiction

private theorem expand {x y : State (Fin J.n)} {L : List (E × Bool)} (H : AddSubgroup G)
    (path : Follows R.graph x L y) (ok : ∀ a ∈ L, a.1 ∈ U)
    (free : ∀ a ∈ L, (R.graph.tail a).1 ∉ X.image J.site ∧
      (R.graph.head a).1 ∉ X.image J.site) :
    ∃ T, Follows (R.large U H) (J.embed x) T (J.embed y) ∧
      (T.map (R.large U H).gain).sum = QuotientAddGroup.mk' H (L.map R.graph.gain).sum ∧
      ∀ a ∈ T, ((R.large U H).head a).1 ∉ X := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := path; exact ⟨[],rfl,by simp⟩
  | cons e L ih =>
    obtain ⟨u,b⟩ := e
    obtain ⟨rfl,path⟩ := path
    obtain ⟨T,p,g,s⟩ := ih path (fun _ h ↦ ok _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ free _ (List.mem_cons_of_mem _ h))
    let z : U := ⟨u,ok _ List.mem_cons_self⟩
    refine ⟨R.triple z b ++ T,(follows_append _ _).mpr ⟨_,R.triple_path H z b,p⟩,?_,?_⟩
    · rw [List.map_append,List.sum_append,g,List.map_cons,List.sum_cons,map_add]
      simp [triple,large,graph,gainLift,label,z]
    intro a ha
    rcases List.mem_append.mp ha with m|m
    · obtain ⟨l,r⟩ := free _ List.mem_cons_self
      exact triple_safe R H z b l r _ m
    exact s a m

theorem expansion (C : SimpleCycle R.graph) (H : AddSubgroup G)
    (ok : ∀ a ∈ C.arcs, a.1 ∈ U)
    (safe : Disjoint C.verts (both (X.image J.site))) :
    ∃ W : Walk (R.large U H), W.finish = W.start ∧ W.Avoids (both X) ∧
      W.gain = QuotientAddGroup.mk' H C.gain := by
  have free {v} (hv : v ∈ C.verts) : v.1 ∉ X.image J.site :=
    fun bad ↦ disjoint_left.mp safe hv (mem_product.mpr ⟨bad,mem_univ _⟩)
  obtain ⟨T,p,g,s⟩ := expand (X := X) H C.follows ok
    (fun _ he ↦ ⟨free ((cycle_visit C).mp (tail_mem_verts _ he)),
      free ((cycle_visit C).mp (head_mem_verts _ he))⟩)
  let W : Walk (R.large U H) := ⟨_,_,T,p⟩
  refine ⟨W,congrArg J.embed C.closed,?_,g⟩
  intro v hv bad
  have hit := (mem_product.mp bad).1
  rcases List.mem_cons.mp hv with rfl | hv
  · exact free (cycle_start_mem C) (mem_image_of_mem J.site hit)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  exact s a ha hit

end Roots

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
