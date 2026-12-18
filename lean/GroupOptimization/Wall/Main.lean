module

public import GroupOptimization.Wall.Route

/-!
# The subgroup transversal with the explicit wall bound

One and the same unrooted threshold controls all groups and all
graphs. The order of the requested wall is quasipolynomial in m.
The transversal bound is m⁴ N w(q), where m is an upper bound on
the order of the finite abelian gain group.
-/

@[expose] public section

namespace GroupOptimization.Wall

open RootedWall GainGraphs Elementary Sizes
open scoped Classical

universe u v z

theorem explicit {m w : ℕ} (hw : 0 < w) (hu : Unrooted.{u} (q m) w) :
    Through.{u,v,z} m (m^4 * N m * w) := by
  by_cases hm : 2 ≤ m
  · by_contra fail
    obtain ⟨G,hG,hf,_,hj,V,E,hV,hE,D,ho,T,hc⟩ :=
      reduction hw (parameters hm).1 (parameters hm).2 hu fail
    exact ho (full_of_closing hm hj hc)
  · intro G _ _ hG hj
    exact False.elim (hm (hG.trans hj))

/-- Paper II, Theorem 1.3, using the explicit wall parameters.
The two primitive recursive parameters for the wall are certified by
Sizes.primrec_N and Sizes.primrec_q. -/
theorem main :
    ∃ a : ℕ, Primrec (tower a) ∧ (∀ k, 0 < tower a k) ∧
      (∀ k, 2 ≤ k → Unrooted.{u} k (tower a k)) ∧
      Primrec (bound a) ∧ Small id (bound a) ∧
      ∀ m : ℕ, Through.{u,v,z} m (bound a m) := by
  obtain ⟨a,ha,hp,hu⟩ := threshold.{u}
  exact ⟨a,ha,hp,hu,primrec_bound a,elementary a,
    fun m ↦ explicit (hp _) (hu _ (by unfold q; omega))⟩

end GroupOptimization.Wall
