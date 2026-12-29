import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Fix `K L O` with `hKL : K.Refines L`, `hord : K.ordinary = L.ordinary`,
`hfit : OrdinaryRoomFits Q (K.overlay O) L` and `hO : (src K).Refines O`. The fitted rooms are
`ballRoom (sourceFloor C K.ordinary) ρK` and `ballRoom (sourceFloor C L.ordinary) ρL`
(`fittedSourcePlan_working`), with the same floor (`hord`). From `hO`, both boxes of `O` lie in the
boxes of the first room: in the floor, and within `ρK`, resp. `2 * ρK`, of the germ. Show `dist z
germ < ρL` on the smaller box and `< 2 * ρL` on the larger one by `lt_mul_minRadius` (at `c = 1`
and `c = 2`): `dist < 1` and every key radius of `L` that is a key radius of `K` follow from
`minRadius_le` at `K`; every other key of `L` comes from a use `u ∈ L.domainUses \ K.domainUses` (its
ball `ball (keyRadius (useLevel u) u)` is the last set of `coordinateSourceUseList`, inside
`coordinateUseLists P.core u`) or from a transition `t ∈ L.transitions \ K.transitions` (the
depth-three ball of the key is in `coordinateSourceTransitionList P.core t` inside
`coordinateTransitionLists P.core t`); `hfit.2.2` (a `NewItemDomain` of `K.overlay O` over `L`)
puts `closure O.larger`, hence both boxes of `O`, in that ball.
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
private theorem mem_coordinateUseLists_ball (C : PacketCore Tag F n b) (u : PacketDomainUse m) :
    Metric.ball (fun j => (b j : ℂ)) (keyRadius C (useLevel u) u) ∈ coordinateUseLists C u := by
  dsimp only [coordinateUseLists, ItemDomainLists.baseUse, coordinateSourceLists, coordinateSourceUseList]
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_singleton_self _

private theorem mem_coordinateTransitionLists_ball (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {y : PacketDomainUse m} (hy : y ∈ coordinateGeneratedUses C t) :
    Metric.ball (fun j => (b j : ℂ)) (keyRadius C 3 y) ∈ coordinateTransitionLists C t := by
  dsimp only [coordinateTransitionLists, ItemDomainLists.baseTransition, coordinateSourceLists]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [coordinateSourceTransitionList, List.mem_flatMap]
  exact ⟨y, hy, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- An unchanged ordinary room keeps each of its old cut radii. The
listed domains of new items pay the corresponding new balls. -/
theorem coordinateSourceRadius_dist_lt_of_items
    (C : PacketCore Tag F n b) (K L : PacketRequest m n k b)
    {z : ComplexSpace n}
    (transitionFit : ∀ t ∈ L.transitions, t ∉ K.transitions →
      ∀ U ∈ coordinateTransitionLists C t, z ∈ U)
    (labelFit : ∀ x ∈ L.labels, x ∉ K.labels →
      ∀ U ∈ coordinateLabelLists C x, z ∈ U)
    (useFit : ∀ u ∈ L.domainUses, u ∉ K.domainUses →
      ∀ U ∈ coordinateUseLists C u, z ∈ U)
    {c : ℝ} (hc : 0 < c) (h1c : 1 ≤ c)
    (hz_dist : dist z (fun j => (b j : ℂ)) < c * coordinateSourceRadius C K) :
    dist z (fun j => (b j : ℂ)) < c * coordinateSourceRadius C L := by
  let germ : ComplexSpace n := fun j => (b j : ℂ)
  have oldBall {r : ℝ} (member : r ∈ coordinateSourceRadii C K) : dist z germ < c * r :=
    hz_dist.trans_le (mul_le_mul_of_nonneg_left (minRadius_le member) hc.le)
  have newBall {r : ℝ} (positive : 0 < r) (member : z ∈ Metric.ball germ r) :
      dist z germ < c * r := by
    exact (Metric.mem_ball.mp member).trans_le
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1c positive.le)
  have hd_c : dist z germ < c := by
    simpa only [mul_one] using hz_dist.trans_le
      (mul_le_mul_of_nonneg_left (minRadius_le_one (coordinateSourceRadii C K)) hc.le)
  apply lt_mul_minRadius hc hd_c
  intro r hr
  unfold coordinateSourceRadii at hr
  rcases List.mem_append.mp hr with prior | label
  · rcases List.mem_append.mp prior with prior | transition
    · rcases List.mem_append.mp prior with zero | use
      · exact oldBall (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ zero)))
      · obtain ⟨u, asked, rfl⟩ := List.mem_map.mp use
        by_cases kept : u ∈ K.domainUses
        · exact oldBall (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨u, kept, rfl⟩))))
        · exact newBall (keyRadius_pos C _ u)
            (useFit u asked kept _ (mem_coordinateUseLists_ball C u))
    · obtain ⟨t, selected, members⟩ := List.mem_flatMap.mp transition
      obtain ⟨y, used, rfl⟩ := List.mem_map.mp members
      by_cases kept : t ∈ K.transitions
      · exact oldBall (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t, kept, List.mem_map.mpr ⟨y, used, rfl⟩⟩)))
      · exact newBall (keyRadius_pos C _ y)
          (transitionFit t selected kept _ (mem_coordinateTransitionLists_ball C t used))
  · obtain ⟨y, used, rfl⟩ := List.mem_map.mp label
    obtain ⟨x, announced, member⟩ := List.mem_flatMap.mp used
    by_cases kept : x ∈ K.labels
    · have keptUse : y ∈ K.mainBandUses :=
        List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr kept, member⟩
      exact oldBall (List.mem_append_right _ (List.mem_map.mpr ⟨y, keptUse, rfl⟩))
    · have ball : Metric.ball germ (keyRadius C (useLevel y + 1) y) ∈ coordinateLabelLists C x := by
        unfold coordinateLabelLists ItemDomainLists.baseLabel coordinateSourceLists coordinateSourceLabelList
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨y, member, List.mem_append_right _ (List.mem_singleton_self _)⟩)
      exact newBall (keyRadius_pos C _ y) (labelFit x (Finset.mem_toList.mp announced) kept _ ball)

end Hilbert16.OrdinaryPacketPackages
