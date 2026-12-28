import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.RequestRooms.AngularRooms
/-! # Controlled families through far points

Any sequence of points of the far regions with growing levels is attained by one controlled family of tuned
paths at its anchors. The paths stay in every fixed far region after their cuts, and every common threshold
is ready there, for all late members. A property which holds at the far columns of all tuned families
therefore holds on a whole far region.
Source: `02-flags.tex:33–71,288–350,467–493`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A controlled family of tuned paths whose anchors have prescribed free points. -/
structure FarFamily (F : FlagSignature m k) (R : PacketRequest m n k b) (p : ℕ → Space k) where
  first : ℕ
  family : ControlledPacketTests F b R ℕ
  tuned : ∀ q, TunedFreeRules (family.test q).path
  anchored : ∀ q, (family.test q).workingAnchor = (family.test q).path.anchor
  hits : ∀ q, pathFreePoint (family.test q).path (family.test q).path.anchor = p (q + first)
  ready : ∀ far, CommonFar family far → ∀ᶠ q in atTop, ∀ u, (family.test q).workingAnchor - R.backstep < u →
    far.Ready (family.test q).path u
  region : ∀ T : ℝ, 0 ≤ T → ∀ᶠ q in atTop, ∀ u, (family.test q).workingAnchor - R.backstep < u →
    pathFreePoint (family.test q).path u ∈ farFree F T

/-- Far points with growing levels lie on a controlled family of tuned paths.
The paths follow the free rules of the sequence of `exists_farSequence`, which takes the far points at the even indices
and the saturated sequence at the odd ones. It has regular blocks but need not be saturated, since `farFree` does not
fix the heights of the far points. Example with two free nodes and no dependent node: `S.scale q = (exp (exp q), exp q)`
is saturated (the two nodes have the same height, `S.scale q 0 = exp (S.scale q 1)`), and the far points
`p q = (exp^[q] (exp (q + 1)), exp (q + 1))` lie in `farFree F q` for `q ≥ 1`. On the even indices every iterated exponential
separates the two nodes, on the odd ones they have the same height, so the mixture is neither: it is not height
separated, hence not saturated. The free rules ask no saturation (`TunedFreeRules`).
Source: `02-flags.tex:33–71,288–350,467–493`; `04-calculus.tex:46–77`. -/
theorem exists_farFamily {S : FlagSequence F} (sat : Saturated S) (hm : 0 < m) (R : PacketRequest m n k b)
    {p : ℕ → Space k} {T : ℕ → ℝ} (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) :
    Nonempty (FarFamily F R p) := by
  obtain ⟨A, regular, through⟩ := exists_farSequence sat large far
  obtain ⟨first, B, _, _, data, ready⟩ := regular.exists_family hm R
  let index (q : ℕ) := 2 * (q + first) - first
  have place (q : ℕ) : index q + first = 2 * (q + first) := by dsimp only [index]; omega
  have late : Tendsto index atTop atTop := tendsto_atTop_mono (fun q => by change q ≤ _; dsimp only [index]; omega) tendsto_id
  have readyAt (H : RateThreshold m) (common : CommonFar B H) : ∀ᶠ q in atTop, ∀ u,
      (B.test (index q)).workingAnchor - R.backstep < u → H.Ready (B.test (index q)).path u :=
    late.eventually (ready H common)
  refine ⟨{
    first := first
    family := B.reindex index
    tuned := fun q => (data (index q)).1
    anchored := fun q => (data (index q)).2.1
    hits := fun q => ?_
    ready := fun H common => readyAt H fun e he => common e he
    region := fun T₀ nonneg => ?_ }⟩
  · funext l
    change pathFreePoint (B.test (index q)).path (B.test (index q)).path.anchor l = p (q + first) l
    rw [pathFreePoint_eq _ (B.test (index q)).path.anchor_after_start, (data (index q)).2.2.2.1 l, place,
      Real.exp_log (A.positive _ _), through]
  · obtain ⟨H, common, inside⟩ := controlledFamily_farFree sat B (fun q => (data q).1) nonneg
    filter_upwards [readyAt H common] with q hq u past
    exact inside (index q) u past (hq u past)

/-- A property of the free points which holds at the far columns of every controlled family of tuned paths
with a given request holds on a whole far region.
Source: `02-flags.tex:33–71,288–350,467–493`; `04-calculus.tex:46–77`. -/
theorem farFree_principle {S : FlagSequence F} (sat : Saturated S) (hm : 0 < m) (R : PacketRequest m n k b)
    {T₀ : ℝ} (nonneg : 0 ≤ T₀) {Q : Space k → Prop}
    (serve : ∀ A : ControlledPacketTests F b R ℕ, (∀ i, TunedFreeRules (A.test i).path) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i t, (A.test i).workingAnchor - R.backstep < t →
        (∀ u, (A.test i).workingAnchor - R.backstep < u → pathFreePoint (A.test i).path u ∈ farFree F T₀) →
        far.Ready (A.test i).path t → Q (pathFreePoint (A.test i).path t)) :
    ∃ T : ℝ, ∀ p ∈ farFree F T, Q p := by
  by_contra none
  push Not at none
  choose p far bad using fun q : ℕ => none (q : ℝ)
  obtain ⟨X⟩ := exists_farFamily sat hm R tendsto_natCast_atTop_atTop far
  obtain ⟨H, common, good⟩ := serve X.family X.tuned
  obtain ⟨q, ready, inside⟩ := ((X.ready H common).and (X.region T₀ nonneg)).exists
  have past : (X.family.test q).workingAnchor - R.backstep < (X.family.test q).path.anchor := by
    rw [X.anchored]
    linarith [R.backstep_positive]
  have h := good q _ past inside (ready _ past)
  rw [X.hits] at h
  exact bad _ h

#print axioms exists_farFamily
#print axioms farFree_principle

end Hilbert16.CleanRoom
