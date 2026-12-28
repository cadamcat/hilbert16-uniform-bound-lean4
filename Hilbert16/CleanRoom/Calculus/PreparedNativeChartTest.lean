import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FrameSeed
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
/-! # Flag evaluation on a prepared native chart contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b}

/-- The selected ordinary test and the native contour serve the same chart.
Cutting the two laterals preserves the determination and the good contours.
The ordinary width and domain come from the supplied interpolation.
Source: `02-flags.tex:581–619,659–697`; `03-separation.tex:114–120`;
`04-calculus.tex:46–77,93–122,751–812`. -/
theorem preparedNativeChartTest (E : FlagChartExtension C)
    (core : PacketCore (FlagLift F) F n b) (supplies : RootFrame.Supplies core E)
    (P : FreePath F) (D : BandDetermination P) (G : AngularGeometry P)
    (O : OrdinaryTest n b R.jetOrder) (rules : FollowsFreeRules P)
    (determination : G.determination = fun _ _ => D)
    (hdom : D.domain ⊆ O.domain)
    (fit : MapsTo O.value O.domain (E.domain ∩ R.ordinary.larger))
    (bg : ∀ z ∈ D.domain, D.background z = E.background (O.value z))
    (hlog : ∀ sign j z, z ∈ (G.room sign j).domain → ChartLogRegion P j z)
    (afterTune : P.anchor ≤ G.commonStart + R.backstep) (afterOrdinary : O.start ≤ G.commonStart)
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder) (side : R.minimumSideWeight ≤ G.sideWeight)
    (ceiling : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (buffer : G.sidePower + 2 ≤ G.bufferPower) :
    ∃ (T : PacketTest F n b R) (evaluation : PacketFlagEvaluation core T),
      T.path = P ∧ T.ordinary = O ∧ T.workingAnchor = G.commonStart + R.backstep ∧
      T.geometry.commonStart = G.commonStart ∧ T.geometry.sideWeight = G.sideWeight ∧
      T.geometry.sidePower = G.sidePower ∧ T.geometry.epsilon = G.epsilon ∧
      T.geometry.constant = G.constant ∧ T.geometry.error = G.error ∧ T.geometry.jetOrder = G.jetOrder ∧
      T.geometry.polylogPower = G.polylogPower ∧ T.geometry.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (T.geometry.room sign j).good = (G.room sign j).good ∧
        (T.geometry.room sign j).domain ⊆ (G.room sign j).domain) ∧
      ChartTestRooms E T ∧
      (∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ E.domain) ∧
      (∀ sign j z, z ∈ (T.geometry.room sign j).domain → ChartLogRegion T.path j z) ∧
      evaluation.lift = (fun _ j => flagBandLift T.path j) ∧
      (∀ x ∈ core.realDomain, evaluation.lift true core.firstBand = core.realLift x) ∧
      ∀ c, evaluation.cutoffDomain c = Seed.domain (core.cutoff c) T.input none := by
  obtain ⟨G', start, det, weight, power, eps, constant, error, jet, poly, buf, sub, sideWidth, first⟩ :=
    Hilbert16.OneRateLayers.PathSupply.AngularGeometry.exists_chartCut G
  have calcStart : G'.commonStart = G.commonStart + R.backstep - R.backstep := by
    rw [start, add_sub_cancel_right]
  have into (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G'.room sign j).domain) : z ∈ D.domain := by
    have inside := G'.domain_inside sign j hz
    rwa [det, determination] at inside
  let T : PacketTest F n b R := {
    path := P
    ordinary := O
    workingAnchor := G.commonStart + R.backstep
    working_anchor_after_tuning := afterTune
    geometry := G'
    geometry_order := jet.symm ▸ order
    side_weight_guard := weight.symm ▸ side
    join_epsilon_guard := fun j => by rw [eps]; exact ceiling j
    full_ordinary_range := fun sign j z hz _ =>
      ⟨hdom (into sign j z hz), (fit (hdom (into sign j z hz))).2⟩
    backstep_room := by rw [add_sub_cancel_right]; exact afterOrdinary
    path_backstep := calcStart ▸ G'.path_start
    geometry_backstep := calcStart }
  have rooms : ChartTestRooms E T := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z hz l
      change (G'.determination sign j).background z l = E.background (O.value z) l
      rw [det, determination]
      exact congrFun (bg z (into sign j z hz)) l
    · intro sign j u past
      exact sideWidth sign j u ((G'.common_start sign j).ge.trans_lt past)
    · change G'.sidePower + 2 ≤ G'.bufferPower
      rw [power, buf]
      exact buffer.trans (by exact_mod_cast (le_max_left G.bufferPower 6))
    · intro sign j root u past
      exact first sign j root u ((G'.common_start sign j).ge.trans_lt past)
  have chart (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
      T.ordinary.value z ∈ E.domain := (fit (hdom (into sign j z hz))).1
  have logs (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
      ChartLogRegion T.path j z := hlog sign j z ((sub sign j).2 hz)
  obtain ⟨evaluation, lift, mark, cutoff⟩ := supplies R T rules rooms chart logs
  exact ⟨T, evaluation, rfl, rfl, rfl, start, weight, power, eps, constant, error, jet, poly, buf, sub,
    rooms, chart, logs, lift, mark, cutoff⟩

#print axioms preparedNativeChartTest

end Hilbert16.CleanRoom
