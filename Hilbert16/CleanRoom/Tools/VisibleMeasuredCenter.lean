import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedVisibleBlock
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayedCenterBounds
import Hilbert16.CleanRoom.Tools.ReplayedCenterScale
import Hilbert16.CleanRoom.Tools.ReplayedMeasuredCenterAt
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.WidthScale
/-! # The measured center of a visible response

The padded block of a visible response, replayed on an admitted strict closed
realization of its start with one added input of either kind and cut at the end, is a
measured center at every record accuracy, with powers fixed before the accuracy,
for a regular width whose logarithm is comparable with that of the size of the
visible scalar along the realization, given a floor of the width at the start
points of the member over the corrected hits of the block, and the smallness of
the scalar against it.
Source: `05-elimination.tex:59–98,233–269,383–401,636–673,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured center of the padded block of a visible response. -/
theorem Segment.visible_measured_center (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (S : Segment X I V) {r : ℕ} {L : Layout S 0 r} (i : Fin (X.d+1))
    (resp : S.VisibleResponse i L) {θ : NumericalWidth} (seen : Visible θ (X.samples i))
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v)
    (h : p.Admitted (I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier ∘ v) true)
    (count : I.d = J.d) (addedJ : J.n + J.k = I.n + I.k + 1) {cJ : Fin (J.n + J.k)}
    (hcJ : cJ ∉ Set.range p.position) (w : StageWidth J) (wreg : w.Regular J)
    (comparable : ComparableLogs (w.current J ∘ J.anchors.point) (θ.value ∘ (S.index ∘ v)))
    {e : ℕ} {δ : ℕ → ℝ} (δpos : ∀ c, 0 < δ c)
    (floor : ∀ᶠ c in atTop, ∀ y : Space (J.n + J.k),
      p.project y = I.inputAt (V.padAfter I.path.length) S.asThickness.padded.earlier
        ((V.padAfter I.path.length).anchors.point (v c)) →
      y cJ = J.anchors.point c cJ →
      δ c ≤ w.current J y)
    (ratio : Tendsto (fun c => |X.samples i (S.index (v c))| / δ c ^ e) atTop (𝓝 0)) (order : ℕ) :
    ∃ powers : Powers, ∀ accuracy : ℕ, Reached source fun E => ∃ (C : Segment X J E) (M : Layout C 1 r),
      MeasuredCenterNear i S.asThickness.padded [] L.records p
        (I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier ∘ v) v w e order accuracy powers C M := by
  obtain ⟨L', reg', hrec, stores', closed', _, paired', noR', bounds', charged', unit', index', _, _⟩ :=
    S.padded_visible_block i resp
  obtain ⟨old, boundsOld⟩ := bounds' order
  have hclock : Tendsto (S.index ∘ v) atTop atTop := (resp.regular.1.strict.comp hv).tendsto_atTop
  obtain ⟨positive, lim⟩ := wreg.vanishes
  obtain ⟨N₀, hN₀⟩ := seen.scale_below hclock comparable positive lim
  have unitσ : ∀ᶠ c in atTop,
      0 < S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|) c ∧
      S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|) c ≤ 1 := by
    have strictB := reg'.1.strict.tendsto_atTop
    have ev := seen.min_unit strictB
    filter_upwards [ev] with c hc
    exact hc
  have scale : ∀ᶠ c in atTop, 0 < (w.current J ∘ J.anchors.point) c ∧ (w.current J ∘ J.anchors.point) c ≤ 1 ∧
      (w.current J ∘ J.anchors.point) c ^ (N₀ + 1) ≤
        S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|) (v c) := by
    filter_upwards [hN₀] with c hc
    refine ⟨hc.1, hc.2.1, ?_⟩
    have le : (w.current J ∘ J.anchors.point) c ^ (N₀ + 1) ≤ (w.current J ∘ J.anchors.point) c ^ N₀ :=
      pow_le_pow_of_le_one hc.1.le hc.2.1 (Nat.le_succ N₀)
    refine le.trans (hc.2.2.trans (le_of_eq ?_))
    show min 1 |X.samples i ((S.index ∘ v) c)| = min 1 |X.samples i (S.asThickness.padded.index (v c))|
    rw [index']
    rfl
  have ratio' : Tendsto (fun c => |X.samples i (S.asThickness.padded.index (v c))| / δ c ^ e) atTop (𝓝 0) := by
    rw [index']
    exact ratio
  refine ⟨centerPowers order (N₀ + 1) old, fun accuracy => ?_⟩
  have member := Segment.replayed_measured_center_at solved calculus arrays S.asThickness.padded L' reg' stores'
    closed' paired' noR' hv h through count addedJ hcJ w wreg boundsOld unitσ charged' lim (Nat.le_add_left 1 N₀)
    scale i unit' δpos floor ratio' accuracy
  rw [hrec] at member
  exact member

#print axioms Segment.visible_measured_center

end Hilbert16.CleanRoom
