import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartRoomsAnchored
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
/-! # Chart rooms preserving the whole leading fringe -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

local macro "chargeExistingChartCut" : term => do
  let privateHead := Lean.Name.num `_private.Hilbert16.OneRateLayers.Pending.ChartRoomsAnchored 0
  pure (Lean.mkIdent (privateHead ++ `Hilbert16.OneRateLayers.angularGeometry_chartCut))

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A cut preserving the start and both fringe boundaries preserves the entire fringe, even
when it raises the lower boundary and cuts the room above the side. -/
theorem fringe_eq_of_contours {sign : Bool} (B B' : BandRoom sign)
    (hstart : B'.start = B.start) (hgood : B'.good = B.good)
    (hside : B'.side = B.side) (hcollar : B'.collarWidth = B.collarWidth) :
    B'.fringe = B.fringe := by
  have mem_of_bounds : ∀ (Q : BandRoom sign) z, Q.start < z.re →
      Q.good z.re - Q.collarWidth z.re < signedHeight sign z →
      signedHeight sign z ≤ Q.side z.re → z ∈ Q.fringe := by
    intro Q z hstart' hlo hhi
    have hord := Q.ordered z.re hstart'
    have hw := Q.side_positive z.re hstart'
    exact ⟨⟨hstart', hord.1.trans hlo, by linarith [hord.2.2]⟩, hlo, hhi⟩
  ext z
  constructor
  · intro hz
    apply mem_of_bounds B z
    · simpa only [hstart] using hz.1.1
    · simpa only [hgood, hcollar] using hz.2.1
    · simpa only [hside] using hz.2.2
  · intro hz
    apply mem_of_bounds B' z
    · simpa only [hstart] using hz.1.1
    · simpa only [hgood, hcollar] using hz.2.1
    · simpa only [hside] using hz.2.2

/-- A test carrying a charge-chart evaluation has a chart-room cut with the same input, path
and whole fringes. Its only larger common exponent is the buffer power, raised to at least six. -/
theorem chart_room_cut (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T) :
    ∃ U : PacketTest F n b R,
      U.path = T.path ∧ U.input = T.input ∧
      U.geometry.constant = T.geometry.constant ∧ U.geometry.error = T.geometry.error ∧
      U.geometry.polylogPower = T.geometry.polylogPower ∧
      U.geometry.bufferPower = max T.geometry.bufferPower 6 ∧
      (∀ sign j, (U.geometry.room sign j).fringe = (T.geometry.room sign j).fringe) ∧
      (∀ sign j l z, (U.geometry.determination sign j).scale l z =
        (T.geometry.determination sign j).scale l z) ∧ ChartTestRooms X.extension U := by
  obtain ⟨G', hcommon, hdet, hsideDef, hweight, hpower, heps, hconst, herr, hjet, hpoly, hbuf,
    hrooms, habove, hfirst⟩ :=
    chargeExistingChartCut T.geometry
  let U : PacketTest F n b R := {
    path := T.path
    ordinary := T.ordinary
    workingAnchor := T.workingAnchor
    working_anchor_after_tuning := T.working_anchor_after_tuning
    geometry := G'
    geometry_order := by rw [hjet]; exact T.geometry_order
    side_weight_guard := by rw [hweight]; exact T.side_weight_guard
    join_epsilon_guard := fun j => by rw [heps]; exact T.join_epsilon_guard j
    full_ordinary_range := fun sign j z hz =>
      T.full_ordinary_range sign j z ((hrooms sign j).2.2.2 hz)
    backstep_room := T.backstep_room
    path_backstep := T.path_backstep
    geometry_backstep := hcommon.trans T.geometry_backstep }
  refine ⟨U, rfl, rfl, hconst, herr, hpoly, hbuf, ?_, ?_, ?_⟩
  · intro sign j
    apply fringe_eq_of_contours
    · exact (G'.common_start sign j).trans (hcommon.trans (T.geometry.common_start sign j).symm)
    · exact (hrooms sign j).1
    · exact (hrooms sign j).2.1
    · exact (hrooms sign j).2.2.1
  · intro sign j l z
    change (G'.determination sign j).scale l z = _
    rw [hdet]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z hz l
      change (G'.determination sign j).background z l = _
      rw [hdet]
      exact chartBackground_of_evaluation (X.jet array) X.nodes_pos Ev sign j z
        ((hrooms sign j).2.2.2 hz) l
    · intro sign j u hu
      exact habove sign j u (by rw [← G'.common_start sign j]; exact hu)
    · change G'.sidePower + 2 ≤ (G'.bufferPower : ℝ)
      have h6 : (6 : ℝ) ≤ (G'.bufferPower : ℝ) := by
        rw [hbuf]
        exact_mod_cast le_max_right T.geometry.bufferPower 6
      rw [hpower]
      linarith [T.geometry.sidePower_upper]
    · intro sign j hj u hu
      exact hfirst sign j hj u (by rw [← G'.common_start sign j]; exact hu)

end Hilbert16.MixedLayers.ChargeLeadTransition
