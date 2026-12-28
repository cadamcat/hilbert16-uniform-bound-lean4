import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapFromJets
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledNonnegativeChildren
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeBoundary
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFinish
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeInterior
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSmall
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.InnerLevels
/-! # Interior gap estimates for every stopping band

One delay works for the ordinary jet and for all fixed weights of
each free jet. This supplies all three interior estimates used to
pass from the cleaned transitions to the angular readings.
Source: `03-separation.tex:435–499,1197–1209,1335–1374`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead : ℝ}

set_option maxHeartbeats 2400000 in
theorem JetWeight.controlsAll (W : JetWeight F p) (regime : PacketRegimeWitness C)
    (rates : CommonFar A A.threshold) (tests : O.family.test = A.test)
    {hard : FamilyControls m} (within : A.WithinWindowControls hard)
    (short : R.safeIntervalLength ≤ 1) (wide : 4 ≤ R.collarWindowConstant)
    (stop : LastJetAt (n := n) F w p)
    (empty : [] ∈ Q.derivatives) (hw : w ∈ Q.derivatives) (pay : (gapInventory C Q).Refines R)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (lead0 : 0 ≤ lead)
    (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z)) :
    W.ControlsInside O w (lead + wedgeDelay m) := by
  intro η tol
  let δ := min 1 (η / Real.exp |W.power| / (1 + 2 * Real.exp 1))
  have δ0 : 0 < δ := by unfold δ; positivity
  have words : Q.derivatives ⊆ R.derivatives := pay.2.2.1
  obtain ⟨G, cg, limit⟩ := W.interiorFunction regime rates tests within short wide stop (words empty) hw words
    (gapInventory_labels pay) coeff presence lead0 gaps δ0 (min_le_left _ _)
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  obtain ⟨N, cn, _, read, _⟩ := presence
  refine ⟨⟨G.comparisons ++ L.comparisons ++ A.threshold.comparisons ++ N.comparisons⟩,
    ((cg.append cl).append rates).append cn, ?_⟩
  intro i s j le z hit inside up ready late
  obtain ⟨part, rn⟩ := (RateThreshold.ready_append _ N).mp ready
  obtain ⟨both, ra⟩ := (RateThreshold.ready_append _ A.threshold).mp part
  obtain ⟨rg, rl⟩ := (RateThreshold.ready_append G L).mp both
  have target : ForwardTarget A N i z :=
    ⟨(A.test i).cut_le_re_of_mem_room (O.domain_subset i s j hit.1), RateThreshold.Ready.rateReady ra, rn⟩
  have mem := firstInsideWedge hit inside up
  obtain ⟨g, near, bound⟩ := limit i z (wedgeBandInside mem.1 up le (mem.2 s)) rg late
  have close := near.atSide le hit inside up (fun t hz => read i t j z hz target)
    (sub_le_self _ (wedgeSpan_nonneg m))
  have clock := time i z.re mem.1 ((O.ready_iff i L _).mpr rl)
  have small : ‖W.error (O.evaluation i) s j w z‖ ≤ δ + Real.exp 1 * (δ + δ) := by
    rw [norm_sub_rev] at close
    exact (norm_le_norm_sub_add _ _).trans (add_le_add close bound)
  refine (W.error_compare _ w le hit.1 clock.accurate.le).2.trans
    ((mul_le_mul_of_nonneg_left small (Real.exp_pos _).le).trans ?_)
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
  have price : δ ≤ η / Real.exp |W.power| / (1 + 2 * Real.exp 1) := min_le_right _ _
  linarith [(le_div_iff₀ (by positivity : 0 < 1 + 2 * Real.exp 1)).mp price]

theorem gapInterior (regime : PacketRegimeWitness C) : GapInterior C (wedgeDelay m) := by
  intro Q R ι A seed O tests within rates short wide empty pay coeff presence lead lead0 gaps
  obtain ⟨_, hard⟩ := within
  exact insideOfControls rates (coeff true) fun p W _ hw stop =>
    W.controlsAll regime rates tests hard short wide stop empty hw pay (coeff true) presence lead0 gaps

theorem ScheduledSourcedChart.scalarGeometry_of_nonnegative {V : ServedChart C}
    {order : ℕ} {near : ℕ → Set (ComplexSpace n)} {Y : Fin v → FrameAtom C}
    (H : ScheduledSourcedChart V near order Y) (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    (clean : NonnegativeInnerChildren (Y e).core.tree) :
    ScalarGeometry V (Y e).core :=
  ⟨H.floors.gapsOfChildren H.shape e (H.datum e) positive (gapChildren_of_nonnegative clean)
    (wedgeDelay_nonneg m) (gapInterior (H.datum e).regime), fun h => (h clean).elim⟩

#print axioms JetWeight.controlsAll
#print axioms gapInterior
#print axioms ScheduledSourcedChart.scalarGeometry_of_nonnegative

end Hilbert16.CleanRoom.Route
