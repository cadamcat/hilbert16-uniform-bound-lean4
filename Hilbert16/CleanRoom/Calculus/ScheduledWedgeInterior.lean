import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapFromJets
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledNonnegativeChildren
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFinish
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.FormalArray
/-! # Interior readings at the first and later stopping bands

For the ordinary comparison use the last band. For a free word
stop at the first differentiated free input. In either case one
threshold for the weighted difference gives the requested accuracy,
and the terminal jets supply the ordinary bound. There are no
intermediate bands in the one-band case.
Source: `03-separation.tex:1197–1209,1335–1374`,
`04-calculus.tex:197–205,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {node : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead delay : ℝ}

def JetWeight.ControlsInside (W : JetWeight F node) (O : FlagPacketResponse A seed)
    (w : List (ComplexDerivativeSlot (n + k))) (late : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ gate : RateThreshold m, CommonFar A gate ∧
    ∀ i s (j : Fin m), j ≤ node → ∀ z, z ∈ ((O.family.test i).geometry.room s j).belowSide →
      z ∉ ((O.family.test i).geometry.room s j).fringe → 0 ≤ signedHeight s z →
      gate.Ready (A.test i).path z.re → late ≤ familyLead A i z →
        W.cost (O.evaluation i) s j w z ≤ η

theorem JetWeight.controlsFirst (W : JetWeight F node) (regime : PacketRegimeWitness C)
    (rates : CommonFar A A.threshold) {hard : FamilyControls m} (within : A.WithinWindowControls hard)
    (short : R.safeIntervalLength ≤ 1) (first : node.val = 0)
    (stop : LastJetAt (n := n) F w node)
    (hw : w ∈ Q.derivatives) (pay : (gapInventory C Q).Refines R)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (lead0 : 0 ≤ lead)
    (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z)) :
    W.ControlsInside O w (lead + 2 * bandDelay) := by
  intro η tol
  obtain ⟨gate, common, bound⟩ := W.wedgeCost regime rates within.explicit short first stop hw
    pay.2.2.1 (fun s => gapInventory_labels pay s node) coeff presence lead0 gaps tol
  refine ⟨gate, common, fun i s j hj => ?_⟩
  have eq : j = node := Fin.ext (by omega)
  subst j
  exact bound i s

set_option maxHeartbeats 1800000 in
theorem insideOfControls (rates : CommonFar A A.threshold)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (estimates : ∀ (node : Fin m) (W : JetWeight F node) w, w ∈ Q.derivatives →
      LastJetAt (n := n) F w node → W.ControlsInside O w lead) :
    ZeroPrefixJetBoundsInside Q O lead ∧ ZeroPrefixJetLimitsInside Q O (some lead) ∧
      ZeroPrefixFreeDecayInside Q O (some lead) := by
  let last : Fin m := ⟨m - 1, by have := C.firstBand.isLt; omega⟩
  have finish : last.val + 1 = m := by have := C.firstBand.isLt; change m - 1 + 1 = m; omega
  have ordinary (w) (hw : w ∈ Q.derivatives) (η : ℝ) (tol : 0 < η) :
      ∃ gate : RateThreshold m, CommonFar A gate ∧
        ∀ i s (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) s j →
          z ∉ ((O.family.test i).geometry.room s j).fringe → 0 ≤ signedHeight s z →
          gate.Ready (A.test i).path z.re → lead ≤ familyLead A i z →
            ‖jetError (O.evaluation i) s j w z‖ ≤ η := by
    obtain ⟨gate, common, bound⟩ := estimates last (.ordinary F last) w hw (Or.inl finish) η tol
    refine ⟨gate, common, fun i s j z hit inside up ready late => ?_⟩
    simpa only [JetWeight.ordinary, JetWeight.cost, zero_mul, Real.exp_zero, one_mul] using
      bound i s j (Fin.le_def.mpr (by omega)) z hit inside up ready late
  refine ⟨zeroPrefixJetBoundsInside_of_sequences ?_, ⟨A.threshold, rates, ?_⟩, ⟨A.threshold, rates, ?_⟩⟩
  · refine ⟨A.threshold, rates, ?_⟩
    intro w hw _ x z inside ready late
    obtain ⟨B, _, bound⟩ := terminalJet_bound C coeff w
    obtain ⟨gate, common, limit⟩ := ordinary w hw 1 one_pos
    obtain ⟨d, paid⟩ := exists_level_ready (F := F) common
    refine ⟨1 + B, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with q hq
    have est := limit (x q).1 (x q).2.1 (x q).2.2 (z q) (inside q).1 (inside q).2.1
      (inside q).2.2.2 (paid _ hq _ _ (ready q)) (late q)
    exact (norm_le_norm_sub_add _ (terminalJet C (O.family.test (x q).1) w (z q))).trans
      (add_le_add est (bound _ _ _ _ (inside q).1.1))
  · intro w hw _ η tol
    obtain ⟨gate, common, bound⟩ := ordinary w hw η tol
    exact ⟨gate, (), common, fun i s j z hit inside up _ late ready => bound i s j z hit inside up ready late⟩
  · intro w hw l free weight η tol
    obtain ⟨gate, common, bound⟩ := estimates (F.freeNode l) (.free F l weight) w hw
      (Or.inr ⟨l, rfl, free⟩) η tol
    refine ⟨gate, (), common, fun i s j hj z hit inside up _ late ready => ?_⟩
    simpa only [JetWeight.free, JetWeight.cost, JetWeight.free_terminal_zero _ free] using
      bound i s j hj z hit inside up ready late

theorem gapInterior_one (regime : PacketRegimeWitness C) (one : m = 1) :
    GapInterior C (2 * bandDelay) := by
  intro Q R ι A seed O _ within rates short _ _ pay coeff presence lead lead0 gaps
  obtain ⟨_, hard⟩ := within
  exact insideOfControls rates (coeff true) fun node W _ hw stop =>
    W.controlsFirst regime rates hard short (by omega) stop hw pay (coeff true) presence lead0 gaps

theorem ScheduledSourcedChart.scalarGeometry_one {V : ServedChart C}
    {order : ℕ} {near : ℕ → Set (ComplexSpace n)} {Y : Fin v → FrameAtom C}
    (H : ScheduledSourcedChart V near order Y) (one : m = 1)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive) :
    ScalarGeometry V (Y e).core := by
  have clean : NonnegativeInnerChildren (Y e).core.tree := fun _ j before => by omega
  have delay : 0 ≤ 2 * bandDelay := by unfold bandDelay; linarith [bandSpan_pos]
  exact ⟨H.floors.gapsOfChildren H.shape e (H.datum e) positive (gapChildren_of_nonnegative clean)
    delay (gapInterior_one (H.datum e).regime one), fun h => (h clean).elim⟩

#print axioms JetWeight.controlsFirst
#print axioms insideOfControls
#print axioms gapInterior_one
#print axioms ScheduledSourcedChart.scalarGeometry_one

end Hilbert16.CleanRoom.Route
