import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveFreeFixed
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetInterior
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledPointGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledPointLimits
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # The three interior estimates from the finite comparisons

The terminal coefficient controls the ordinary jets once their
difference tends to zero. A free slot eliminates this coefficient
and the holomorphic weight gives decay for each real exponent.
The same delay works for both conclusions and all tolerances.
Source: `03-separation.tex:149–172,1199–1209,1335–1374`,
`04-calculus.tex:46–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {c : CoreConfiguration D S room words} {Dc : DerivativeChain C hm} {far : RateThreshold m}
  {G Lf Lc : ℝ}

set_option maxHeartbeats 4200000 in
theorem PointComparison.complete (comp : PointComparison c Dc far G Lf)
    (common : CommonFar c.A far) (within : TerminalStripMode.familyWithin .bounded c.A)
    (short : (D.plan c.Q).working.safeIntervalLength ≤ 1) (empty : [] ∈ (D.plan c.Q).working.derivatives)
    (lead0 : 0 ≤ Lf)
    {L : ℕ} {U : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc L U)
    (hL : wordBound c.request' ≤ L) (sub : room ⊆ U)
    (limits : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc)
    {a : ℝ} (ha : 0 < a)
    (free : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a) Lf Lc) :
    InsideBoundSequences c.request' c.O (Lf + bandDelay) ∧
      InsideLimitSequences c.request' c.O (Lf + bandDelay) ∧
      InsideFreeSequences c.request' c.O (Lf + bandDelay) := by
  have ordinary (w) (hw : w ∈ c.request'.derivatives) (ord : OrdinaryDerivativeWord w)
      (s : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
      (inside : ∀ q, InsidePoint c.O far (i q, s, j) (z q))
      (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
      (past : ∀ q, Lf + bandDelay ≤ familyLead c.A (i q) (z q)) (η : ℝ) (tol : 0 < η) :
      ∀ᶠ q in atTop, ‖ordinaryDifference c s j w (i q) (z q)‖ ≤ η := by
    let W := JetWeight.ordinary F j
    have points (l : Fin m) (_ : l ≤ j) :
        UniformOnPaid c far Lf s l (fun i => W.cost (c.O.evaluation i) s l w) := by
      simpa only [UniformOnPaid, W, JetWeight.ordinary, JetWeight.cost, zero_mul, Real.exp_zero, one_mul, ordinaryDifference,
        jetError, terminalJet] using comp.uniformOrdinary coeffs hL sub limits hw ord s l
    simpa only [W, JetWeight.ordinary, JetWeight.cost, zero_mul, Real.exp_zero, one_mul,
      jetError, terminalJet, ordinaryDifference] using
      W.interior common within short empty le_rfl hw lead0 comp.gaps points i z inside ready past η tol
  refine ⟨c.insideBoundSequences_of_subseq common ?_, insideLimitSequences_of_subseq common ?_,
    c.insideFreeSequences_of_subseq common ?_⟩
  · intro w hw ord s j i z inside ready past
    obtain ⟨B, _, term⟩ := terminalJet_bound C (c.coefficients true) w
    refine ⟨id, strictMono_id, 1 + B, ?_⟩
    filter_upwards [ordinary w hw ord s j i z inside ready past 1 one_pos] with q bound
    exact (norm_le_norm_sub_add _ (terminalJet C (c.O.family.test (i q)) w (z q))).trans
      (add_le_add bound (term _ _ _ _ (inside q).1.1))
  · intro w hw ord s j i z inside ready past
    refine ⟨id, strictMono_id, tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
    · exact Eventually.of_forall fun q => ha.trans_le (norm_nonneg _)
    · exact (ordinary w hw ord s j i z inside ready past _ (half_pos hb)).mono
        fun q hq => hq.trans_lt (half_lt_self hb)
  · intro w hw l first s j i z inside ready past
    refine ⟨id, strictMono_id, fun weight η tol => ?_⟩
    let W := JetWeight.free F l weight
    have points (r : Fin m) (hr : r ≤ F.freeNode l) :
        UniformOnPaid c far Lf s r (fun i => W.cost (c.O.evaluation i) s r w) := by
      simpa only [UniformOnPaid, W, JetWeight.free, JetWeight.cost, JetWeight.free_terminal_zero _ first, freeCost] using
        comp.uniformFree ha free hw first s r hr weight
    simpa only [W, JetWeight.free, JetWeight.cost, JetWeight.free_terminal_zero _ first, id_eq] using
      W.interior common within short empty (inside 0).1 hw lead0 comp.gaps points i z
        (fun q => (inside q).2) ready past η tol

#print axioms PointComparison.complete

end Hilbert16.CleanRoom.Route
