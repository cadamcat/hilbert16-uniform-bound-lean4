import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.CleanRoom.Calculus.ScheduledJetEdges
import Hilbert16.CleanRoom.Calculus.ScheduledJetEstimates
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledPointGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledSlabInput
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPoints
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The general interior estimate for a fixed differentiated word

At the first band no mixed term occurs. At every later band use
the same two contour estimates and a safe left column chosen a
fixed distance before the column of the estimate. The real weight
is recovered after applying the comparison to its holomorphic lift.
Source: `03-separation.tex:149–172,435–499,1199–1209,1335–1374`,
`04-calculus.tex:46–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {c : CoreConfiguration D S room words} {far : RateThreshold m}
  {s : Bool} {j node : Fin m} {lead : ℝ} {w : List (ComplexDerivativeSlot (n + k))}

set_option maxHeartbeats 3200000 in
theorem JetWeight.interior (W : JetWeight F node) (common : CommonFar c.A far)
    (within : TerminalStripMode.familyWithin .bounded c.A)
    (short : (D.plan c.Q).working.safeIntervalLength ≤ 1) (empty : [] ∈ (D.plan c.Q).working.derivatives)
    (retained : j ≤ node) (hw : w ∈ c.request'.derivatives) (lead0 : 0 ≤ lead)
    (gaps : ZeroPrefixGapsOn c.request' c.O (fun i z => lead ≤ familyLead c.A i z))
    (points : ∀ l, l ≤ node → UniformOnPaid c far lead s l (fun i => W.cost (c.O.evaluation i) s l w))
    (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, s, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (past : ∀ q, lead + bandDelay ≤ familyLead c.A (i q) (z q)) (η : ℝ) (tol : 0 < η) :
    ∀ᶠ q in atTop, W.cost (c.O.evaluation (i q)) s j w (z q) ≤ η := by
  rcases Nat.eq_zero_or_pos j.val with first | positive
  · obtain ⟨d, paid⟩ := points j retained η tol
    have nonneg : 0 ≤ bandDelay := by unfold bandDelay; linarith [bandSpan_pos]
    refine (eventually_ge_atTop d).mono fun q hq => paid (i q) (z q) (inside q)
      (rateGapLevelThreshold_ready_mono (by exact_mod_cast hq) (ready q))
      ((le_add_of_nonneg_right nonneg).trans (past q)) ?_
    exact Or.inr (Or.inr fun l before => by omega)
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have next : p.val + 1 = j.val := by dsimp [p]; omega
  let δ := η / Real.exp |W.power| / (2 * Real.exp 2 + 1)
  have δ0 : 0 < δ := by unfold δ; positivity
  obtain ⟨_, edges⟩ := W.edgeEstimates common retained next gaps points hw δ0
  obtain ⟨_, _, _, est⟩ := W.bandEstimates c.O c.rateGap retained (c.working.2.2.1 hw)
    (c.labels s j) (c.coefficients true)
  obtain ⟨controls, control⟩ : ∃ K : FamilyControls m, c.A.WithinWindowControls K := within
  obtain ⟨H, named, read⟩ := est.inside c.rateGap D.regime control.explicit short empty next δ0 lead0 edges
  obtain ⟨L, cl, time⟩ := bandClockThreshold c.O.family 0
  have eventual (M : RateThreshold m) (name : CommonFar c.A M) :
      ∀ᶠ q in atTop, M.Ready (c.A.test (i q)).path (z q).re := by
    obtain ⟨r, upper⟩ := exists_level_ready (F := F) name
    exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop r).mono fun q hq => upper _ hq _ _ (ready q)
  filter_upwards [eventual H named, eventual L cl] with q r l
  have point := (inside q).1
  have clock := time (i q) _ ((c.O.family.test (i q)).geometry.commonStart_lt_of_mem_room point.1)
    ((c.O.ready_iff _ _ _).mpr l)
  have h := read (i q) (z q) point (inside q).2.1 r (past q)
  refine (W.error_compare _ w retained point.1 clock.accurate.le).2.trans
    ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_)
  unfold δ
  rw [mul_div_cancel₀ _ (by positivity : 2 * Real.exp 2 + 1 ≠ 0), mul_div_cancel₀ _ (Real.exp_pos _).ne']

#print axioms JetWeight.interior

end Hilbert16.CleanRoom.Route
