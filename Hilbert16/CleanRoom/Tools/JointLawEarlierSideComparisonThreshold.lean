import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ScaleThreshold
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawEarlierSideSlopePayment
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # The common comparison threshold on the original band rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.Calculation Hilbert16.CleanRoom.RateFamilyPreparation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- One threshold on the old family pays the own logarithm floor,
the cosine at the old good contour, the nonfinal later scales and
the final side interval's vertical drop.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147. -/
theorem earlierSideComparison_threshold (A : ControlledPacketTests F b R ι) :
    ∃ H, CommonFar A H ∧ ∀ i sign u, (A.test i).geometry.commonStart < u → H.Ready (A.test i).path u →
      (∀ j, Real.exp 6 + 11 ≤ (A.test i).path.referenceLog j u) ∧
      (∀ j, (A.test i).geometry.epsilon j / (A.test i).path.rate j u ≤ 1 / 2) ∧
      (∀ j l z, j ≤ l → z ∈ ((A.test i).geometry.room sign j).domain → z.re = u →
        2 ≤ (((A.test i).geometry.determination sign j).scale l z).re) ∧
      ∀ j, 2 ≤ (Real.exp ((A.test i).path.referenceLog j u - 1) * (A.test i).path.rate j u / 8) *
        (((A.test i).geometry.room sign j).sideWidth u / 2) := by
  have ordinary := ordinaryRoomGrowth_nil_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let numeric := rateGapInput A ⟨[]⟩ CommonFar.nil ordinary
  obtain ⟨scaleCut, scaleNames, scales⟩ := room_later_scale_threshold numeric 2
  have names : CommonFar numeric numeric.threshold := rateGapInput_rates A CommonFar.nil ordinary
  let N := A.bufferBound + 1
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let floor := max (Real.exp 6 + 11) (max (32 * Real.exp 1 * A.commonBound) (M + M * (M + 1) * M))
  let logs : List (RateExpression m × ℝ) := List.ofFn (fun j => (.logarithm j, floor))
  let speeds : List (RateExpression m × ℝ) := List.ofFn (fun j => (.speed j, 2 * R.maximumJoinEpsilon j))
  let H : RateThreshold m := ⟨(scaleCut.comparisons ++ logs) ++ speeds⟩
  refine ⟨H, ?_, ?_⟩
  · intro e held
    rcases List.mem_append.mp held with initial | speed
    · rcases List.mem_append.mp initial with scale | log
      · obtain ⟨t, ht, eq⟩ := scaleNames e scale
        rw [eq]
        exact names t ht
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp log
        exact .inl ⟨j, rfl⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp speed
      exact .inr (.inl ⟨j, rfl⟩)
  intro i sign u past ready
  let T := A.test i
  let G := T.geometry
  have log (j : Fin m) : floor ≤ T.path.referenceLog j u := ready (.logarithm j, floor)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have start (j : Fin m) : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
  refine ⟨fun j => (le_max_left _ _).trans (log j), ?_, ?_, ?_⟩
  · intro j
    have speed : 2 * R.maximumJoinEpsilon j ≤ T.path.rate j u := ready (.speed j, 2 * R.maximumJoinEpsilon j)
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    apply (div_le_iff₀ (G.rates_positive sign j u (start j))).mpr
    linarith [T.join_epsilon_guard j]
  · intro j l z jl domain real
    exact scales i sign j l z jl domain (real.symm ▸ fun e h => ready e
      (List.mem_append_left _ (List.mem_append_left _ h)))
  · intro j
    exact finalSideSlope_pays_halfWidth G sign j u (start j) (A.geometry_bound i)
      ((A.buffer_bound i).trans (Nat.le_succ _))
      (((le_max_left _ _).trans (le_max_right _ _)).trans (log j))
      (((le_max_right _ _).trans (le_max_right _ _)).trans (log j))

#print axioms earlierSideComparison_threshold

end Hilbert16.CleanRoom.JointGrowth
