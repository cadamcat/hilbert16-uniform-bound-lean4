import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
/-! # Joint responses from a common numerical frame -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {R W : PacketRequest m n k b} {ι : Type}
  {A T : ControlledPacketTests F b W ι}
  {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)}
  {E : ∀ e i, PacketEvaluation (Y e).core (T.test i)}

/-- A response whose input comparisons are rates and gaps serves forward
targets and has numerical source losses on its actual output evaluation.
Source: 04-calculus.tex:59–77,110–122. -/
theorem response_forward_of_rate_family {K : PacketCore Tag F n b}
    {initial : ∀ i, PacketFlagEvaluation K (A.test i)} (O : FlagPacketResponse A initial)
    (rates : CommonFar A A.threshold) :
    ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O := by
  have outputRates : CommonFar O.family O.family.threshold := by
    intro d hd
    obtain ⟨c, hc, same⟩ := O.family_threshold_expressions d hd
    rw [same]
    exact rates c hc
  have responseRates : CommonFar A O.threshold := by
    intro d hd
    obtain ⟨c, hc, same⟩ := O.threshold_expressions d hd
    rw [same]
    exact rates c hc
  have boundsRates : CommonFar O.family O.bounds.threshold := by
    intro d hd
    obtain ⟨c, hc, same⟩ := O.bounds.threshold_expressions d hd
    rw [same]
    exact outputRates c hc
  obtain ⟨H, numerical, targets⟩ :=
    Hilbert16.CleanRoom.FlagPacketResponse.at_rate_thresholds O responseRates boundsRates
  exact ⟨H, numerical, targets, numericalSourceLosses_of_rate_family O.evaluation O.bounds outputRates⟩

end Hilbert16.CleanRoom.JointGrowth
