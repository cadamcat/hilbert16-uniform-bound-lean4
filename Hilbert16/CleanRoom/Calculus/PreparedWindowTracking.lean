import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ScalarRateReply
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
/-! # Exact tracking of bounded ordinary strips

The members keep their ordinary strip and marked free paths when the
threshold is restricted to rate and gap comparisons. The same compact
box is valid on every selected tail.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near U : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {W : PacketRequest m n k b} {ι : Type}

/-- The selected compact strip fits a larger neighbourhood as well. -/
theorem WindowTrackedFamily.mono {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (held : WindowTrackedFamily V near growth A E)
    (inside : near ⊆ U) : WindowTrackedFamily V U growth A E := by
  obtain ⟨O, box, whole, refs, compact, fits, range, ordinary, started, slow⟩ := held.strips
  exact ⟨⟨O, box, whole, refs, compact, fits.trans inside, range, ordinary, started, slow⟩,
    held.explicit, held.angular, held.taylor, held.lifts, held.power, held.labels⟩

/-- Read the selected scalar on the rate and gap thresholds of its
bounded strip while preserving every marked test. -/
theorem WindowTrackedFamily.exists_evaluation_on_rates (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (held : WindowTrackedFamily V near growth A E) :
    ∃ (E' : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds (rateFamily A) E'),
      WindowTrackedFamily V near growth (rateFamily A) E' ∧ (∀ i, (E' i).lift = (E i).lift) ∧
      CommonFar A B.threshold := by
  obtain ⟨O, box, whole, refs, compact, fits, range, ordinary, started, slow⟩ := held.strips
  obtain ⟨p, low, high, powers⟩ := held.power
  have carried : V.carrier.Carries (rateFamily A) := V.carrier_carries.mpr
    ⟨fun i => (held.explicit i).rulesTo, fun i => (powers i).trans_le high, refs, held.taylor⟩
  obtain ⟨E', B, same, labels, rates⟩ :=
    ScalarAnswers.exists_evaluation_on_carried_rates P a held.angular carried (fun i => (E i).flag)
  exact ⟨E', B, ⟨⟨O, box, whole, refs, compact, fits, range, ordinary, started, slow⟩,
    held.explicit, held.angular, held.taylor, fun i => (same i).trans (held.lifts i),
    ⟨p, low, high, powers⟩, labels⟩, same, rates⟩

#print axioms WindowTrackedFamily.mono
#print axioms WindowTrackedFamily.exists_evaluation_on_rates

end Hilbert16.CleanRoom.JointGrowth
