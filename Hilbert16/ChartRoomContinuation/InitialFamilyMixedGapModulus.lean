import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialCommonGapRatio
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedLogFloors
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # A common logarithm-gap modulus on the forward chart ranges -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The selected chart paths have one gap-ratio modulus on the prescribed
forward ranges, uniformly over their bounded real backgrounds.
Source: `02-flags.tex:636–697` and `04-calculus.tex:46–57`. -/
theorem initialFamily_mixed_gap_modulus_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {θ M : ℝ} (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j)
    (backgroundCap : 0 ≤ M) {C : ℝ} (constant : 0 ≤ C) (p : ℕ) :
    ∃ (error : VanishingModulus) (U : ℝ),
      ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
        (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
        FollowsFreeRules P → (∀ j, |P.referenceBackground u j| ≤ M) →
        ∀ j l, j < l → gapRatio C p (P.referenceLog j u - P.referenceLog l u) ≤ error.value u := by
  let admissible (u g : ℝ) :=
    ∃ (i : ι) (P : FreePath F) (j l : Fin m),
      P.start < u ∧ (A.test i).workingAnchor - R.backstep < u ∧
      P.freeLog = (A.test i).path.freeLog ∧ FollowsFreeRules P ∧
      (∀ s, |P.referenceBackground u s| ≤ M) ∧ j < l ∧
      g = P.referenceLog j u - P.referenceLog l u
  have floors (floor : ℝ) : ∃ U : ℝ, ∀ u g, U ≤ u → admissible u g → floor ≤ g := by
    obtain ⟨U, bounds⟩ := initialFamily_mixed_log_floors_exists A saturated θPositive angles backgroundCap floor
    refine ⟨U, ?_⟩
    rintro u g late ⟨i, P, j, l, past, oldCut, freeLog, rules, backgrounds, order, rfl⟩
    exact (bounds i P u late past oldCut freeLog rules backgrounds).2 j l order
  obtain ⟨error, U, ratio⟩ := initialCommon_gapRatio_exists admissible floors constant p
  exact ⟨error, U, fun i P u late past oldCut freeLog rules backgrounds j l order =>
    ratio u _ late ⟨i, P, j, l, past, oldCut, freeLog, rules, backgrounds, order, rfl⟩⟩

#print axioms initialFamily_mixed_gap_modulus_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
