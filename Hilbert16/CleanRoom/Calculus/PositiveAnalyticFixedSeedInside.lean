import Hilbert16.CleanRoom.Calculus.PreparedBoundedPointLift
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Calculus.PreparedWindowTerminal
import Hilbert16.CleanRoom.Calculus.BoundedWordStrips
/-! # Derivative companions of one bounded sample -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The point sampler uses only the chosen root request and its
history admission. -/
abbrev PreparedBoundedPointLiftOn (R : PacketRequest m n k b)
    (admits : ControlledHistoryFamily D R → Prop) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∃ (jets : ℕ) (side width : ℝ) (θ : Fin m → ℝ), (∀ j, 0 < θ j) ∧
  ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
    (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ R.ordinary.smaller →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → D.carrier.Carries A →
    (∀ i, lift i = mark (A.test i).path.freeLog) →
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
    (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧ admits S ∧
      ClockValuesAtMost S.family.threshold 0 ∧ BoundedTestStrips S.family.test ∧ WithinControls S.family K H side ∧
      (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
        (z (ψ q))

namespace OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "WindowHistories" => (P.windowTrackedHistories service regime within)

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
