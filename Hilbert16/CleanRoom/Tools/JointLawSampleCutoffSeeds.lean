import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
/-! # Cutoff determinations on the matched interpolated input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.Seed

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {T : PacketTest F n b R} {U : PacketTest F n b W}

/-- A locally represented independent jet can be read on a new path
with the same value at the sample and the same retained determination.
Source: 04-calculus.tex:90–109,141–158,223–241,695–713. -/
theorem along_covers_of_matched_input {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input target : ℂ → ComplexSpace d} (old : LiftedEvaluation g D input)
    {z : ℂ} (held : z ∈ D) (matched : input z = target z) (continuous : ContinuousAt target z)
    {mark : Tag} (sameMark : old.lift = mark) :
    z ∈ domain g target mark ∧ ∀ word, (along g target mark).jet word z = old.jet word z := by
  obtain ⟨r, jets⟩ := old.sample_representative held
  let actual : RepresentativeAt g mark (target z) :=
    ⟨r.representative, matched ▸ r.contains, r.same_lift.trans sameMark⟩
  exact ⟨mem_domain continuous actual, fun word => (along_jet _ _ _ continuous actual word).trans
    ((congrArg (complexIndependentJet word (g.value r.representative)) matched.symm).trans
      (jets word).symm)⟩

/-- Read the old cutoff marks along the interpolated independent input.
Each cutoff is evaluated on the open domain of actual representatives
at its retained mark. The flag backgrounds and logarithms are those of
the new test.
Source: 04-calculus.tex:95–109,115–118,223–241,695–713. -/
def cutoffSeedsOnMatchedInput (fresh : PacketFlagEvaluation C U) (old : PacketEvaluation C T) :
    PacketFlagEvaluation C U :=
  { fresh with
    cutoffDomain := fun c => domain (C.cutoff c) U.input (old.cutoff c).lift
    cutoff := fun c => along (C.cutoff c) U.input (old.cutoff c).lift }

/-- Matching the independent input at a complex sample carries its
actual retained cutoff representative and all its ambient jets to the
interpolated seed. Equal functions with equal old marks keep that
agreement on the new seed.
Source: 04-calculus.tex:95–109,115–118,223–241,695–713. -/
theorem cutoffSeedsOnMatchedInput_covers (fresh : PacketFlagEvaluation C U) (old : PacketEvaluation C T)
    (c : C.Cutoff) {z : ℂ} (held : z ∈ old.cutoffDomain c)
    (input : T.input z = U.input z) (ordinary : z ∈ U.ordinary.domain) (path : z ∈ U.path.domain) :
    z ∈ (cutoffSeedsOnMatchedInput fresh old).cutoffDomain c ∧
      ∀ word, ((cutoffSeedsOnMatchedInput fresh old).cutoff c).jet word z = (old.cutoff c).jet word z :=
  along_covers_of_matched_input (old.cutoff c) held input (U.input_continuousOn.continuousAt
    ((U.ordinary.domain_open.inter U.path.domain_open).mem_nhds ⟨ordinary, path⟩)) rfl

/-- Read the retained cutoff evaluations on the actual independent
input of the selected reply, keeping the reply's raw and flag data.
Source: 04-calculus.tex:95–109,115–118,223–241,695–713. -/
def evaluationWithMatchedCutoffs (new : PacketEvaluation C U) (old : PacketEvaluation C T) :
    PacketEvaluation C U :=
  let seed := cutoffSeedsOnMatchedInput new.flag old
  { new with cutoffDomain := seed.cutoffDomain, cutoff := seed.cutoff }

#print axioms along_covers_of_matched_input
#print axioms cutoffSeedsOnMatchedInput_covers
#print axioms evaluationWithMatchedCutoffs

end Hilbert16.CleanRoom.JointGrowth
