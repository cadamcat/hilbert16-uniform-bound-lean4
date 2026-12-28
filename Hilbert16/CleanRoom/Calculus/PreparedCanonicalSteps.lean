import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.MatchedWindowCleanup
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
/-! # Canonical cleaned steps at prepared trial points

The cleaned estimate is read at the selected point of the owning
window. The earlier cut pays the lead, and the canonical truncation
supplies the terms of the step at the actual mark.
Source: `03-separation.tex:91–147`; `04-calculus.tex:42–77,494–537`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {V : PacketAtlas Tag F n b} {points : ι → ℂ} {owner : ι → Bool × Fin m}
  {mark next : ι → Bool → Fin m → Tag} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
  {Z : List (TransitionRequest m)} {d : ℕ} {lead K : ℝ} {H : RateThreshold m}

/-- Read the native cleaned formula after its lead on just the selected
points. The quantitative bound keeps the native owning scale. -/
theorem stepsPaidAt_of_prepared_canonical
    (zero : ∀ t ∈ Z, t.prefixValues = 0)
    (early : ∀ i, (A.test i).workingAnchor - R.backstep + lead < (points i).re)
    (read : ∀ i, ∀ t ∈ Z, owner i = (t.sign, t.band) →
      ClearPoint (A.test i) t.sign t.band (points i) →
      ((A.test i).geometry.room t.sign t.band).good (points i).re < signedHeight t.sign (points i) →
      (A.test i).workingAnchor - R.backstep + lead < (points i).re → ForwardTarget A H i (points i) →
      StepAt (V.raw t.sign ⟨t.band.castSucc, 0⟩) (fun a => V.raw t.sign (PacketLabel.child t.band 0 a))
        (log t.sign t.band) (keptTerms true (sourcePrefixTruncation V.tree t.sign t.band 0 t.budget).terms)
        (mark i t.sign t.band) (next i t.sign t.band) ((A.test i).input (points i)) d
        (K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band (points i)).re))) :
    StepsPaidAt A points owner mark next log V true Z d H K := by
  intro i t ht owned clear high ready
  let cut := sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget
  refine ⟨cut, fun a ha => ((cut.exact_terms a).mp ha).2, ?_⟩
  have step := read i t ht owned clear high (early i) ready
  have terms : cut.terms = (sourcePrefixTruncation V.tree t.sign t.band 0 t.budget).terms :=
    congrArg (fun values => (sourcePrefixTruncation V.tree t.sign t.band values t.budget).terms) (zero t ht)
  rw [terms]
  simpa only [zero t ht] using step

#print axioms stepsPaidAt_of_prepared_canonical

end Hilbert16.CleanRoom.Series
