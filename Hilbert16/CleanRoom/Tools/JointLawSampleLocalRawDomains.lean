import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UnionLiftedEvaluation
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.SampleDomain
import Hilbert16.CleanRoom.Tools.JointLawRetainedNativeRawCoverage
/-! # Local raw evaluations on the actual sample input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.Seed

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

private def evaluationWithExtendedBackgroundRawDomains (E : PacketEvaluation C T)
    (localDomain : Fin m → Bool → PacketLabel m → Set ℂ)
    (opened : ∀ l sign a, IsOpen (localDomain l sign a))
    (localEval : ∀ l sign a, LiftedEvaluation ((C.backgroundAtlas l).raw sign a) (localDomain l sign a) T.input)
    (same : ∀ l sign a, (E.backgroundRaw l sign a).lift = (localEval l sign a).lift) :
    PacketEvaluation C T :=
  { E with
    backgroundRawDomain := fun l sign label => E.backgroundRawDomain l sign label ∪ localDomain l sign label
    backgroundRawDomain_open := fun l sign label =>
      (E.backgroundRawDomain_open l sign label).union (opened l sign label)
    backgroundRaw := fun l sign label => (E.backgroundRaw l sign label).unionAtSameLift (localEval l sign label)
      (E.backgroundRawDomain_open l sign label) (opened l sign label) (same l sign label)
    backgroundRaw_lift := E.backgroundRaw_lift
    backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
    background_zero_prefix := fun l sign j _ hz => Or.inl (E.background_zero_prefix l sign j hz)
    background_zero_value := fun l sign j word z hz => by
      have old := (E.backgroundRaw l sign ⟨j.castSucc, 0⟩).unionAtSameLift_left (localEval l sign ⟨j.castSucc, 0⟩)
        (E.backgroundRawDomain_open l sign ⟨j.castSucc, 0⟩) (opened l sign ⟨j.castSucc, 0⟩) (same l sign ⟨j.castSucc, 0⟩)
        (E.background_zero_prefix l sign j hz) word
      exact old.trans (E.background_zero_value l sign j word z hz)
    requested_domains := by
      intro u present owned
      have old := E.requested_domains u present owned
      cases h : u.backgroundNode with
      | none => simpa only [h] using old
      | some l =>
          rw [h] at old
          exact fun _ hz => Or.inl (old hz) }

/-- Enlarge the background raw domains using their actual open local
representatives at the chosen response marks. Existing background jets
and coverage of all requested regions agree at their old points.
Source: 04-calculus.tex:90–109,141–158,223–241,337–354,695–713. -/
def evaluationWithLocalBackgroundRawDomains (E : PacketEvaluation C T) : PacketEvaluation C T :=
  evaluationWithExtendedBackgroundRawDomains E
    (fun l sign a => domain ((C.backgroundAtlas l).raw sign a) T.input (E.backgroundRaw l sign a).lift)
    (fun l sign a => domain_open ((C.backgroundAtlas l).raw sign a) T.input (E.backgroundRaw l sign a).lift)
    (fun l sign a => along ((C.backgroundAtlas l).raw sign a) T.input (E.backgroundRaw l sign a).lift)
    (fun _ _ _ => rfl)

/-- Read both families of raw evaluations wherever their actual reply
marks have local representatives along the selected input.
Source: 04-calculus.tex:90–109,141–158,223–241,337–354,695–713. -/
def evaluationWithLocalRawDomains (E : PacketEvaluation C T) : PacketEvaluation C T :=
  evaluationWithExtendedRawDomains (evaluationWithLocalBackgroundRawDomains E)
    (fun sign label => domain (C.raw sign label) T.input (E.raw sign label).lift)
    (fun sign label => domain_open (C.raw sign label) T.input (E.raw sign label).lift)
    (fun sign label => along (C.raw sign label) T.input (E.raw sign label).lift)
    (fun _ _ => rfl)

theorem evaluationWithLocalRawDomains_raw (E : PacketEvaluation C T) (sign : Bool) (label : PacketLabel m)
    {z : ℂ} (continuous : ContinuousAt T.input z)
    (r : RepresentativeAt (C.raw sign label) (E.raw sign label).lift (T.input z)) :
    z ∈ (evaluationWithLocalRawDomains E).domain sign label :=
  Or.inr (mem_domain continuous r)

theorem evaluationWithLocalRawDomains_backgroundRaw (E : PacketEvaluation C T)
    (l : Fin m) (sign : Bool) (label : PacketLabel m) {z : ℂ} (continuous : ContinuousAt T.input z)
    (r : RepresentativeAt ((C.backgroundAtlas l).raw sign label) (E.backgroundRaw l sign label).lift (T.input z)) :
    z ∈ (evaluationWithLocalRawDomains E).backgroundRawDomain l sign label :=
  Or.inr (mem_domain continuous r)

#print axioms evaluationWithLocalBackgroundRawDomains
#print axioms evaluationWithLocalRawDomains
#print axioms evaluationWithLocalRawDomains_raw
#print axioms evaluationWithLocalRawDomains_backgroundRaw

end Hilbert16.CleanRoom.JointGrowth
