import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
/-! # Exact packet evaluations on retained subrooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Set
open private alignedInputEvaluation alignedInputEvaluation_lift alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T U : PacketTest F n b R}

/-- The original evaluation on genuinely smaller owner regions keeps its
raw domains, ambient jets, cutoff germs and both kinds of lift. The
readiness threshold still uses the same numerical path data.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,95–109,141–158. -/
def PacketEvaluation.onRetainedSubroomsWithValues (E : PacketEvaluation C T)
    (input : T.input = U.input)
    (ready : ∀ (H : RateThreshold m) u, H.Ready U.path u ↔ H.Ready T.path u)
    (start : T.workingAnchor ≤ U.workingAnchor)
    (rooms : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (owner : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (background : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (T.geometry.determination sign j).background z l = (U.geometry.determination sign j).background z l)
    (log : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (T.geometry.determination sign j).logarithm l z = (U.geometry.determination sign j).logarithm l z) :
    PacketEvaluation C U := by
  let flag := PacketFlagEvaluation.onRetainedSubroomsWithValues E.flag input rooms background log
  have admitted (sign : Bool) (j : Fin m) (r : PacketRegion) :
      U.admittedRegion E.coverageThreshold sign j r ⊆ T.admittedRegion E.coverageThreshold sign j r :=
    PacketTest.admittedRegion_mono (owner sign j r) (sub_le_sub_right start _) (fun u h => (ready E.coverageThreshold u).mp h)
  apply flag.extend
  exact {
    domain := E.domain
    domain_open := E.domain_open
    raw := fun sign a => alignedInputEvaluation input (E.raw sign a) Subset.rfl
    coverageThreshold := E.coverageThreshold
    coverage_ready := E.coverage_ready.mono (fun u h => (ready E.coverageThreshold u).mpr h)
    requested_band := fun sign j a held => (admitted sign j .band).trans (E.requested_band sign j a held)
    raw_lift := fun sign j a => (alignedInputEvaluation_lift input _ _).trans (E.raw_lift sign j a)
    backgroundRawDomain := E.backgroundRawDomain
    backgroundRawDomain_open := E.backgroundRawDomain_open
    backgroundRaw := fun l sign a => alignedInputEvaluation input (E.backgroundRaw l sign a) Subset.rfl
    backgroundRaw_lift := fun l sign j a =>
      (alignedInputEvaluation_lift input _ _).trans (E.backgroundRaw_lift l sign j a)
    terminalLift := E.terminalLift
    raw_terminal_lift := fun sign a =>
      (alignedInputEvaluation_lift input _ _).trans (E.raw_terminal_lift sign a)
    backgroundRaw_terminal_lift := fun l sign a =>
      (alignedInputEvaluation_lift input _ _).trans (E.backgroundRaw_terminal_lift l sign a)
    background_zero_prefix := fun l sign j => (rooms sign j).trans (E.background_zero_prefix l sign j)
    background_zero_value := fun l sign j word z hz => by
      change (alignedInputEvaluation input (E.backgroundRaw l sign ⟨j.castSucc, 0⟩) Subset.rfl).jet word z =
        (alignedInputEvaluation input (E.background sign j l) (rooms sign j)).jet word z
      rw [alignedInputEvaluation_jet, alignedInputEvaluation_jet]
      exact E.background_zero_value l sign j word z (rooms sign j hz)
    requested_domains := fun u held owned => by
      have h := E.requested_domains u held owned
      cases hu : u.backgroundNode with
      | none =>
        rw [hu] at h
        exact (admitted u.sign u.owner u.region).trans h
      | some l =>
        rw [hu] at h
        exact (admitted u.sign u.owner u.region).trans h }

/-- The same evaluation when the determination functions have been
copied throughout the plane.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,95–158. -/
def PacketEvaluation.onRetainedSubrooms (E : PacketEvaluation C T)
    (input : T.input = U.input) (path : T.path = U.path) (start : T.workingAnchor ≤ U.workingAnchor)
    (rooms : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (owner : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (background : ∀ sign j l z,
      (T.geometry.determination sign j).background z l = (U.geometry.determination sign j).background z l)
    (log : ∀ sign j l z,
      (T.geometry.determination sign j).logarithm l z = (U.geometry.determination sign j).logarithm l z) :
    PacketEvaluation C U :=
  PacketEvaluation.onRetainedSubroomsWithValues E input (fun _ _ => by rw [path]) start rooms owner
    (fun s j l z _ => background s j l z) (fun s j l z _ => log s j l z)

#print axioms PacketEvaluation.onRetainedSubroomsWithValues
#print axioms PacketEvaluation.onRetainedSubrooms

end Hilbert16.CleanRoom
