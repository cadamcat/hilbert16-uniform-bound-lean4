import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Owning occurrences at a retained sample -/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R Q : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b Q}

/-- Every nonterminal occurrence is in the actual room of its raw
label. A predecessor's owning fringe lies in this room by overlap.
Source: 02-flags.tex:581–612; 04-calculus.tex:95–109,128–133,147–153. -/
theorem PacketTest.rawSampleOccurrence_iff (sign : Bool) (level : Fin (m + 1)) (z : ℂ) :
    T.RawSampleOccurrence sign level z ↔ level.val = m ∨
      ∃ j : Fin m, j.val = level.val ∧ z ∈ (T.geometry.room sign j).domain := by
  constructor
  · rintro (last | ⟨j, own | ⟨next, fringe⟩⟩)
    · exact Or.inl last
    · exact Or.inr ⟨j, own⟩
    · by_cases terminal : level.val = m
      · exact Or.inl terminal
      · have step : j.val + 1 < m := by omega
        exact Or.inr ⟨⟨j.val + 1, step⟩, next, T.geometry.fringe_overlap sign j step fringe⟩
  · rintro (last | ⟨j, own⟩)
    · exact Or.inl last
    · exact Or.inr ⟨j, Or.inl own⟩

/-- Containment of all rooms incident to the actual sample transports
its raw occurrence to the other test, independently of upper side
curves and working requests.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:95–109,223–241. -/
theorem PacketTest.RawSampleOccurrence.of_incident_bands {sign : Bool} {level : Fin (m + 1)}
    {z : ℂ} (occurrence : T.RawSampleOccurrence sign level z)
    (incident : ∀ s j, z ∈ (T.geometry.room s j).domain → z ∈ (U.geometry.room s j).domain) :
    U.RawSampleOccurrence sign level z := by
  rcases (PacketTest.rawSampleOccurrence_iff (T := T) sign level z).mp occurrence with
      last | ⟨j, own, inside⟩
  · exact Or.inl last
  · exact Or.inr ⟨j, Or.inl ⟨own, incident sign j inside⟩⟩

variable {Tag : Type} {C : PacketCore Tag F n b}

theorem PacketAtom.OccursAt.of_incident_bands {a : PacketAtom C} {z : ℂ}
    (occurrence : a.OccursAt T z)
    (incident : ∀ s j, z ∈ (T.geometry.room s j).domain → z ∈ (U.geometry.room s j).domain) :
    a.OccursAt U z := by
  cases a with
  | raw sign label | backgroundRaw _ sign label =>
    exact PacketTest.RawSampleOccurrence.of_incident_bands occurrence incident
  | background | logarithm | cutoff => trivial

#print axioms PacketTest.rawSampleOccurrence_iff
#print axioms PacketTest.RawSampleOccurrence.of_incident_bands
#print axioms PacketAtom.OccursAt.of_incident_bands
end Hilbert16.Blueprint
