import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The profile of one finite lift

For a single calculation take its actual equation tuples, argument
germs and monomial charges. The derivative tests at independent trial
points admit zero loss because the fields are positive there.
A family with varying Taylor depths needs a separate common list.
Source: `05-elimination.tex:233–245,264–281,408–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E) (powers : ℕ → Powers) (records extra : ℕ → List (Fin (I.n + I.k)))

open Classical in
def singleProfile : PrefixData I where
  shape := C.shape
  equations := C.equations
  arguments := C.recorded
  generators := (Factors.inventory I.F I.instructions C.changes).toFinset
  powers := powers
  trial _ := 0
  graphDerivative _ _ := 0
  regularInverse _ := 0
  recordOrder := records
  exogenousOrder := extra

def SingleProfileAgrees : Prop := (C.singleProfile powers records extra).agrees C

theorem singleProfile_agrees_of_sites (sites : C.AdmittedSites) : (C.singleProfile powers records extra).agrees C := by
  classical
  refine (C.agrees_iff_of_sites sites _).mpr ⟨rfl, fun _ => rfl, C.records_calls_of_sites sites, ?_⟩
  intro γ h
  exact AddSubmonoid.subset_closure (List.mem_toFinset.mpr h)

theorem singleProfile_generators {ρ : ℕ → ℝ} (charges : C.chargesAtHits ρ) :
    C.GeneratorsAt E ρ (C.singleProfile powers records extra) := by
  classical
  have self : E.Earlier E := Or.inl rfl
  refine ⟨self, C.sameFlag, fun γ h => ?_⟩
  have result := charges γ (List.mem_toFinset.mp h)
  rw [← C.scale_at_suffix self C.sameFlag] at result
  exact result

#print axioms singleProfile
#print axioms singleProfile_agrees_of_sites
#print axioms singleProfile_generators

end Hilbert16.CleanRoom.Segment
