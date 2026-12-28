import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The recorded analytic argument germs of a fixed calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E)

open Classical in
/-- The nonidentity sites determine their own finite list of
argument profiles on both signs at each structural stage.
Source: `05-elimination.tex:408–423,660–668`. -/
def recorded (a : ℕ) : List AnalyticProfile :=
  ((C.sites a).filter (fun t => decide (¬ t.identityCall))).filterMap AnalyticSite.profile

def RecordedSignatures (a : ℕ) : Prop := AnalyticSite.signatures (C.sites a) (C.recorded a)

theorem records_calls_of_sites (sites : C.AdmittedSites) (a : ℕ) : AnalyticSite.signatures (C.sites a) (C.recorded a) := by
  classical
  constructor
  · intro profile hp
    obtain ⟨t,inList,same⟩ := List.mem_filterMap.mp hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp inList).1
    exact ⟨j,same⟩
  · intro t ht
    by_cases id : t.identityCall
    · exact .inl id
    obtain ⟨profile,same⟩ := Option.isSome_iff_exists.mp (sites a t ht).1
    exact .inr ⟨profile,List.mem_filterMap.mpr
      ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true id⟩,same⟩,same⟩

/-- Profile agreement after comparing the structural list, germs and generated factors. -/
abbrev AgreesIff (D : PrefixData I) : Prop :=
  D.agrees C ↔ C.shape = D.shape ∧
    (∀ a, C.equations a = D.equations a) ∧
    (∀ a, AnalyticSite.signatures (C.sites a) (D.arguments a)) ∧
    ∀ γ ∈ Factors.inventory I.F I.instructions C.changes, Factors.generated D.generators γ

/-- Admission supplies both the profile and ordinary room for every compared site.
Source: `05-elimination.tex:408–423,462–493,660–673`. -/
theorem agrees_iff_of_sites (sites : C.AdmittedSites) (D : PrefixData I) : C.AgreesIff D := by
  constructor
  · rintro ⟨shape,eqs,args,_,factors⟩
    exact ⟨shape,eqs,args,factors⟩
  · rintro ⟨shape,eqs,args,factors⟩
    exact ⟨shape,eqs,args,sites,factors⟩

#print axioms records_calls_of_sites
#print axioms agrees_iff_of_sites

end Hilbert16.CleanRoom.Segment
