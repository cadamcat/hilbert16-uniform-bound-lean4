import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
/-! # The recorded profile of the same-field paired calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}

/-- A fixed profile for the exact replay takes its actual calculated
limiting equations and argument sites. The generators, record order
and all numerical powers are the old ones, since the instruction
list and named monomial stores are identical. -/
theorem paired_profile_data (calculus : Packages.FormulaPacketClosure source) (D : PrefixData I) (old : D.agrees B)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.FieldsAt I' x t)
    (changes : HEq C.changes B.changes)
    (names : HEq (Factors.named I'.m I'.instructions) (Factors.named I.m I.instructions)) :
    ∃ D' : PrefixData I', D'.agrees C ∧ HEq D'.generators D.generators ∧
      D'.powers = D.powers ∧ D'.trial = D.trial ∧ D'.graphDerivative = D.graphDerivative ∧
      D'.regularInverse = D.regularInverse ∧ HEq D'.recordOrder D.recordOrder ∧
      HEq D'.exogenousOrder D.exogenousOrder ∧ D'.shape.length = D.shape.length := by
  obtain ⟨W,H,rfl,_,_,_⟩ := ref
  let D' : PrefixData H.endpoint :=
    { shape := C.shape
      equations := C.equations
      arguments := C.recorded
      generators := D.generators
      powers := D.powers
      trial := D.trial
      graphDerivative := D.graphDerivative
      regularInverse := D.regularInverse
      recordOrder := D.recordOrder
      exogenousOrder := D.exogenousOrder }
  refine ⟨D',?_,HEq.rfl,rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,?_⟩
  · apply (C.agrees_iff_of_sites (C.admitted_sites_of_calculus calculus) D').mpr
    refine ⟨rfl,fun _ => rfl,C.records_calls_of_sites (C.admitted_sites_of_calculus calculus),?_⟩
    intro γ member
    change γ ∈ Factors.inventory I.F H.endpoint.instructions C.changes at member
    rw [eq_of_heq changes,Factors.inventory_named_congr I.F (eq_of_heq names)] at member
    exact old.2.2.2.2 γ member
  · change C.shape.length = D.shape.length
    rw [← old.1]
    unfold shape
    simp only [eq_of_heq changes]
    rfl

#print axioms paired_profile_data

end Hilbert16.CleanRoom.Segment
