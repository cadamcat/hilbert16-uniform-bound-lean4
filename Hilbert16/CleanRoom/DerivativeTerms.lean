import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.IndependentDerivatives.Assembly
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The finite operands of the differentiated raw atlas -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def AtlasTerms (C : PacketCore T F n b) (A : PacketAtlas T F n b) : Prop :=
  ∀ sign (j : Fin (m + 1)) (α : Space j.val), HasTerms C sign j (A.raw sign ⟨j,α⟩)

namespace AtlasTerms

variable {C : PacketCore T F n b} {V : PacketAtlas T F n b}

theorem scalar (C : PacketCore T F n b) : AtlasTerms C C.toPacketAtlas :=
  fun _ _ α => HasTerms.scalar α

theorem background (C : PacketCore T F n b) (i : Fin m) : AtlasTerms C (C.backgroundAtlas i) :=
  fun _ _ α => HasTerms.background i α

theorem restrict (h : AtlasTerms C V) (p : Fin m) (π : Space p.val)
    (sign : Bool) (j : Fin (m + 1)) (α : Space j.val) :
    HasTerms C sign j ((prefixFamily V p π).raw sign ⟨j,α⟩) := by
  simp only [prefixFamily]
  split
  · exact h sign j α
  · exact HasTerms.constant 0

theorem weighted (h : AtlasTerms C V) (p : Fin m) (π : Space p.val) (q : Fin m)
    (sign : Bool) (j : Fin (m + 1)) (α : Space j.val) :
    HasTerms C sign j ((weightFamily V p π q).raw sign ⟨j,α⟩) := by
  simp only [weightFamily]
  split
  · exact (HasTerms.constant _).mul (h sign j α)
  · exact HasTerms.constant 0

theorem slot_term (h : AtlasTerms C V) (slot : ComplexDerivativeSlot (n+k))
    (sign : Bool) (j : Fin (m + 1)) (α : Space j.val) :
    HasTerms C sign j (derivSlotTerm V slot sign ⟨j,α⟩) := by
  unfold derivSlotTerm
  split
  · exact (h sign j α).jet [slot]
  · exact HasTerms.constant 0

/-- Differentiate the original raw first. For each earlier band,
the weighted lower coefficients and the corresponding symbol
coefficients contribute a finite collision fiber at the same
depth. Source: `04-calculus.tex:245–268,356–402`. -/
theorem derivative (h : AtlasTerms C V) {S : Fin m → PacketAtlas T F n b}
    (terms : ∀ i, AtlasTerms C (S i)) (p : Fin m) (π : Space p.val)
    (slot : ComplexDerivativeSlot (n+k)) (sign : Bool)
    (j : Fin (m + 1)) (α : Space j.val) :
    HasTerms C sign j (derivRaw V S p π slot sign ⟨j,α⟩) := by
  have main := h.slot_term slot sign j α
  unfold derivRaw
  split
  · exact main
  apply main.add
  unfold mixedRaw
  generalize ((bandsFrom p).toList.filter fun q => q.val < j.val) = indices
  induction indices with
  | nil => exact HasTerms.constant 0
  | cons i rest ih =>
    rw [List.foldr_cons]
    exact (HasTerms.product _ _ α (h.weighted p π i sign j)
      ((terms i).restrict i 0 sign j)).add ih

end AtlasTerms

/-- At either complex coordinate select the actual packet of
the mixed derivative construction on the chart's owning tails.
Only the real slot is used in real formula interpretation.
Source: `04-calculus.tex:95–109,185–205,356–402`. -/
def complexDerivative (C : PacketCore T F n b) (law : ComplexDatumLaw C)
    (i : ComplexDerivativeSlot (n+k)) : PacketCore T F n b :=
  (Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained C law.choose i).choose.core

theorem complexDerivative_raw (C : PacketCore T F n b) (law : ComplexDatumLaw C)
    (i : ComplexDerivativeSlot (n+k)) (sign : Bool) (α : PacketLabel m) :
    (complexDerivative C law i).raw sign α =
      derivRaw C.toPacketAtlas (fun j => (symbols C law j i).atlas) C.firstBand 0 i sign α := by
  let receipt := Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained C law.choose i
  have built := receipt.choose_spec.choose_spec
  exact (congrArg (fun K : PacketCore T F n b => K.raw sign α) built.2.1).trans
    (built.1.mixed sign α)

theorem derivative_terms (C : PacketCore T F n b) (law : ComplexDatumLaw C)
    (i : ComplexDerivativeSlot (n + k))
    (terms : ∀ j, AtlasTerms C (symbols C law j i).atlas) :
    AtlasTerms C (complexDerivative C law i).toPacketAtlas := by
  intro sign j α
  rw [complexDerivative_raw]
  exact (AtlasTerms.scalar C).derivative (S := fun q => (symbols C law q i).atlas)
    terms C.firstBand 0 i sign j α

#print axioms derivative_terms

end Hilbert16.CleanRoom.Calculation
