import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The stage calculation under a replacement of installed root data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Replace the installed data without changing the root field's determination. -/
def replaceInstalledDatum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (data : PacketData P.core)
    (paths : PacketPathSupply P.core data) : RealPacketField Tag F n b where
  core := P.core
  data := data
  path_supply := paths
  value := P.value
  analytic := P.analytic
  actual := P.actual

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  (certificate : RootCertificate P A) (D : PacketData P.core) (S : PacketPathSupply P.core D)

/-- The actual root formula and its test laws are observations of its
core and real value, so they survive a replacement of installed data.
Source: `04-calculus.tex:34–42,95–109,663–694`. -/
theorem rootCertificate_replaceInstalledDatum (certificate : RootCertificate P A)
    (D : PacketData P.core) (S : PacketPathSupply P.core D) :
    RootCertificate (replaceInstalledDatum P D S) A := by
  obtain ⟨laws, coords, seq, identity, increasing, anchors, frame, count, formula, shifts, occurrences, built, values, tests⟩ := certificate
  exact ⟨⟨laws.forward, laws.uniform⟩, coords, seq,
    ⟨identity.domain, identity.scales, identity.backgrounds, identity.covered⟩,
    increasing, anchors, frame, count, formula, shifts, occurrences, built, values, tests⟩

section Origin

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : RealPacketField Tag F n b} {anchorsX : PacketRegimeWitness X.core}

/-- The starting real field is prepared from the core's computed law
at the same original or retested anchor.
Source: `04-calculus.tex:663–694,1109–1124`. -/
def Origin.replaceRootDatum (O : Origin certificate X anchorsX) :
    Origin (rootCertificate_replaceInstalledDatum certificate D S) X anchorsX := by
  cases O with
  | initial positive record => exact .initial positive record
  | expanded positive flag free keep ok =>
    exact Origin.expanded (source := rootCertificate_replaceInstalledDatum certificate D S)
      positive flag free keep ok

theorem Origin.replaceRootDatum_free (O : Origin certificate X anchorsX) :
    (O.replaceRootDatum certificate D S).oldFree = O.oldFree := by
  cases O <;> rfl

end Origin

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Rebuild the same chronological history after replacing the starting
field's installed data. Each step retains its own calculated output,
actual anchors, and the original free-coordinate embedding.
Source: `04-calculus.tex:185–241,1107–1137`, `05-elimination.tex:48–58,254–269`. -/
def StageChain.replaceRootDatum {free : Fin k₀ ↪o Fin k} (H : StageChain certificate free Y B) :
    StageChain (rootCertificate_replaceInstalledDatum certificate D S) free Y B := by
  induction H with
  | start O same =>
    exact .start (O.replaceRootDatum certificate D S) (same.trans (O.replaceRootDatum_free certificate D S).symm)
  | absorb _ ready f admissible ok pos can ih => exact .absorb ih ready f admissible ok pos can
  | move _ move ok points ih => exact .move ih move ok points
  | implicit _ indices ready reg ok seq strict along ih => exact .implicit ih indices ready reg ok seq strict along
  | adjust _ offset small fixed ok ih => exact .adjust ih offset small fixed ok
  | narrow _ U W h points ih => exact .narrow ih U W h points
  | subsequence _ seq strict ih => exact .subsequence ih seq strict

def StageHistory.replaceRootDatum (H : StageHistory certificate Y B) :
    StageHistory (rootCertificate_replaceInstalledDatum certificate D S) Y B :=
  ⟨H.oldFree, H.chain.replaceRootDatum certificate D S⟩

#print axioms StageHistory.replaceRootDatum

end Hilbert16.CleanRoom
