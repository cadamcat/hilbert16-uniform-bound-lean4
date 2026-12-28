import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GrowthRequest
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Side weights of a joint analytic demand -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.PacketCalculus Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (Q : Fin s → PacketRequest M N K c)
  (R : PacketRequest M N K c) (r : ℕ)

def growthCost (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
    (Q : Fin s → PacketRequest M N K c)
    (R : PacketRequest M N K c) (r : ℕ) (i : Fin s) :=
  (laws i).choose.uniform_forward_anchors.growthBound (H.growthRequest ok adm laws Q R r)

/-- Read the costs on the fixed finite list before choosing
the side weight. This increase leaves the list unchanged.
Source: `03-separation.tex:91–112`, `04-calculus.tex:245–313,632–652`. -/
def sideDemand (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
    (Q : Fin s → PacketRequest M N K c)
    (R : PacketRequest M N K c) (r : ℕ) (η : ℝ) :=
  (H.growthRequest ok adm laws Q R r).raiseSideWeight
    (∑ i, |2 * (|H.growthCost ok adm laws Q R r i| + 1) / (η / 2)|)

theorem sideDemand_growth (η : ℝ) :
    (H.growthRequest ok adm laws Q R r).GrowthExtension (H.sideDemand ok adm laws Q R r η) :=
  PacketRequest.growthExtension_raiseSideWeight _ _

theorem sideDemand_refines (η : ℝ) :
    (H.analyticDemand ok adm laws R r).working.Refines (H.sideDemand ok adm laws Q R r η) :=
  (H.growthRequest_extends ok adm laws Q R r).refines.trans
    (H.sideDemand_growth ok adm laws Q R r η).refines

theorem sideDemand_weight (η : ℝ) (i : Fin s) :
    2 * (|H.growthCost ok adm laws Q R r i| + 1) / (η / 2) ≤
      (H.sideDemand ok adm laws Q R r η).minimumSideWeight := by
  let val (j) := 2 * (|H.growthCost ok adm laws Q R r j| + 1) / (η / 2)
  exact (le_abs_self (val i)).trans ((Finset.single_le_sum (f := fun j => |val j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _))

theorem sideDemand_order (η : ℝ) :
    jetWords (N+K) r ⊆ (H.sideDemand ok adm laws Q R r η).derivatives :=
  fun w hw => H.demand_word ok adm laws R w (mem_jetWords.mp hw)

#print axioms sideDemand
#print axioms sideDemand_refines
#print axioms sideDemand_weight
#print axioms sideDemand_order

end Hilbert16.CleanRoom.RawStack
