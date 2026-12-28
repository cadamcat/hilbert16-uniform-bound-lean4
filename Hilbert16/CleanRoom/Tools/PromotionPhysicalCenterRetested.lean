import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedRetestedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The original physical center on the retained reference clock

The selected active chart determines which physical reference
records are used. Reanchor the original and the matched parent
on that same clock, retaining exact original physical hits and
the actual normalized derivative prefix. Source:
`05-elimination.tex:710–748,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {I : Endpoint origin.prepared} (p : Retention Q.Z I) {s : ℕ → ℕ}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected active lower calculation has a matching physical
parent at the original desired transverse input. Both immediate
sections retain the exact selected old and active lower fields,
and the original physical parent has its complete derivative axis
and exact original hits. -/
theorem physical_reference_of_retested_lower (chron : p.chronological s)
    (primitive : ∃ (g : Retention Q.Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (reference : ℕ → ℕ) (href : StrictMono reference) :
    ∃ (H : Q.PhysicalCenter) (v : ℕ → ℕ) (G D : Endpoint origin.prepared)
      (sd : SectionOf G D) (g : Retention H.ambient G),
      PhysicalCenter.HasAxis Q H ∧ StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧
      H.selection = s ∘ v ∧ I.SelectedFields D v ∧ g.LiteralStart id ∧ p.sameInsertion g ∧
      (g.ordinary (Fin.cast H.zeroSection.1.symm (Fin.last H.lower.n))).val = D.n ∧
      (∀ a, G.anchors.point a sd.transverseIndex = Q.w (s (v a))) ∧
      ∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (sec : SectionOf U K)
        (R : Segment U U G) (tail : List Instruction),
        I.instructions = K.instructions ++ tail ∧ (∀ i ∈ tail, i = .select) ∧
        U.SameCalculatedFields G ∧ G.instructions = U.instructions ++ [.select,.select,.adjust] ∧ HEq (U.inputAt G R.earlier) (id : Space (U.n+U.k) → Space (U.n+U.k)) ∧
        U.indexAt G R.earlier = U.indexAt I (sec.2.2.2.1.trans before) ∘ v ∧
        ∀ a, HEq (G.anchors.point a) (Function.update (U.inputAt I (sec.2.2.2.1.trans before) (I.anchors.point (v a))) sec.transverseIndex (Q.w (s (v a)))) := by
  have positive : 0 < Q.r := by have := Q.large; omega
  exact Q.center.1.physical_reference_of_retested_lower positive p chron primitive reference href

#print axioms physical_reference_of_retested_lower

end Hilbert16.CleanRoom.InductionCases.PromotionCall
