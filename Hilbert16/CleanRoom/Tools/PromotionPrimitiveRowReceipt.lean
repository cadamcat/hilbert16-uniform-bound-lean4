import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed primitive row model of the actual retest

The new ordinary inputs are passive before any of the old
calculation is repeated. For the selected realization the same
specified row models are tested at its actual primitive first
chart. Source: `04-calculus.tex:1121–1133,05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J G : Endpoint source} (R : FloorPlan I)

set_option backward.isDefEq.respectTransparency false in
/-- The selected root certificate gives the prescribed row model
at every earlier parent sharing that primitive chart and preserving
the added passive block. -/
theorem primitive_rows_on_parent (receipt : R.PrimitiveRowsAtStart J)
    (same : G.first = J.first)
    (keep : ∀ q ∈ G.path, KeepsFirst (R.extension.ordinaryCount-I.n) q.instruction)
    (i : Fin R.extension.scaleCount) (fresh : i ∉ range R.extension.oldNode)
    (dep : i ∉ range R.extension.signature.freeNode) :
    ∃ (f : Space (R.extension.ordinaryCount-I.n) → ℝ), AnalyticAt ℝ f 0 ∧
      (∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
        R.extension.flag.backgroundValue i (Fin.append u z) = f (additions R.extension u)) ∧
      EndRow G (R.extension.ordinaryCount-I.n) f i.val := by
  obtain ⟨U,N,d,c,Z,D,H,first,size,rows⟩ := receipt
  obtain ⟨f,an,values,g,ag,agree,actual,_⟩ := rows i fresh dep
  have start : EndRow H.endpoint (R.extension.ordinaryCount-I.n) f i.val := by
    intro l hl _
    obtain rfl : l = i := Fin.ext hl
    refine ⟨size ▸ Nat.sub_le N I.first.n,fun W => ?_⟩
    filter_upwards [W.ordinary_converges.eventually agree] with a ha
    exact (actual _ (W.admissible a)).trans ha
  have first' : G.history.chain.endpoint.first = H.endpoint := same.trans first
  exact ⟨f,an,values,StageChain.rows_kept G.history.chain keep (first' ▸ start)⟩

/-- The receipt is supplied by the actual primitive chosen by a
permitted realization, when its retest uses that primitive. -/
theorem primitive_rows_at_actual_start
    {U : Type} {N d : ℕ} {c : Space N}
    {Z : Fin (d+1) → RealPacketField U R.extension.signature N c}
    {D : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z D)
    (first : J.first = H.endpoint) (size : N-I.first.n = R.extension.ordinaryCount-I.n)
    (rows : R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N I.first.n)) :
    R.PrimitiveRowsAtStart J :=
  ⟨U,N,d,c,Z,D,H,first,size,rows⟩

#print axioms primitive_rows_on_parent
#print axioms primitive_rows_at_actual_start

end Hilbert16.CleanRoom.FloorPlan
