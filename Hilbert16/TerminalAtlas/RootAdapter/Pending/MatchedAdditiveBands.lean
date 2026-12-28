import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ExtractBridge
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditivePrefactors
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
/-! # The bands of the additive prefix domains on a refined chart

The leading nodes of the clocks are retained nodes. So the bands of the
additive construction change at the retained cut only.
Source: `06-additive.tex:1211–1335`, `04-calculus.tex:95–109,1107–1124`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {node : Fin m ↪o Fin M}

section Domains

variable {R : PrimitiveRetest A A'} (rows : AdditiveRows hmodel A A' R.oldNode) {j J : ℕ}
  (cut : ∀ i : Fin m, i.val < j ↔ (R.oldNode i).val < J)

include rows cut

/-- The band conditions change at the retained cut. -/
theorem outerBand_retest :
    J ≤ flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A')) ↔
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel A)) := by
  rw [rows.outerRow]
  exact firstIndex_extendRow_cut R.oldNode (outerLead_coeff_pos_local hmodel A).1 j J cut

theorem innerBands_retest {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression 0 = .primary r) (new : A'.clockExpression 0 = .primary r') :
    (J ≤ (primaryLead (A'.primary r')).val ↔ j ≤ (primaryLead (A.primary r)).val) ∧
    (J ≤ flagFirstIndex (F'.coefficient (primaryLead (A'.primary r'))) ↔
      j ≤ flagFirstIndex (F.coefficient (primaryLead (A.primary r)))) ∧
    (J ≤ min (primaryLead (A'.primary r')).val
        (flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A') -
          F'.coefficient (primaryLead (A'.primary r')))) ↔
      j ≤ min (primaryLead (A.primary r)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel A) -
          F.coefficient (primaryLead (A.primary r))))) := by
  have lead : J ≤ (primaryLead (A'.primary r')).val ↔ j ≤ (primaryLead (A.primary r)).val := by
    rw [(rows.inner r r' old new).1]
    simpa only [not_lt] using ((cut (primaryLead (A.primary r))).not).symm
  refine ⟨lead, ?_, ?_⟩
  · rw [rows.innerRow old new]
    exact firstIndex_extendRow_cut R.oldNode
      (dependent_coeff_pos_local (primaryLead_not_free_local (A.primary r))).1 j J cut
  · rw [le_min_iff, le_min_iff, lead, rows.outerRow, rows.innerRow old new, ← map_sub]
    exact and_congr_right fun _ => firstIndex_extendRow_cut R.oldNode
      (inner_retirement_order_local hmodel A old).2.1 j J cut

end Domains

end Hilbert16.AdditiveA
