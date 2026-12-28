import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshTypes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PairedPromotionFinish
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The independent coordinates for a paired promotion

The two consecutive stores leave the independent inputs fixed.
Read the last ordinary coordinate from the actual solve and pad
the log remainder only at the retained positions.
Source: `05-elimination.tex:103–115,254–269,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B depth small used budget offset t d l : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {a : Space l}
  {time slot : ℕ → ℕ} {dim : I.k = O.k} {proj : CommonInputs J I 1}
  {V : Segment X I E} {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh}

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.promotion_stage (calculus : Packages.FormulaPacketClosure source)
    {orig : Promotion l J.m J.k} {prior : Option (PacketFormula d (l + 1) J.m J.k)}
    (hc : C.changes[t]? = some (.promotion d a orig prior))
    (origin : ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (InputPlace.residual orig.residual))
    (before : C.stage t = U)
    (w : StageWidth U)
    (same : Instruction.absorb w.formula = .absorb (orig.width.corrected prior).formula)
    (exponent : HEq w.exponent orig.exponent)
    (u : Space U.n) (coeff : HEq u orig.remainder)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (paid : readingBudget pw B used ≤ budget)
    (lift : R.liftedThrough V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThrough V O slot pw order accuracy offset t)
    (tests : R.testsThrough V O pw order accuracy offset t)
    (prev : R.assignedAt V.earlier V.sameFree old after p proj time slot pw B budget depth)
    (v : StageWidth E) (reg : v.Regular E) (equal : HEq v.exponent w.exponent)
    (g : E.Expression)
    (factor : v.unit = .mul (.logUnit orig.constant (PacketFormula.pad p.ordinary u)) g)
    (corrected : Correction E (some g))
    (charged : R.coveredFormula v.formula)
    (calls : R.carriesPromotion V.earlier w.formula v.formula (PacketFormula.pad p.ordinary u))
    (values : R.pairedValues V.earlier V.sameFree p pw B (readingBudget pw B used)
      (w.current U) (v.current E))
    (relative : ∀ {P : Endpoint source} (F : Segment X I P), R.continuation F E pw →
      R.relative F p R.ambientReferenceTransverse pw order accuracy
        (w.current U) v.exponent v.unit)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuation F E pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ U.d, σ l = slot l) →
        R.matchedFormula F σ pw order accuracy p w.formula v.formula
          {γ | γ ∈ (w.formula.exposed U.instructions).exponents ∧
            exponentOfCoordinates U.m γ < 0}) :
    R.assignedPrefix pw B order accuracy (t + 1) small := by
  obtain ⟨count, base⟩ := Segment.promotion_origin hc
  rw [before] at count base
  obtain ⟨bW, count', base'⟩ := p.last_origin prev.row.2.2.1 count base
  obtain ⟨TU, MU, KU, dU, GU, YU, BU, HU, eqU⟩ := U.present count base
  obtain ⟨TW, MW, KW, dW, GW, YW, BW, HW, eqW⟩ := E.present count' base'
  subst eqU
  subst eqW
  obtain rfl := eq_of_heq coeff
  exact assignedPrefix.promotion_finish calculus HU HW hc origin before w same exponent enough fit ref ord
    paid lift paired tests prev v reg equal g factor corrected charged calls values relative uses

#print axioms assignedPrefix.promotion_stage

end Hilbert16.CleanRoom.LiftRequest
