import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.LogWidthRequest
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PairedPromotionStage
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionOperand
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The next promotion of a finite replay

Read the old multiplier, its correction and its residual path
at the first store of the change. The relative approximation
uses the charged old monomial. The new multiplier is inserted
before the signed equation.
Source: `05-elimination.tex:103–115,233–245,254–269,283–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r t d l B N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {a : Space l} {orig : Promotion l J.m J.k} {v₀ : Option (PacketFormula d (l + 1) J.m J.k)}
  {powers : Powers}

set_option maxHeartbeats 4400000 in
theorem assignedPrefix.promotion (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate powers N)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (hc : C.changes[t]? = some (.promotion d a orig v₀))
    (pw order accuracy small : ℕ) :
    ∃ required ≥ small, R.assignedPrefix pw (B + B) order accuracy t required →
      R.assignedPrefix pw (B + B) order accuracy (t + 1) small := by
  let out := max 2 (max small (order + accuracy))
  let used := out + pw + (B + B) + 7
  have large : 2 ≤ out := le_max_left _ _
  have need : small ≤ out := le_trans (le_max_left _ _) (le_max_right _ _)
  have fit : order + accuracy ≤ out := le_trans (le_max_right _ _) (le_max_right _ _)
  have ref : out + pw + 3 ≤ used := by unfold used; omega
  have ord : out + (B + B + 4) + 3 ≤ used := by unfold used; omega
  have valid := moderate.1.2.2.1
  have origin := Segment.positions_of_valid valid hc
  obtain ⟨q, mem, w, u, prior, before, store, same, _, exponent, coeff, _, corr, form, charge⟩ :=
    Segment.promotion_operand hc (valid t _ hc)
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have index := (C.boundaries_mono lt.le).2.trans_eq C.structuralIndex_last
  obtain ⟨required, le, step⟩ := log_width_calculation calculus moderate low index mem w
    orig.constant u prior corr form store charge pw order accuracy (readingBudget pw (B + B) used)
  have high := readingBudget.ge pw (B + B) used
  refine ⟨required, by omega, ?_⟩
  rintro ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, atStep⟩
  rw [← before] at atStep
  obtain ⟨old, after, p, proj, prev⟩ := atStep
  obtain ⟨v, g, regW, charged, calls, equal, factor, corrected, values, relative, uses⟩ := step le_rfl prev
  exact (assignedPrefix.promotion_stage calculus hc origin before.symm w same exponent u coeff
    large fit ref ord le lift paired tests prev v regW equal g factor corrected charged calls values
    relative uses).weaken need

#print axioms assignedPrefix.promotion

end Hilbert16.CleanRoom.LiftRequest
