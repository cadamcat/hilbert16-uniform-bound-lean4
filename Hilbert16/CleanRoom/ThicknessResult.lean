import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ComparisonThin
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerComparison
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessComparisons
import Hilbert16.CleanRoom.ThicknessInitial
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The common inverse and comparison powers of a thickness lift

The order, the old inverse loss, the comparison power and the
thickness exponent determine the output powers. For a particular
accuracy, choose the order of the finite comparison before doing
the replay. No separate layout or inverse estimate on its endpoint
is required.
Source: `05-elimination.tex:233–252,319–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order oldOrder budget pw cnt exponent precision threshold : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ} {ρ : ℕ → ℝ}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space D.m} {old : Powers}
  {dim : I.k = O.k}

def initialPowers (old : Powers) (order pw exponent : ℕ) :=
  Layout.comparisonPowers (max order 1) pw (old.inverseJacobian + exponent)

def outputPowers (old : Powers) (order pw exponent : ℕ) :=
  Layout.correctionPowers order pw (initialPowers old order pw exponent)

def requiredBudget (old : Powers) (order pw exponent precision : ℕ) :=
  max (max (old.inverseJacobian + exponent + 2) (old.inverseJacobian + precision + 2))
    (order + (comparisonPower old (initialPowers old order pw exponent)
      (outputPowers old order pw exponent) pw precision + 1))

set_option maxHeartbeats 1500000 in
theorem thickness_result (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u t) (regular : L.Regular)
    (earlier : L.Bounds (ρ ∘ R.referenceIndex) oldOrder old none)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (scale : ∀ i, R.referenceTransverse i = ρ (R.referenceIndex i) ^ exponent)
    (room : old.inverseJacobian < pw)
    (reads : R.Calibrated → V.InitialReadings)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (stored : V.StoredStart)
    (init : I.Earlier O) (thin : R.thinAt dim V.earlier time (u 0) ρ pw)
    (ordered : R.orderedThrough V C.changes.length)
    (paired : R.pairedThrough V O ρ pw order precision C.changes.length)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (depth : requiredBudget old order pw exponent precision ≤ budget) (threshold : ℕ) :
    Reached source fun Z =>
      ∃ (B : Segment X I Z) (N : Layout B e r),
        E.Earlier Z ∧ R.keeps N ∧ N.records = R.liftSlots L.records ∧
        N.exogenous = R.liftSlots L.exogenous ∧
        R.finalSelection V B O ρ pw ∧
        R.Comparisons B ρ (fun _ => pw) (fun _ => pw) order precision ∧
        R.Tubes B ρ (fun _ => pw) (fun _ => pw) order precision ∧
        (∀ i c, B.changes[i]? = some c → B.validChange i c) ∧
        B.StoredStart ∧ R.lowerRecords N ρ pw pw precision ∧
        N.Bounds (B.hitScale ρ) order (outputPowers old order pw exponent) none ∧
        R.correction N ρ old (outputPowers old order pw exponent) threshold precision := by
  have thick : R.mode.fresh = 1 := by rw [mode]; rfl
  obtain ⟨first, last⟩ := max_le_iff.mp depth
  obtain ⟨first, columns⟩ := max_le_iff.mp first
  obtain ⟨M, layout, perm, records, extra, bounds⟩ :=
    row.thickness_initial calculus thick stored ordered.finish thin regular.1 earlier unit scale first order
  have lower := row.lower_records thick perm
    (fun j => congrArg (fun g : Fin r ↪ Fin (I.n + I.k) => g j) records)
    regular.1 earlier room columns
  rw [← records, ← extra]
  exact thickness_comparisons (order := order) (threshold := threshold) calculus mode layout regular
    earlier reads valid stored (le_max_right _ _) bounds lower Layout.comparisonPowers_source.le
    Layout.comparisonPowers_image init thin ordered paired row last

#print axioms initialPowers
#print axioms outputPowers
#print axioms requiredBudget
#print axioms thickness_result

end Hilbert16.CleanRoom.LiftRequest
