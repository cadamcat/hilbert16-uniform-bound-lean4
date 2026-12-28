import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.ComparisonThin
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessComparisons
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessJacobian
import Hilbert16.CleanRoom.ThicknessLayout
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial thickness bounds from the lower calculation

Use the assembled center projection and the exact equation in the
first ordinary variable. The lower inverse determines the initial
loss. The source exponent and both sets of inverse powers are chosen
before the requested accuracy and the actual formula stores.
Source: `05-elimination.tex:233–245,319–352,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order oldOrder budget pw cnt exponent : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ} {ρ : ℕ → ℝ}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space D.m} {old : Powers}
  {dim : I.k = O.k} {u : ℝ}

set_option maxHeartbeats 1500000 in
theorem compared.thickness_initial (calculus : Packages.FormulaPacketClosure source)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (thick : R.mode.fresh = 1) (stored : V.StoredStart) (chron : R.Chronological V)
    (thin : R.thinAt dim V.earlier time u ρ pw)
    (hits : C.Hits) (bounds : L.Bounds (ρ ∘ R.referenceIndex) oldOrder old none)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (scale : ∀ i, R.referenceTransverse i = ρ (R.referenceIndex i) ^ exponent)
    (depth : old.inverseJacobian + exponent + 2 ≤ budget) (order : ℕ) :
    ∃ M : Layout V e r, R.keepsAt M time ∧ M.perm = thicknessOrder thick p ∧
      M.records = R.liftSlots L.records ∧ M.exogenous = R.liftSlots L.exogenous ∧
      M.Bounds (V.hitScale ρ) (max order 1)
        (Layout.comparisonPowers (max order 1) pw (old.inverseJacobian + exponent)) none := by
  have aligned := row.final_anchor
  have data := row
  obtain ⟨retain, clock, strict, index, keep, _, _, lim, units, slots, _⟩ := data
  obtain ⟨_, _, _, room, _⟩ := slots
  obtain ⟨_, _, fresh, equation⟩ := thin
  let M := thicknessLayout thick retain keep stored.last chron
  have jac := row.thickness_jacobian (M := M) (accuracy := old.inverseJacobian + exponent + 1)
    calculus thick rfl (fun _ => rfl) equation hits bounds unit scale
    (Nat.lt_succ_self _) (by omega)
  have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
    filter_upwards [aligned] with i hi
    exact M.assemble_anchor_of_free i (R.start_free_of_tracking V retain clock hits p i (time i) (index i) hi)
  exact ⟨M, thicknessLayout_keeps thick retain keep stored.last chron strict index,
    rfl, rfl, rfl, jac.comparison center room lim units (max order 1)⟩

#print axioms compared.thickness_initial

end Hilbert16.CleanRoom.LiftRequest
