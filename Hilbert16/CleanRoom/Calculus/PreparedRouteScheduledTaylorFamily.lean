import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoreBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorOperand
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Taylor polynomials of a finite collection of operands -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

namespace ScheduledTaylorOperand

variable {ι : Type} [Finite ι] (f : ι → ScheduledTaylorOperand D ν)

/-- A common growth profile for all the designated monomials
and slots. This profile precedes any request for output accuracy.
Source: `05-elimination.tex:264–281,307–332`. -/
def profile (j : ℕ) : ℕ := by
  letI := Fintype.ofFinite ι
  exact Finset.univ.sup (fun i => (f i).loss j)

theorem loss_le (i : ι) (j : ℕ) : (f i).loss j ≤ profile f j := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact Finset.le_sup (f := fun l => (f l).loss j) (Finset.mem_univ i)

/-- The finite list of all ambient polynomials, with one depth
for each operand, is stored before imposing the transverse solve.
Source: `05-elimination.tex:264–281,295–317`. -/
theorem prepare (formation : ScheduledPreparedFormationOn source)
    (safe : ∀ i, ∀ γ ∈ (f i).base.Monomials, 0 ≤ exponentOfCoordinates D.m γ)
    (axis : Fin D.n) (budget : ℕ) :
    ∃ (t : ℕ) (v : Fin t → Space (D.n+D.k) → ℝ) (index : ι → Fin t),
      Nonempty (ScheduledBatch D.chain v) ∧
      ∀ i, v (index i) = reverseTaylor (Fin.castAdd D.k axis)
        ((f i).depth budget) (value D.slots (f i).base) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let g (j : Fin (Fintype.card ι)) := f (e.symm j)
  obtain ⟨S⟩ := formation.store_taylors D.chain (fun j => (g j).base)
    (fun j => (g j).valid) (fun j => (g j).bounded_base) (fun j => safe (e.symm j)) axis (fun j => (g j).depth budget)
  refine ⟨_, _, e, ⟨S⟩, ?_⟩
  intro i
  simp only [g, Equiv.symm_apply_apply]

variable (S : ScheduledBatch D.chain v)
  (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r) (index : ι → Fin t)

theorem comparisons (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
    (axis : Fin D.n) (center : D.b axis = 0)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
    (budget : ℕ) (operand : ∀ i, v (index i) = reverseTaylor (Fin.castAdd D.k axis)
      ((f i).depth budget) (value D.slots (f i).base)) (i : ι) :
    let formula : PacketFormula (G.result.d+1) G.result.n G.result.m G.result.k :=
      ((f i).carried S G (index i)).formula
    let centered := (f i).target ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map
    Stage.wellFormed G.result.slots G.result.anchors formula ∧
    ∀ j a, j + a ≤ budget →
      G.result.Compares (S.widthExponent G) j a (value G.result.slots formula) centered ∧
      G.result.Grows (S.widthExponent G) j (profile f j) centered := by
  intro formula centered
  obtain ⟨valid, bounds⟩ := (f i).estimates S G (index i) formation uncut form strict axis
    center coordinate budget (operand i)
  refine ⟨valid, ?_⟩
  intro j a le
  obtain ⟨near, grow⟩ := bounds j a le
  refine ⟨near, ?_⟩
  intro s z p hz hs power
  have good := G.uncut (S.uncut uncut)
  have small := (good.monomial_zero (S.width_pos G strict)).comp (hz.tendsto_source hs)
  exact (grow hz hs power).of_le le_rfl (loss_le f i j)
    ((small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨Real.exp_pos _, h⟩)

#print axioms loss_le
#print axioms prepare
#print axioms comparisons

end ScheduledTaylorOperand
end Hilbert16.CleanRoom.Route
