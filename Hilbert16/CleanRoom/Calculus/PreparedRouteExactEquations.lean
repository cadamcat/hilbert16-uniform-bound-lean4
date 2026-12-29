import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.ZeroDimensional
/-! # Exact equations of the selected prepared branch -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- A field identically zero on its real room has zero formal data.
The leading comparison tests each nearby ordinary value at actual
targets. Source: `03-separation.tex:228–253`; `05-elimination.tex:687–690`. -/
theorem zero_data_of_vanishes_on_room {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (Q : RealPacketField Tag F n b) (law : Hilbert16.LocalElimination.ComplexDatumLaw Q.core)
    (W : PacketRegimeWitness Q.core) (zero : ∀ x ∈ Q.core.realDomain, Q.value x = 0) :
    Q.core.tree.array.IsZero := by
  by_contra nz
  obtain ⟨ν, ⟨sg, nonzero⟩, _, paired, limit⟩ := realLeadingSeparation law.choose nz
  obtain ⟨request, _, _, converge⟩ := limit (PacketRequest.nonempty m n k b).some
  let g := Q.core.coefficient true (exponentCoordinates m ν)
  let f := fun t : Space n => g.value (fun j => (t j : ℂ))
  have vanish : f =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [Target.nearby Q.core W request] with t available
    obtain ⟨s, _, targets, reads⟩ := available
    have norm (a : ℕ) : targets.normalizedValue ν a = 0 := by
      rw [Target.normalized (P := Q), zero _ (targets.point_admissible a), mul_zero, Complex.ofReal_zero]
    have coeff (a : ℕ) : targets.coefficientValue ν a = f t := by
      simp only [PacketTargets.coefficientValue, reads, Fin.append_left, g, f]
    have constant : Tendsto (fun _ : ℕ => -(f t)) atTop (𝓝 0) := by
      simpa only [norm, coeff, zero_sub] using converge targets
    exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds constant)
  have germ : (Q.core.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    have repr : (f : Germ (𝓝 b) ℂ) = ((Q.core.tree.array true).coeff ν : Germ (𝓝 b) ℂ) :=
      g.coefficient_germ.trans (by rw [exponentOfCoordinates_coordinates])
    rw [← repr]
    exact Germ.coe_eq.mpr vanish
  apply nonzero
  cases sg
  · exact paired.symm.trans germ
  · exact germ

section Square

open Stage

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {later : LaterWordsFamily}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)

end Square

end Hilbert16.CleanRoom
