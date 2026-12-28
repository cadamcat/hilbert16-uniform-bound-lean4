import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticRepresentatives
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.Retest.FormalArray
/-! # A common compact range for the cleaned analytic tuple -/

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

open Hilbert16.AnalyticOperations

def limitTuple (z : ComplexSpace N) :=
  Calculation.complexTuple (fun i => (H.argument ok i).core) z

theorem limitTuple_continuous : ContinuousAt (H.limitTuple ok) (fun j => (c j : ℂ)) :=
  continuousAt_pi.mpr fun i => (((H.argument ok i).core.coefficient true 0).analytic _
    ((H.argument ok i).core.coefficient true 0).contains_germ).continuousAt

include adm in
/-- One compact analytic room for all members. The proximity
test uses the actual zero coefficients at the ordinary argument,
and gives room for the line between two admitted tuples.
Source: `04-calculus.tex:197–205,623–652`. -/
theorem analytic_margin (O : OrdinaryRoom N c) :
    ∃ (ε : ℝ) (W : OrdinaryRoom N c) (D : Set (ComplexSpace s)),
    0 < ε ∧ W.larger ⊆ O.smaller ∧ IsCompact D ∧ Convex ℝ D ∧ D ⊆ U ∧
    ∀ z ∈ W.larger, ∀ y : ComplexSpace s,
      (∀ i, ‖y i - H.limitTuple ok z i‖ ≤ ε) → y ∈ D := by
  let center := H.limitTuple ok (fun j => (c j : ℂ))
  have mem : center ∈ U := (H.analytic_inputs fs ok f U adm).2.2 true
  obtain ⟨r,hr,incl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((analytic_open adm).mem_nhds mem)
  have near : ∀ᶠ z in 𝓝 (fun j => (c j : ℂ)), H.limitTuple ok z ∈ ball center (r/2) :=
    (H.limitTuple_continuous ok).eventually (ball_mem_nhds _ (half_pos hr))
  obtain ⟨V,sub,op,atBase⟩ := _root_.mem_nhds_iff.mp near
  obtain ⟨W,inside⟩ := ordinaryRoom_in_neighborhood c (O.smaller ∩ V)
    (O.smaller_open.inter op) ⟨O.contains_germ,atBase⟩
  refine ⟨r/2,W,closedBall center r,half_pos hr,fun z hz => (inside hz).1,
    isCompact_closedBall _ _,convex_closedBall _ _,incl,?_⟩
  intro z hz y close
  have dist : dist y (H.limitTuple ok z) ≤ r/2 := by
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (half_pos hr).le).mpr close
  have dist' := mem_ball.mp (sub (inside hz).2)
  exact mem_closedBall.mpr ((dist_triangle y (H.limitTuple ok z) center).trans
    ((add_le_add dist dist'.le).trans (add_halves r).le))

include adm in
/-- All the derivatives named by a finite list of colors are
bounded on the same compact range.
Source: `04-calculus.tex:632–647`. -/
theorem analytic_partials {D : Set (ComplexSpace s)} (compact : IsCompact D)
    (inside : D ⊆ U) (words : Finset (List (Fin s))) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ∈ words, ∀ y ∈ D, ‖analyticCoordinateJet w f y‖ ≤ L := by
  have bound (w : List (Fin s)) : ∃ L : ℝ, ∀ y ∈ D, ‖analyticCoordinateJet w f y‖ ≤ L :=
    compact.exists_bound_of_continuousOn (fun y hy =>
      (analyticCoordinateJet_on w (analytic_function adm) y (inside hy)).continuousAt.continuousWithinAt)
  choose L high using bound
  refine ⟨1 + ∑ w ∈ words, |L w|,by positivity,?_⟩
  intro w hw y hy
  exact (high w y hy).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun w => |L w|) (fun _ _ => abs_nonneg _) hw).trans
      (le_add_of_nonneg_left zero_le_one)))

#print axioms analytic_margin
#print axioms analytic_partials

end Hilbert16.CleanRoom.RawStack
