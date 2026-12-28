import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticMargin
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalRefinement
/-! # Simultaneous admission and stability of analytic samples -/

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

open Hilbert16.AnalyticOperations Hilbert16.CleanRoom.Refinement

include adm in
/-- The same compact range controls all requested derivatives
under a source error at the argument tuple.
Source: `04-calculus.tex:632–652`. -/
theorem analytic_errors {D : Set (ComplexSpace s)} (compact : IsCompact D) (convex : Convex ℝ D)
    (inside : D ⊆ U) (words : Finset (List (Fin s))) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ∈ words, ∀ x ∈ D, ∀ y ∈ D,
      ‖analyticCoordinateJet w f y - analyticCoordinateJet w f x‖ ≤ L * ‖y - x‖ := by
  have hol (w : List (Fin s)) (x) (hx : x ∈ D) :
      AnalyticAt ℝ (analyticCoordinateJet w f) x :=
    (analyticCoordinateJet_on w (analytic_function adm) x (inside hx)).restrictScalars
  have bound (w : List (Fin s)) :
      ∃ L : ℝ, ∀ y ∈ D, ‖fderiv ℝ (analyticCoordinateJet w f) y‖ ≤ L :=
    compact.exists_bound_of_continuousOn (fun y hy =>
      (hol w y hy).fderiv.continuousAt.continuousWithinAt)
  choose L high using bound
  refine ⟨1 + ∑ w ∈ words, |L w|,by positivity,?_⟩
  intro w hw x hx y hy
  exact convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hol w z hz).differentiableAt)
    (fun z hz => (high w z hz).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun w => |L w|) (fun _ _ => abs_nonneg _) hw).trans
        (le_add_of_nonneg_left zero_le_one)))) hx hy

/-- All terminal and nonterminal rooms and finite constants
are chosen before any angular family is supplied.
Source: `04-calculus.tex:46–77,95–109,128–134,623–652`. -/
theorem analytic_range (R : PacketRequest M N K c) (words : Finset (List (Fin s))) :
    ∃ (W : OrdinaryRoom N c) (ε L : ℝ) (D : Set (ComplexSpace s)),
    R.Refines (R.withRoom W) ∧ H.fitsTerminal ok adm (R.withRoom W) ∧
    0 < ε ∧ 0 < L ∧ IsCompact D ∧ Convex ℝ D ∧ D ⊆ U ∧
    (∀ z ∈ W.larger, ∀ y : ComplexSpace s,
      (∀ i, ‖y i - H.limitTuple ok z i‖ ≤ ε) → y ∈ D) ∧
    ∀ w ∈ words, ∀ x ∈ D, ‖analyticCoordinateJet w f x‖ ≤ L ∧
      ∀ y ∈ D, ‖analyticCoordinateJet w f y - analyticCoordinateJet w f x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨O,ref,fit⟩ := H.terminal_refinement ok adm R
  obtain ⟨ε,W,D,pos,sub,compact,conv,incl,allowed⟩ := H.analytic_margin ok adm O
  obtain ⟨M,hM,bound⟩ := analytic_partials adm compact incl words
  obtain ⟨L,_,errors⟩ := analytic_errors adm compact conv incl words
  have small : W.larger ⊆ O.larger := fun _ h => O.closure_inside (subset_closure (sub h))
  refine ⟨W,ε,max M L,D,ref.trans ?_,?_,pos,hM.trans_le (le_max_left _ _),
    compact,conv,incl,allowed,?_⟩
  · exact ⟨Finset.Subset.refl _,Finset.Subset.refl _,Finset.Subset.refl _,
      fun _ h => h,le_rfl,fun _ => le_rfl,fun _ h => h,Finset.Subset.refl _,
      le_rfl,le_rfl,le_rfl,fun _ h => sub (W.closure_inside (subset_closure h)),small,fun _ h => h⟩
  · exact fun u hu main => small.trans (fit u hu main)
  · intro w hw x hx
    refine ⟨(bound w hw x hx).trans (le_max_left _ _),fun y hy => ?_⟩
    exact (errors w hw x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

#print axioms analytic_errors
#print axioms analytic_range

end Hilbert16.CleanRoom.RawStack
