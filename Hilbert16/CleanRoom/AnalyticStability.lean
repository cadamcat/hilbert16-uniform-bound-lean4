import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticMargin
import Hilbert16.CleanRoom.AnalyticPrefixJets
import Hilbert16.CleanRoom.AnalyticRange
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleDomain
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Admission of actual cleaned samples with their differentiated errors -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c} {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

def sampledTuple (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (sign : Bool) (j : Fin M) (z : ℂ) : ComplexSpace s :=
  fun i => ((args i).raw sign ⟨j.castSucc,0⟩).jet [] z

/-- Only the original finite sample regions are tested.
The ordinary comparison is at the current complex input.
Source: `04-calculus.tex:95–109,540–586,623–652`. -/
def nearTuple (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t) (ε : ℝ) : Prop :=
  ∀ sign (j : Fin M) (a : Space j.val) (z : ℂ),
    Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z →
    (∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) →
    ∀ i, ‖H.sampledTuple ok adm laws args sign j z i - H.limitTuple ok (t.ordinary.value z) i‖ ≤ ε

/-- The selected room gives a uniform admission tolerance before
the trial. Every requested partial of the operation then preserves
an error of size δ up to one constant on the family.
Source: `04-calculus.tex:623–652`. -/
theorem analytic_stability (R : PacketRequest M N K c) (words : Finset (List (Fin s))) :
    ∃ (W : OrdinaryRoom N c) (ε L : ℝ), R.Refines (R.withRoom W) ∧
    H.fitsTerminal ok adm (R.withRoom W) ∧ 0 < ε ∧ 0 < L ∧
    ∀ {t : PacketTest G N c (H.inputPlan ok adm laws (R.withRoom W)).working}
      (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t),
    H.nearTuple ok adm laws args ε →
    H.admitsInputs ok adm laws args ∧
    ∀ sign (j : Fin M) (a : Space j.val) z,
      Paid (t.weaken (H.inputPlan ok adm laws (R.withRoom W)).refines) sign ⟨j.castSucc,a⟩ z →
      (∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) →
      let X := H.sampledTuple ok adm laws args sign j z
      let Y := H.limitTuple ok (t.ordinary.value z)
      ∀ w ∈ words, ‖analyticCoordinateJet w f X‖ ≤ L ∧
        ∀ δ : ℝ, 0 ≤ δ → (∀ i, ‖X i - Y i‖ ≤ δ) →
          ‖analyticCoordinateJet w f X - analyticCoordinateJet w f Y‖ ≤ L * δ := by
  obtain ⟨W,ε,L,D,ref,fit,pos,large,_,_,sub,inside,bound⟩ := H.analytic_range ok adm R words
  refine ⟨W,ε,L,ref,fit,pos,large,?_⟩
  intro t args near
  constructor
  · intro sign j a z paid cover
    exact sub (inside _ paid.ordinary _ (near sign j a z paid cover))
  · intro sign j a z paid cover X Y w hw
    have xin : X ∈ D := inside _ paid.ordinary _ (near sign j a z paid cover)
    have yin : Y ∈ D := inside _ paid.ordinary Y (fun i => by
      change ‖Y i - Y i‖ ≤ ε
      simpa using pos.le)
    refine ⟨(bound w hw X xin).1,fun δ nn close => ?_⟩
    exact ((bound w hw Y yin).2 X xin).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg nn).mpr close) large.le)

#print axioms analytic_stability

end Hilbert16.CleanRoom.RawStack
