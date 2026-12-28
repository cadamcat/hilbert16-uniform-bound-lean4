import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticMargin
import Hilbert16.CleanRoom.AnalyticRange
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticStability
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.InputPoint
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleDomain
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.UsableRead
import Hilbert16.LocalElimination.TestLaws
/-! # Analytic admission on the polynomial side and its retained fringes -/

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
open Hilbert16.ExponentialMonomial

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

/-- The order and compact range are determined before any
family. At a requested usable point the original input jets
alone suffice. Convergence is used only on the band proper,
throughout the forward part beginning at the given backstep.
Source: `04-calculus.tex:46–77,95–109,197–205,540–605,632–652`. -/
theorem analytic_usable (R : PacketRequest M N K c) (words : Finset (List (Fin s))) :
    ∃ (W : OrdinaryRoom N c) (ε L : ℝ),
    R.Refines (R.withRoom W) ∧ H.fitsTerminal ok adm (R.withRoom W) ∧ 0 < ε ∧ 0 < L ∧
    ∀ {t : PacketTest G N c (H.inputPlan ok adm laws (R.withRoom W)).working}
      (E : PacketEvaluation (H.analyticContext ok adm) t)
      (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t),
    (∀ i, (args i).lift = E.lift) →
    ∀ far : RateThreshold M,
      (∀ sign j z, z ∈ usablePacketBand t sign j → t.workingAnchor - R.backstep ≤ z.re →
        far.Ready t.path z.re → ∀ i,
        ‖H.sampledTuple ok adm laws args sign j z i - H.limitTuple ok (t.ordinary.value z) i‖ ≤ ε) →
    ∀ sign (j : Fin M) (a : Space j.val) z,
      UsableRead (t.weaken (H.inputPlan ok adm laws (R.withRoom W)).refines) sign
        ⟨j.castSucc,a⟩ z →
      (∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) →
      t.workingAnchor - R.backstep ≤ z.re → far.Ready t.path z.re →
      let X := H.sampledTuple ok adm laws args sign j z
      let Y := H.limitTuple ok (t.ordinary.value z)
      X ∈ U ∧ z ∈ Seed.domain ((H.analyticSource ok adm laws).raw sign ⟨j.castSucc,a⟩)
        t.input (E.lift sign j) ∧
      ∀ w ∈ words, ‖analyticCoordinateJet w f X‖ ≤ L ∧
        ∀ δ : ℝ, 0 ≤ δ → (∀ i, ‖X i - Y i‖ ≤ δ) →
          ‖analyticCoordinateJet w f X - analyticCoordinateJet w f Y‖ ≤ L * δ := by
  obtain ⟨W,ε,L,D,ref,fit,pos,large,_,_,sub,inside,bound⟩ := H.analytic_range ok adm R words
  refine ⟨W,ε,L,ref,fit,pos,large,?_⟩
  intro t E args same far near sign j a z use cover after ready X Y
  have band := use.at_band
  have original : z ∈ usablePacketBand t sign j :=
    ⟨t.weaken_domain_subset (H.inputPlan ok adm laws (R.withRoom W)).refines band.1,band.2⟩
  have xin : X ∈ D := inside _ use.paid.ordinary _ (near sign j z original after ready)
  have yin : Y ∈ D := inside _ use.paid.ordinary Y (fun i => by
    change ‖Y i - Y i‖ ≤ ε
    simpa using pos.le)
  refine ⟨sub xin,use.paid.along ?_,?_⟩
  · exact H.analytic_band_covered ok adm laws sign j a t (H.analyticFlag ok adm laws E args)
      args (fun i => congrFun (congrFun (same i) sign) j) z use.paid cover (sub xin)
  intro w hw
  refine ⟨(bound w hw X xin).1,fun δ nn close => ?_⟩
  exact ((bound w hw Y yin).2 X xin).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg nn).mpr close) large.le)

#print axioms analytic_usable

end Hilbert16.CleanRoom.RawStack
