import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticEvaluate
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The value of the analytic output at the zero prefix of a paid band -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

  (fit : H.fitsTerminal ok adm R)
  (same : ∀ i, (args i).lift = E.lift)
  (valid : H.admitsInputs ok adm laws args)

/-- The selected representative evaluates the operation on the
actual tuple on this test. Each argument uses the same mark and
the representative already paid for on the given region.
Source: `04-calculus.tex:95–109,623–652`. -/
theorem analyticEvaluation_zero (sign : Bool) (j : Fin M) (z : ℂ)
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,0⟩ z)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw sign ⟨j.castSucc,0⟩).jet [] z =
      f (fun i => ((args i).raw sign ⟨j.castSucc,0⟩).jet [] z) := by
  let out := H.analyticEvaluation ok adm laws E args fit same valid
  let key : PacketLabel M := ⟨j.castSucc,0⟩
  have input := H.inputLabels_paid ok adm laws sign key t paid _
    (H.inputLabels_base ok adm laws sign key j.isLt.ne)
  have point : z ∈ out.domain sign key :=
    H.analytic_domain_paid ok adm laws E args fit same valid sign key z paid cover
  obtain ⟨r,er⟩ := (out.raw sign key).sample_representative point
  specialize er []
  change _ = r.value at er
  apply er.trans
  clear er
  revert r
  change ∀ r : RepresentativeAt (H.analyticRaw ok adm laws sign key)
    (H.analyticMark ok adm laws E sign key) (t.input z), r.value = _
  unfold key
  rw [H.analyticRaw_band,H.analyticMark_band]
  intro r
  apply congrArg f
  funext i
  obtain ⟨v,hv⟩ := input.representative t (args i) (cover i)
  have link : ((args i).raw sign ⟨j.castSucc,0⟩).lift = E.lift sign j :=
    ((args i).raw_lift sign j 0).trans (congrFun (congrFun (same i) sign) j)
  exact (((H.argument ok i).core.raw sign key).overlap
    (r.representative.input i) v.representative
    (((r.representative.same_lift i).trans r.same_lift).trans (v.same_lift.trans link).symm)
    ⟨mem_iInter.mp (interior_subset r.contains).1 i,v.contains⟩).trans hv.symm

#print axioms analyticEvaluation_zero

end Hilbert16.CleanRoom.RawStack
