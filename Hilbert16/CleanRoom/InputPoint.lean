import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.LiftedRoom
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.PrefixTransfer
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # Evaluation of the finite analytic raw expression at a test point -/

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

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (sign : Bool) (j : Fin M) (α : Space j.val)

/-- At the shared determination, the original inputs specify
the representative of the finite Taylor expression. The only
analytic admission is at the base tuple.
Source: `04-calculus.tex:95–109,245–285,623–652`. -/
theorem prefix_represented (x : ComplexSpace (N+K)) (u : Tag)
    (base : ∀ i, RepresentativeAt ((H.argument ok i).core.raw sign ⟨j.castSucc,0⟩) u x)
    (inside : (fun i => (base i).value) ∈ U)
    (letters : ∀ (w : H.letters ok adm laws sign ⟨j.castSucc,α⟩) l,
      Nonempty (RepresentativeAt (H.letterRaw ok adm laws sign ⟨j.castSucc,α⟩ w l) u x)) :
    Nonempty (RepresentativeAt (H.prefixRaw ok adm laws sign ⟨j.castSucc,α⟩) u x) := by
  let Z := H.analyticTuple ok adm laws
  let center : AnalyticLiftedRepresentative (fun i => (Z.core i).raw sign ⟨j.castSucc,0⟩) :=
    ⟨u,fun i => (base i).representative,fun i => (base i).same_lift⟩
  let atom := fun w l => Classical.choice (letters w l)
  let r : CompletedRawTaylorRepresentative Z sign j.castSucc α :=
    ⟨center,fun w l => (atom w l).representative,fun w l => (atom w l).same_lift⟩
  have room : x ∈ center.room U := by
    rw [center.room_eq U (analytic_open adm)]
    exact ⟨mem_iInter.mpr fun i => (base i).contains,inside⟩
  have domain := (r.mem_domain U x).mpr ⟨room,fun w l => (atom w l).contains⟩
  exact ⟨⟨r,domain,rfl⟩⟩

/-- At each original band, collar or fringe use, the prepared
input labels pay for a representative before any narrowing to
a smaller point set. Its determination is the actual flag lift.
Source: `04-calculus.tex:95–109,128–134,623–652`. -/
theorem analytic_band_covered {R : PacketRequest M N K c}
    (t : PacketTest G N c (H.inputPlan ok adm laws R).working)
    (seed : PacketFlagEvaluation (H.analyticSource ok adm laws) t)
    (arguments : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (same : ∀ i, (arguments i).lift sign j = seed.lift sign j)
    (z : ℂ) (use : Paid (t.weaken (H.inputPlan ok adm laws R).refines)
      sign ⟨j.castSucc,α⟩ z)
    (cover : ∀ i, t.CoverAt (arguments i).domain (arguments i).backgroundRawDomain z)
    (inside : (fun i => ((arguments i).raw sign ⟨j.castSucc,0⟩).jet [] z) ∈ U) :
    Nonempty (RepresentativeAt
      ((H.analyticSource ok adm laws).raw sign ⟨j.castSucc,α⟩)
      (seed.lift sign j) (t.input z)) := by
  let key : PacketLabel M := ⟨j.castSucc,α⟩
  have short : key.1.val ≠ M := j.isLt.ne
  have pay := H.inputLabels_paid ok adm laws sign key t use
  have base (i) := (pay _ (H.inputLabels_base ok adm laws sign key short)).representative t
    (arguments i) (cover i)
  let r (i) : RepresentativeAt ((H.argument ok i).core.raw sign ⟨j.castSucc,0⟩)
      (seed.lift sign j) (t.input z) :=
    ⟨(base i).choose.representative,(base i).choose.contains,
      (base i).choose.same_lift.trans (((arguments i).raw_lift sign j 0).trans (same i))⟩
  have valid : (fun i => (r i).value) ∈ U := by
    have eq : (fun i => ((arguments i).raw sign ⟨j.castSucc,0⟩).jet [] z) =
        (fun i => (r i).value) := funext fun i => (base i).choose_spec
    exact eq ▸ inside
  change Nonempty (RepresentativeAt (H.analyticRaw ok adm laws sign ⟨j.castSucc,α⟩) _ _)
  by_cases zero : α = 0
  · subst α
    rw [H.analyticRaw_band]
    exact ⟨analyticLiftedAt _ _ (analytic_open adm) _ (analytic_function adm) _ _ r valid⟩
  have eq : H.analyticRaw ok adm laws sign key = H.prefixRaw ok adm laws sign key := by
    have ne : key.2 ≠ 0 := zero
    simp only [analyticRaw,dite_eq_right short,ite_eq_right ne]
  rw [eq]
  refine H.prefix_represented ok adm laws sign j α _ _ r valid ?_
  intro w l
  let i := w.2.val l
  obtain ⟨v,_⟩ := (pay _ (H.inputLabels_factor ok adm laws sign key short w l)).representative t
    (arguments i) (cover i)
  exact ⟨⟨v.representative,v.contains,
    v.same_lift.trans (((arguments i).raw_lift sign j _).trans (same i))⟩⟩

#print axioms prefix_represented
#print axioms analytic_band_covered

end Hilbert16.CleanRoom.RawStack
