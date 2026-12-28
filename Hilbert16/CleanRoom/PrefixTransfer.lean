import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.CleanRoom.TupleTransfer
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # Exact germ transport of the finite colored Taylor prefixes -/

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

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
    (sign : Bool) (α : PacketLabel M) {x : ComplexSpace (N+K)} {a b : Tag}

abbrev letters (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) (sign : Bool)
    (α : PacketLabel M) :=
  CompletedPrefixTaylorIndex (H.analyticTuple ok adm laws) sign α.1 α.2

def letterRaw (w : H.letters ok adm laws sign α) (j : Fin w.1.val.length) :
    LiftedFunction Tag (N+K) :=
  ((H.analyticTuple ok adm laws).core (w.2.val j)).raw sign
    ⟨α.1,exponentCoordinates α.1.val (w.1.val.get j)⟩

/-- At one fixed prefix the same base tuple and the same finite
set of letters are transferred before recomputing the colored
sum. The common neighborhood serves all its factors.
Source: `04-calculus.tex:95–109,245–285,623–652`. -/
theorem prefix_transfer
    (base : ∀ i, Transfers ((H.argument ok i).core.raw sign ⟨α.1,0⟩) x a b)
    (pay : ∀ (w : H.letters ok adm laws sign α) j, Transfers
      (H.letterRaw ok adm laws sign α w j) x a b) :
    Transfers (H.prefixRaw ok adm laws sign α) x a b := by
  intro r
  let R : CompletedRawTaylorRepresentative (H.analyticTuple ok adm laws) sign α.1 α.2 := r.representative
  have inside := (R.mem_domain U x).mp r.contains
  obtain ⟨center,tag,room,same⟩ :=
    Transfers.analytic_tuple (analytic_open adm) base R.base r.same_lift inside.1
  let W := H.letters ok adm laws sign α
  let input (w : W) (j : Fin w.1.val.length) :
      RepresentativeAt (H.letterRaw ok adm laws sign α w j) a x :=
    ⟨R.factor w j,inside.2 w j,(R.factor_lift w j).trans r.same_lift⟩
  let out (w : W) (j : Fin w.1.val.length) := (pay w j (input w j)).choose
  let result : CompletedRawTaylorRepresentative (H.analyticTuple ok adm laws) sign α.1 α.2 :=
    ⟨center,fun w j => (out w j).representative,fun w j => (out w j).same_lift.trans tag.symm⟩
  have valid : x ∈ result.domain U :=
    (result.mem_domain U x).mpr ⟨room,fun w j => (out w j).contains⟩
  refine ⟨⟨result,valid,tag⟩,?_⟩
  have common := eventually_all.mpr fun w : W =>
    eventually_all.mpr fun j : Fin w.1.val.length => (pay w j (input w j)).choose_spec
  filter_upwards [common,same] with y factors eq
  change R.value f y = result.value f y
  unfold CompletedRawTaylorRepresentative.value
  apply Finset.sum_congr rfl
  intro w _
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl (fun j _ => factors w j))
  exact congrArg (fun z => (1 / (w.1.val.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn w.2.val) f z) eq

#print axioms prefix_transfer

end Hilbert16.CleanRoom.RawStack
