import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticMargin
import Hilbert16.CleanRoom.AnalyticRepresentatives
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.PacketCalculus.AnalyticArrayCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorGerm
/-! # Holomorphic identities of the normalized terminal coefficients -/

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

theorem terminal_zero_formula (sign : Bool) :
    EqOn (H.terminalCoefficient ok adm sign 0).value
      (f ∘ H.limitTuple ok) (H.terminalCoefficient ok adm sign 0).domain := by
  intro z hz
  rw [H.terminal_formula ok adm sign 0 hz,exponentOfCoordinates_zero]
  let S := fun i => (H.argument ok i).core.tree.array
  have words : Hilbert16.PacketCalculus.arrayAnalyticWords S sign 0 = {[]} := by
    ext word
    rw [Hilbert16.PacketCalculus.arrayAnalyticWords,Set.Finite.mem_toFinset,
      Retest.coefficientWords_zero (B := Hilbert16.PacketCalculus.arrayIncrementSupport S sign)
        (fun _ h => h.1)]
    simp
  unfold Calculation.holomorphicCoefficient
  rw [words,Finset.sum_singleton]
  simp [Calculation.wordValue,limitTuple]

#print axioms terminal_zero_formula

/-- Normalizing an absent coefficient to literal zero preserves
the actual complex germ of the finite Taylor sum. This applies
also when nonzero terms cancel.
Source: `04-calculus.tex:128–134,245–285,623–652`. -/
theorem terminal_germ (sign : Bool) (ν : Space M) :
    (H.terminalCoefficient ok adm sign ν).value =ᶠ[𝓝 (fun i => (c i : ℂ))]
      Calculation.holomorphicCoefficient (fun i => (H.argument ok i).core)
        f sign (exponentOfCoordinates M ν) := by
  let O := H.terminalCoefficient ok adm sign ν
  refine holomorphic_eventuallyEq_of_real c _ _ (O.analytic _ O.contains_germ)
    (Calculation.holomorphicCoefficient_analytic _ _ (H.analytic_at_tuple ok adm) sign _) ?_
  exact Germ.coe_eq.mp (O.coefficient_germ.trans
    (Calculation.holomorphicCoefficient_germ (fun i => (H.argument ok i).core)
      f sign (exponentOfCoordinates M ν)).symm)

/-- In particular, both terminal representatives at zero
are the original operation at the complex limiting tuple.
Source: `04-calculus.tex:197–205,623–652,1091–1105`. -/
theorem terminal_zero_germ (sign : Bool) :
    (H.terminalCoefficient ok adm sign 0).value =ᶠ[𝓝 (fun i => (c i : ℂ))]
      f ∘ H.limitTuple ok := by
  let O := H.terminalCoefficient ok adm sign 0
  have analytic : AnalyticAt ℂ (H.limitTuple ok) (fun i => (c i : ℂ)) :=
    AnalyticAt.pi fun j => ((H.argument ok j).core.coefficient true 0).analytic _
      ((H.argument ok j).core.coefficient true 0).contains_germ
  have outside : AnalyticAt ℂ f (H.limitTuple ok (fun i => (c i : ℂ))) :=
    H.analytic_at_tuple ok adm
  refine holomorphic_eventuallyEq_of_real c _ _ (O.analytic _ O.contains_germ)
    (outside.comp analytic) ?_
  have eq := congrArg (fun ν => (((H.analyticSeries ok adm) sign).coeff ν : Germ (𝓝 c) ℂ))
    (exponentOfCoordinates_zero M)
  exact Germ.coe_eq.mp (O.coefficient_germ.trans (eq.trans
    (Calculation.coefficient_zero (fun i => (H.argument ok i).core) f sign)))

#print axioms terminal_germ
#print axioms terminal_zero_germ

end Hilbert16.CleanRoom.RawStack
