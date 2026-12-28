import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalGerm
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary room of the zero children of the input tuple -/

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

include adm in
theorem argument_signs (i : Fin s) (sign : Bool) :
    ((H.argument ok i).core.coefficient sign 0).value =ᶠ[𝓝 (fun j => (c j : ℂ))]
      ((H.argument ok i).core.coefficient true 0).value := by
  let Q := H.argument ok i
  obtain ⟨L⟩ := H.formula_limit _ (ok i) ((H.analytic_inputs fs ok f U adm).2.1 i)
  have eq : (Q.core.tree.array sign).coeff 0 = (Q.core.tree.array true).coeff 0 :=
    (L.zero_coefficient sign).trans (L.zero_coefficient true).symm
  let O := Q.core.coefficient sign 0
  let T := Q.core.coefficient true 0
  refine holomorphic_eventuallyEq_of_real c _ _ (O.analytic _ O.contains_germ)
    (T.analytic _ T.contains_germ) ?_
  apply Germ.coe_eq.mp
  apply O.coefficient_germ.trans
  refine Eq.trans ?_ T.coefficient_germ.symm
  change (((Q.core.tree.array sign).coeff (exponentOfCoordinates M 0) : Germ (𝓝 c) ℂ)) =
    (((Q.core.tree.array true).coeff (exponentOfCoordinates M 0) : Germ (𝓝 c) ℂ))
  rw [exponentOfCoordinates_zero,eq]

/-- Include all the ordinary coefficient domains and their
equalities on both signs before choosing a family.
Source: `04-calculus.tex:128–134,197–205,540–586,632–652`. -/
def terminalBox (ok : ∀ i, (H.packet (fs i)).isSome) : Set (ComplexSpace N) :=
  interior {x | ∀ i sign, x ∈ ((H.argument ok i).core.coefficient sign 0).domain ∧
    ((H.argument ok i).core.coefficient sign 0).value x =
      ((H.argument ok i).core.coefficient true 0).value x}

include adm in
theorem terminalBox_mem : (fun j => (c j : ℂ)) ∈ H.terminalBox ok := by
  apply mem_interior_iff_mem_nhds.mpr
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro sign
  let O := (H.argument ok i).core.coefficient sign 0
  exact (O.domain_open.eventually_mem O.contains_germ).and (H.argument_signs ok adm i sign)

theorem terminalBox_eq (i : Fin s) (sign : Bool) {x : ComplexSpace N}
    (inside : x ∈ H.terminalBox ok) :
    ((H.argument ok i).core.coefficient sign 0).value =ᶠ[𝓝 x]
      ((H.argument ok i).core.coefficient true 0).value := by
  filter_upwards [isOpen_interior.eventually_mem inside] with y hy
  exact (interior_subset hy i sign).2

#print axioms argument_signs
#print axioms terminalBox_mem
#print axioms terminalBox_eq

end Hilbert16.CleanRoom.RawStack
