import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRepresentatives
import Hilbert16.CleanRoom.ComputedArray
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The ordinary terminal functions of the analytic tuple -/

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

open Hilbert16.ExponentialMonomial

open Classical in
private def normalized {ν : ComplexOrdinaryGerm c}
    (O : OrdinaryCoefficient N c ν) : OrdinaryCoefficient N c ν where
  domain := O.domain ∩ interior {z | ν = 0 → O.value z = 0}
  domain_open := O.domain_open.inter isOpen_interior
  contains_germ := by
    refine ⟨O.contains_germ,mem_interior_iff_mem_nhds.mpr ?_⟩
    by_cases zero : ν = 0
    · have real : ∀ᶠ t : Space N in 𝓝 c, O.value (fun i => (t i : ℂ)) = 0 := by
        apply Germ.coe_eq.mp
        rw [O.coefficient_germ,zero]
        rfl
      have eq := Hilbert16.AnalyticOperations.holomorphic_eventuallyEq_of_real c O.value
        (fun _ => 0) (O.analytic _ O.contains_germ) analyticAt_const real
      filter_upwards [eq] with z hz
      exact fun _ => hz
    · exact Eventually.of_forall fun _ h => (zero h).elim
  value x := if ν = 0 then 0 else O.value x
  analytic := by
    intro x hx
    by_cases zero : ν = 0
    · simp only [zero,ite_true]
      exact analyticAt_const
    · simp only [ite_eq_right zero]
      exact O.analytic x hx.1
  coefficient_germ := by
    by_cases zero : ν = 0
    · simp only [zero,ite_true]
      rfl
    · simp only [ite_eq_right zero]
      exact O.coefficient_germ

/-- Use literal zero when the coefficient germ vanishes, and
the finite holomorphic formula otherwise.
Source: `04-calculus.tex:128–134,233–236,1091–1105`. -/
def terminalCoefficient (sign : Bool) (ν : Space M) :
    OrdinaryCoefficient N c (((H.analyticSeries ok adm) sign).coeff (exponentOfCoordinates M ν)) :=
  normalized (Calculation.ordinaryCoefficient _ f (H.analytic_at_tuple ok adm) sign
    (exponentOfCoordinates M ν))

theorem terminal_zero (sign : Bool) (ν : Space M)
    (absent : ((H.analyticSeries ok adm) sign).coeff (exponentOfCoordinates M ν) = 0) :
    (H.terminalCoefficient ok adm sign ν).value = fun _ => 0 := by
  classical
  funext x
  exact ite_eq_left absent

theorem terminal_nonzero (sign : Bool) (ν : Space M)
    (present : ((H.analyticSeries ok adm) sign).coeff (exponentOfCoordinates M ν) ≠ 0) :
    (H.terminalCoefficient ok adm sign ν).value =
      Calculation.holomorphicCoefficient (fun i => (H.argument ok i).core)
        f sign (exponentOfCoordinates M ν) := by
  classical
  funext x
  exact ite_eq_right present

private theorem normalized_eq {ν : ComplexOrdinaryGerm c}
    (O : OrdinaryCoefficient N c ν) :
    EqOn (normalized O).value O.value (normalized O).domain := by
  classical
  intro z hz
  change (if ν = 0 then 0 else O.value z) = O.value z
  split
  · rename_i h
    exact (interior_subset hz.2 h).symm
  · rfl

/-- On the entire selected coefficient domain, the normalized
value still computes the holomorphic Taylor formula. In the case
of cancellation this uses uniqueness from the real ordinary germ.
Source: `04-calculus.tex:128–134,245–285,623–652`. -/
theorem terminal_formula (sign : Bool) (ν : Space M) :
    EqOn (H.terminalCoefficient ok adm sign ν).value
      (Calculation.holomorphicCoefficient (fun i => (H.argument ok i).core)
        f sign (exponentOfCoordinates M ν)) (H.terminalCoefficient ok adm sign ν).domain :=
  normalized_eq (Calculation.ordinaryCoefficient _ f (H.analytic_at_tuple ok adm) sign
    (exponentOfCoordinates M ν))

def terminalRaw (sign : Bool) (ν : Space M) : LiftedFunction Tag (N+K) :=
  ordinaryLifted Tag K (H.terminalCoefficient ok adm sign ν)

theorem terminal_independent (sign : Bool) (ν : Space M) (l : ℕ) :
    (H.terminalRaw ok adm sign ν).IndependentBefore (fun i => (G.freeNode i).val) l :=
  ordinaryLifted_independent _ _ _ _ _

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

include laws in
theorem terminal_absent (sign : Bool) (ν : Space M) (j : Fin M)
    (absent : ν j ∉ (H.analyticTree ok adm laws).children sign j (PacketLabel.takePrefix ν j))
    (r : (H.terminalRaw ok adm sign ν).Representative) (x : ComplexSpace (N+K)) :
    (H.terminalRaw ok adm sign ν).value r x = 0 :=
  congrFun (H.terminal_zero ok adm sign ν
    ((H.analyticTree ok adm laws).absent_leaf sign ν j absent)) (ordinaryProjection x)

#print axioms terminal_zero
#print axioms terminal_nonzero
#print axioms terminal_formula
#print axioms terminal_independent
#print axioms terminal_absent

end Hilbert16.CleanRoom.RawStack
