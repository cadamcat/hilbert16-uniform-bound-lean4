import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# A square subsystem of the previously calculated slots

Each old equation is a positive slot. Its representative at exponent
zero gives the limiting Jacobian. The datum for each equation and
the context is the datum certified for that same core.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

theorem free_eq {l : ℕ} {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
    (ready : SolverReady Y) (i : Fin (d + 1)) : (Y i).core.freeDomain = (Y 0).core.freeDomain := by
  have iff (j : Fin (d + 1)) (x : Space k) :
      Fin.append c x ∈ (Y j).core.realDomain ↔ x ∈ (Y j).core.freeDomain := by
    rw [(Y j).core.real_domain_product]
    simp only [Fin.append_left, Fin.append_right, (Y j).core.ordinary_contains, true_and]
  ext w
  rw [← iff i, ← iff 0, ready.2.2.2 i]

variable (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
  (indices : Fin q → Fin (d + 1))

/-- The equation and its regularity test at the limiting hit.
Source: `04-calculus.tex:197–220,675–687`, `05-elimination.tex:48–55`. -/
def Regular : Prop :=
  ∃ (L : Space (n + q) → Space q) (analytic : AnalyticAt ℝ L (Fin.append b u)),
    (∀ i side,
      ComplexOrdinaryGerm.ofFun (fun y => (L y i : ℂ))
        (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
          (((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt _).comp analytic)) =
          ((Y (indices i)).core.tree.array side).coeff 0) ∧
    L (Fin.append b u) = 0 ∧
    Function.Bijective (fderiv ℝ (fun x => L (Fin.append b x)) u)

variable (ready : SolverReady Y) (reg : Regular Y indices)

def problem (ready : SolverReady Y) (reg : Regular Y indices) : OrdinaryImplicitProblem Tag F n q b u where
  equation i := (Y (indices i)).core
  data i := (ready.1 (indices i)).choose
  positive i := ready.2.1 (indices i)
  limitingEquation := reg.choose
  limiting_analytic := reg.choose_spec.choose
  zero_coefficient := reg.choose_spec.choose_spec.1
  limiting_zero := reg.choose_spec.choose_spec.2.1
  limiting_regular := reg.choose_spec.choose_spec.2.2

def system : RealSquarePacketSystem (problem Y indices ready reg) where
  context := (Y 0).core
  contextData := (ready.1 0).choose
  tuple := {
    core i := (Y (indices i)).core
    data i := (ready.1 (indices i)).choose
    path_supply i := (ready.1 (indices i)).choose.pathSupply
    backgroundAtlas i := (ready.2.2.1 (indices i)).backgroundAtlas
    background i := (ready.2.2.1 (indices i)).background
    logarithm i := (ready.2.2.1 (indices i)).logarithm
    lift i := (ready.2.2.1 (indices i)).lift
    free_domain i := free_eq ready (indices i) }
  equations _ := rfl
  real_values := by
    intro i x hx
    let P := Y (indices i)
    change (P.core.realFunction x).im = 0
    rw [← P.core.realFunction_identity x hx, P.actual x hx, Complex.ofReal_im]

theorem equation_core (i : Fin q) : (problem Y indices ready reg).equation i =
    (Y (indices i)).core := rfl

theorem equation_value (i : Fin q) (x : Space ((n + q) + k))
    (hx : x ∈ (Y 0).core.realDomain) :
    ((system Y indices ready reg).field i).value x = (Y (indices i)).value x := by
  let P := Y (indices i)
  have hy : x ∈ P.core.realDomain := (ready.2.2.2 (indices i)).symm.subset hx
  change (P.core.realFunction x).re = _
  rw [← P.core.realFunction_identity x hy, P.actual x hy, Complex.ofReal_re]

#print axioms system
#print axioms equation_value

end Hilbert16.CleanRoom.Stage
