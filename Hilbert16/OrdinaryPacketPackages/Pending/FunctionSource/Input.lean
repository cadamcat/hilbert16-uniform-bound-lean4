import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
/-! # Holomorphic ordinary functions and their real coefficient germs -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A holomorphic ordinary function with its specified real restriction.
Source: 04-calculus.tex:95–100,210–241,623–652. -/
structure Input (n : ℕ) (b : Space n) where
  domain : Set (ComplexSpace n)
  isOpen : IsOpen domain
  contains : (fun j => (b j : ℂ)) ∈ domain
  value : ComplexSpace n → ℂ
  analytic : AnalyticOnNhd ℂ value domain
  realValue : Space n → ℝ
  realAnalytic : AnalyticAt ℝ realValue b
  real_eq : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ domain →
    value (fun j => (t j : ℂ)) = (realValue t : ℂ)

variable {n k m : ℕ} {b : Space n}

/-- Regard the given function as a representative of its real coefficient germ. -/
def Input.coefficient (A : Input n b) :
    OrdinaryCoefficient n b (realCoefficientGerm A.realValue A.realAnalytic) where
  domain := A.domain
  domain_open := A.isOpen
  contains_germ := A.contains
  value := A.value
  analytic := A.analytic
  coefficient_germ := by
    apply Filter.Germ.coe_eq.mpr
    have hc : Continuous (fun (t : Space n) (j : Fin n) => (t j : ℂ)) :=
      continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
    filter_upwards [(A.isOpen.preimage hc).mem_nhds A.contains] with t ht
    exact A.real_eq t ht

/-- The ordinary value viewed on independent ordinary and free coordinates. -/
def Input.liftedValue (A : Input n b) (k : ℕ) : ComplexSpace (n + k) → ℂ :=
  fun x => A.value (fun j => x (Fin.castAdd k j))

/-- The independent-coordinate domain of the holomorphic ordinary function. -/
def Input.liftedDomain (A : Input n b) (k : ℕ) : Set (ComplexSpace (n + k)) :=
  {x | (fun j => x (Fin.castAdd k j)) ∈ A.domain}

theorem Input.liftedDomain_open (A : Input n b) : IsOpen (A.liftedDomain k) :=
  A.isOpen.preimage (ExponentialMonomial.ordinaryProjectionCLM n k).continuous

theorem Input.liftedValue_analytic (A : Input n b) :
    AnalyticOnNhd ℂ (A.liftedValue k) (A.liftedDomain k) := by
  intro x hx
  exact (A.analytic _ hx).comp ((ExponentialMonomial.ordinaryProjectionCLM n k).analyticAt x)

theorem Input.liftedValue_smooth (A : Input n b) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (A.liftedValue k) (A.liftedDomain k) :=
  AnalyticOnNhd.contDiffOn_of_completeSpace (n := (⊤ : ℕ∞))
    (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) (A.liftedValue_analytic (k := k)))

/-- The value at a raw prefix is zero unless its full prefix vanishes. -/
def Input.rawValue (A : Input n b) (k : ℕ) (α : PacketLabel m) :
    ComplexSpace (n + k) → ℂ :=
  fun x => if α.2 = 0 then A.liftedValue k x else 0

theorem Input.rawValue_smooth (A : Input n b) (α : PacketLabel m) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (A.rawValue k α) (A.liftedDomain k) := by
  classical
  change ContDiffOn ℝ (↑(⊤ : ℕ∞))
    (fun x : ComplexSpace (n + k) => if α.2 = 0 then A.liftedValue k x else 0) _
  by_cases h : α.2 = 0
  · simpa only [if_pos h] using A.liftedValue_smooth (k := k)
  · simp only [if_neg h]
    exact contDiffOn_const

theorem Input.rawValue_root (A : Input n b) (x : ComplexSpace (n + k)) :
    A.rawValue k (PacketLabel.root m) x = A.liftedValue k x := by
  classical
  have h : (PacketLabel.root m).2 = 0 := by
    change (Fin.elim0 : Space 0) = 0
    exact Subsingleton.elim _ _
  simp only [Input.rawValue, if_pos h]

theorem Input.rawValue_child (A : Input n b) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ≠ 0) (x : ComplexSpace (n + k)) :
    A.rawValue k (PacketLabel.child j α a) x = 0 := by
  classical
  have h : Fin.snoc α a ≠ (0 : Space (j.val + 1)) := by
    intro heq
    exact ha (by simpa using congrFun heq (Fin.last j.val))
  exact if_neg h

end Hilbert16.OrdinaryPacketPackages.FunctionSource
