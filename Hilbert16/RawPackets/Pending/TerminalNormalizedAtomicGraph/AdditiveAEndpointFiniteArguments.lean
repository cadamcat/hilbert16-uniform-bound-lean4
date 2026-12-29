import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteTrajectory
/-! # Independent ordinary arguments of finite endpoint operations -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveAActionScalarInitialParameter (S : AdditiveASpec)
    (x : Space (S.ordinaryDimension + S.slow.count + 3 + 1)) :=
  (Fin.tail x, x 0)

theorem additiveAActionScalarInitialParameter_analytic (S : AdditiveASpec)
    (x : Space (S.ordinaryDimension + S.slow.count + 3 + 1)) :
    AnalyticAt ℝ (additiveAActionScalarInitialParameter S) x := by
  have ht : AnalyticAt ℝ (fun y : Space (S.ordinaryDimension + S.slow.count + 3 + 1) => Fin.tail y) x := by
    apply AnalyticAt.pi
    intro j
    exact (ContinuousLinearMap.proj j.succ : Space (S.ordinaryDimension + S.slow.count + 3 + 1) →L[ℝ] ℝ).analyticAt x
  exact ht.prod ((ContinuousLinearMap.proj 0 : Space (S.ordinaryDimension + S.slow.count + 3 + 1) →L[ℝ] ℝ).analyticAt x)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointFiniteArguments (A : ℝ) (right : Bool) (x : Space a) :
    Space (S.ordinaryDimension + S.slow.count + 3 + 1) :=
  Fin.cons (additiveAEndpointActionState C A right x 0) (additiveAEndpointActionParameters C A right x)

def additiveAEndpointFiniteOpenDomain (A : ℝ) (right : Bool)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)) : Set (Space a) :=
  additiveAMiddleCutDomain C A ∩ additiveAEndpointFiniteArguments C A right ⁻¹' Metric.ball op.center op.radius

/-- A finite normalized analytic flow agrees with the actual original
endpoint trajectory on its whole common old independent argument domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveAEndpointFiniteFlow_original_identity (A : ℝ) (hA : 1 < A) (right : Bool)
    (U : Set (Space (S.ordinaryDimension + S.slow.count + 3) × ℝ))
    (Φ : (Space (S.ordinaryDimension + S.slow.count + 3) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ additiveAActionScalarDomain S ∧
      HasDerivAt (fun s => Φ (w, s)) (additiveAActionScalarField S (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ additiveAMiddleCutDomain C A)
    (hw : (additiveAEndpointActionParameters C A right x, additiveAEndpointActionState C A right x 0) ∈ U) :
    Φ ((additiveAEndpointActionParameters C A right x, additiveAEndpointActionState C A right x 0), 1) =
      additiveAEndpointActionState C A right x 1 := by
  let w := (additiveAEndpointActionParameters C A right x, additiveAEndpointActionState C A right x 0)
  have heq : EqOn (fun t => Φ (w, t)) (additiveAEndpointActionState C A right x) (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (additiveAActionScalarField_analytic S) w.1)
    · exact HasDerivAt.continuousOn fun t ht => (solution w hw t ht).2
    · exact fun t ht => (solution w hw t ht).1
    · exact fun t ht => ((solution w hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn fun t ht => additiveAEndpointActionScalar_derivative C A hA right hx ht
    · exact fun t ht => (additiveAEndpointActionScalar_derivative C A hA right hx (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact initial w hw
  exact heq (by constructor <;> norm_num)

end Hilbert16.RawPackets
