import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # Real evaluations of maps on complex independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {s : ℕ}

/-- The real part of a holomorphic function read at real arguments. -/
def realPart (G : ComplexSpace s → ℂ) (t : Space s) : ℝ := (G fun i => (t i : ℂ)).re

/-- The real points of a complex domain. -/
def realPoints (U : Set (ComplexSpace s)) : Set (Space s) := {t | (fun i => (t i : ℂ)) ∈ U}

/-- The complexification of real points, as a continuous real-linear map. -/
def complexify (s : ℕ) : Space s →L[ℝ] ComplexSpace s :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem complexify_apply (t : Space s) : complexify s t = fun i => (t i : ℂ) := rfl

theorem realPoints_open {U : Set (ComplexSpace s)} (hU : IsOpen U) : IsOpen (realPoints U) :=
  hU.preimage (complexify s).continuous

/-- A holomorphic function read at real points is smooth there. -/
theorem contDiffOn_realPart {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} (hU : IsOpen U)
    (hG : AnalyticOnNhd ℂ G U) (n : ℕ) : ContDiffOn ℝ n (realPart G) (realPoints U) := by
  have hGc : ContDiffOn ℂ n G U := hG.contDiffOn hU.uniqueDiffOn
  have hGr : ContDiffOn ℝ n G U := hGc.restrict_scalars ℝ
  have comp : ContDiffOn ℝ n (G ∘ complexify s) (complexify s ⁻¹' U) :=
    hGr.comp (complexify s).contDiff.contDiffOn fun t ht => ht
  exact Complex.reCLM.contDiff.comp_contDiffOn comp

#print axioms realPoints_open
#print axioms contDiffOn_realPart

end Hilbert16.CleanRoom
