import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # The same damped additive field in independent action-source order -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveAActionFieldOrder {𝕜 : Type*} {p s : ℕ} (x : Fin (p + s + 1) → 𝕜) :
    Fin (s + 1 + p) → 𝕜 :=
  Fin.append (Fin.append (fun j => x ((j.natAdd p).castAdd 1))
    (fun _ : Fin 1 => x ((0 : Fin 1).natAdd (p + s))))
    (fun j => x ((j.castAdd s).castAdd 1))

theorem additiveAActionFieldOrder_product {𝕜 : Type*} {p s : ℕ}
    (η : Fin p → 𝕜) (χ : Fin s → 𝕜) (v : 𝕜) :
    additiveAActionFieldOrder (Fin.append (Fin.append η χ) (fun _ : Fin 1 => v)) =
      Fin.append (Fin.append χ (fun _ : Fin 1 => v)) η := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [additiveAActionFieldOrder]
  · simp [additiveAActionFieldOrder]

theorem additiveAActionFieldOrder_analytic {p s : ℕ} (x : ComplexSpace (p + s + 1)) :
    AnalyticAt ℂ (additiveAActionFieldOrder (p := p) (s := s)) x := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [additiveAActionFieldOrder, Fin.append_left] using!
        (ContinuousLinearMap.proj ((i.natAdd p).castAdd 1) : ComplexSpace (p + s + 1) →L[ℂ] ℂ).analyticAt x
    · simpa only [additiveAActionFieldOrder, Fin.append_left, Fin.append_right] using!
        (ContinuousLinearMap.proj ((0 : Fin 1).natAdd (p + s)) : ComplexSpace (p + s + 1) →L[ℂ] ℂ).analyticAt x
  · simpa only [additiveAActionFieldOrder, Fin.append_right] using!
      (ContinuousLinearMap.proj ((i.castAdd s).castAdd 1) : ComplexSpace (p + s + 1) →L[ℂ] ℂ).analyticAt x

theorem additiveAActionFieldOrder_complexify {p s : ℕ} (x : Space (p + s + 1)) :
    additiveAActionFieldOrder (complexify x) = complexify (additiveAActionFieldOrder x) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [additiveAActionFieldOrder, complexify]
  · simp [additiveAActionFieldOrder, complexify]

/-- Only the coordinate order changes; the holomorphic value and bound
are those of the actual original source field. -/
def additiveAActionOrderedField (S : AdditiveASpec) :
    BoundedAnalyticField (S.ordinaryDimension + S.slow.count + 1) where
  domain := additiveAActionFieldOrder ⁻¹' S.field.domain
  domain_open := S.field.domain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (additiveAActionFieldOrder_analytic x).continuousAt)
  value := fun x => S.field.value (additiveAActionFieldOrder x)
  analytic := fun x hx => (S.field.analytic _ hx).comp (additiveAActionFieldOrder_analytic x)
  bound := S.field.bound
  bound_positive := S.field.bound_positive
  bounded := fun x hx => S.field.bounded _ hx
  real_values := fun x hx => by
    change (S.field.value (additiveAActionFieldOrder (complexify x))).im = 0
    change additiveAActionFieldOrder (complexify x) ∈ S.field.domain at hx
    rw [additiveAActionFieldOrder_complexify]
    rw [additiveAActionFieldOrder_complexify] at hx
    exact S.field.real_values _ hx

theorem additiveAActionOrderedField_real (S : AdditiveASpec)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (v : ℝ) :
    (additiveAActionOrderedField S).realValue (Fin.append (Fin.append η χ) (fun _ : Fin 1 => v)) =
      additiveAActionRemainder S (η, χ, v) := by
  change (S.field.value (additiveAActionFieldOrder (complexify _))).re = _
  rw [additiveAActionFieldOrder_complexify, additiveAActionFieldOrder_product]
  rfl

/-- The full independent old normalization has exactly the bounded
holomorphic forcing of this SAME ordered source, with negative damping in
both orientations. Source: 10-terminal.tex:333–347,890–945. -/
theorem additiveAActionIndependentField_forcing (S : AdditiveASpec)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M T s v : ℝ) :
    additiveAActionIndependentField S (actionParameter η χ δ M T, s, fun _ => v) 0 =
      -T * v + slowRealActionForcing (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (additiveAActionOrderedField S) (stableSlowArgument (slowActionParameter η χ δ M) s v) := by
  have hg : (fun w : Space S.ordinaryDimension × Space S.slow.count × ℝ =>
      (additiveAActionOrderedField S).realValue
        (Fin.append (Fin.append w.1 w.2.1) (fun _ : Fin 1 => w.2.2))) = additiveAActionRemainder S := by
    funext w
    exact additiveAActionOrderedField_real S w.1 w.2.1 w.2.2
  have h := actionNormalizedField_forcing S.sign (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S) η χ δ M T s v
  have hsign : actionOrientation (additiveAActionReverse S) * S.sign = -1 := by
    rw [additiveAActionOrientation]
    rcases S.sign_choice with h | h <;> rw [h] <;> norm_num
  rw [hg, hsign] at h
  simpa only [additiveAActionIndependentField, neg_one_mul] using h

end Hilbert16.RawPackets
