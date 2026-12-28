import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.MixedAuxiliaryLimits
/-! # Actual mixed clock inputs and their auxiliary primary -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Two actual clock primaries and the retained unbalanced auxiliary give
the mixed independent flag substitution on its entire admitted room.
Source: 08-mixed.tex:209–343; 11-counting.tex:742–747,838–871. -/
def mixed_clock_call_input {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall d) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space d)
    (S : MixedSpec) (certificate : MixedCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .mixed S certificate)
    (p₀ p₁ auxiliary : PrimaryCombination C)
    (hanalytic : AnalyticOnNhd ℝ (fun x => P.arguments (map x)) C.domain)
    (hadmitted : ∀ x ∈ C.domain, P.arguments (map x) ∈ P.primitive.kernel.domain)
    (hclock₀ : ∀ x ∈ C.domain, P.primitive.model.clock 0 (P.arguments (map x)) = p₀.eval x)
    (hclock₁ : ∀ x ∈ C.domain, P.primitive.model.clock 1 (P.arguments (map x)) = p₁.eval x)
    (hdiv₀ : Tendsto (fun q => P.primitive.model.clock 0 (P.arguments (map (C.reference q)))) atTop atTop)
    (hdiv₁ : Tendsto (fun q => P.primitive.model.clock 1 (P.arguments (map (C.reference q)))) atTop atTop)
    (hslope : S.damped = false → Tendsto
      (fun q => P.primitive.model.clock 1 (P.arguments (map (C.reference q))) /
        P.primitive.model.clock 0 (P.arguments (map (C.reference q)))) atTop (𝓝 S.slopeLimit))
    (hauxiliary :
      (Tendsto (fun q => P.primitive.model.clock 1 (P.arguments (map (C.reference q))) /
          P.primitive.model.clock 0 (P.arguments (map (C.reference q)))) atTop (𝓝 0) ∨
        Tendsto (fun q => P.primitive.model.clock 1 (P.arguments (map (C.reference q))) /
          P.primitive.model.clock 0 (P.arguments (map (C.reference q)))) atTop atTop) →
      ∀ q, auxiliary.eval (C.reference q) =
        max (P.primitive.model.clock 0 (P.arguments (map (C.reference q))))
          (P.primitive.model.clock 1 (P.arguments (map (C.reference q)))) /
        min (P.primitive.model.clock 0 (P.arguments (map (C.reference q))))
          (P.primitive.model.clock 1 (P.arguments (map (C.reference q)))))
    (ordinary : Space n → Space P.argumentCount)
    (hordinary : AnalyticOnNhd ℝ ordinary C.ordinaryDomain)
    (hwithout : ∀ x ∈ C.domain,
      P.primitive.model.withoutClocks (P.arguments (map x)) =
        ordinary (fun j => x (Fin.castAdd k j))) :
    TerminalCallFlagInput P C map := by
  let primary : Fin 3 → PrimaryCombination C :=
    fun i => if i = 0 then p₀ else if i = 1 then p₁ else auxiliary
  let clocks : Fin 2 → ClockExpression C 3 primary :=
    fun j => if j = 0 then .primary 0 else .primary 1
  let A : PrimitiveFlagMap (.mixed S certificate) C := {
    primaryCount := 3
    primary := primary
    arguments := fun x => P.arguments (map x)
    arguments_analytic := hanalytic
    admitted := hadmitted
    clockExpression := clocks
    clock_identity := by
      intro x hx j
      refine Fin.cases ?_ ?_ j
      · simpa [clocks, primary, ClockExpression.eval, hmodel] using hclock₀ x hx
      · intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst i
        simpa [clocks, primary, ClockExpression.eval, hmodel] using hclock₁ x hx
    boundedArguments := ordinary
    bounded_analytic := hordinary
    bounded_identity := by
      intro x hx
      simpa only [hmodel] using hwithout x hx
    large_clock_regime := by
      simp only [hmodel]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [clocks, ClockExpression.IsPrimary]
      · simp [clocks, ClockExpression.IsPrimary]
      · simpa only [hmodel] using hdiv₀
      · simpa only [hmodel] using hdiv₁
      · simpa only [hmodel] using hslope
      · intro hu
        have hu' :
            (Tendsto (fun q => P.primitive.model.clock 1 (P.arguments (map (C.reference q))) /
                P.primitive.model.clock 0 (P.arguments (map (C.reference q)))) atTop (𝓝 0) ∨
              Tendsto (fun q => P.primitive.model.clock 1 (P.arguments (map (C.reference q))) /
                P.primitive.model.clock 0 (P.arguments (map (C.reference q)))) atTop atTop) := by
          simpa only [hmodel] using hu
        refine ⟨2, Or.inl ?_⟩
        intro q
        simpa [primary, hmodel] using hauxiliary hu' q
  }
  have hcast {model model' : PrimitiveCertificate P.primitive.kernel}
      (h : model = model') (B : PrimitiveFlagMap model C) :
      (h ▸ B).arguments = B.arguments := by
    subst h
    rfl
  refine .primitive (hmodel.symm ▸ A) ?_
  intro x _
  rw [hcast hmodel.symm A]

end Hilbert16.RawPackets
