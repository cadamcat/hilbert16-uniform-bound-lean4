import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
/-!
# A bounded inner clock lies beyond the threshold at the limiting point
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}

/- Proof sketch. With `t_q` the ordinary part of `D.reference q` (`→ b`, `D.ordinary_limit`),
`G.clock_identity` at `D.reference q ∈ D.domain` and `hv` give
`v.value t_q = PrimitiveCertificate.clock (.additiveA S C) 0 (G.arguments (D.reference q))`, the
first layout slot of an admitted argument (`G.admitted`), which exceeds `C.threshold`
(`C.admitted`). `v.value` is continuous at `b` (`v.analytic b D.ordinary_contains`), so
`ge_of_tendsto` gives `C.threshold ≤ v.value b`. -/
/-- A bounded inner clock of an admitted substitution is at least the threshold at the
limiting ordinary point. -/
theorem additiveA_innerClock_limit (G : PrimitiveFlagMap (.additiveA S C) D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v) :
    C.threshold ≤ v.value b := by
  have hlim : Tendsto (fun q => v.value (fun j => D.reference q (Fin.castAdd k j)))
      atTop (𝓝 (v.value b)) :=
    ((v.analytic b D.ordinary_contains).continuousAt.tendsto).comp D.ordinary_limit
  have hle : ∀ q, C.threshold ≤ v.value (fun j => D.reference q (Fin.castAdd k j)) := by
    intro q
    have href : D.reference q ∈ D.domain :=
      ⟨D.reference_ordinary q, D.reference_free q⟩
    have hadm := (C.admitted (G.arguments (D.reference q))).mp
      (G.admitted (D.reference q) href)
    have hadm' : C.threshold < (C.layout (G.arguments (D.reference q))).1 ∧
        4 * (C.layout (G.arguments (D.reference q))).1 <
          (C.layout (G.arguments (D.reference q))).2.1 ∧
        |(C.layout (G.arguments (D.reference q))).2.2.1| < C.amplitude ∧
        ‖(C.layout (G.arguments (D.reference q))).2.2.2.1‖ < C.amplitude ∧
        |(C.layout (G.arguments (D.reference q))).2.2.2.2.1| < C.amplitude ∧
        ‖(C.layout (G.arguments (D.reference q))).2.2.2.2.2 - S.parameterCenter‖ <
          C.parameterSlack := hadm
    rcases hlay : C.layout (G.arguments (D.reference q)) with ⟨q₀, Q₀, δ₀, χ₀, v₀, η₀⟩
    rw [hlay] at hadm'
    have hclock := G.clock_identity (D.reference q) href 0
    rw [hv] at hclock
    have hq₀ : (PrimitiveCertificate.additiveA S C).clock 0 (G.arguments (D.reference q)) = q₀ := by
      dsimp [PrimitiveCertificate.clock]
      rw [hlay]
    dsimp [ClockExpression.eval] at hclock
    rw [hq₀] at hclock
    rw [hclock] at hadm'
    exact hadm'.1.le
  exact ge_of_tendsto hlim (Eventually.of_forall hle)

end Hilbert16.AdditiveA
