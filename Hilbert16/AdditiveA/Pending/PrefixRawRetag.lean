import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.Retest.FormalArray
/-! # Raw-domain representatives at each flag lift -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A lift whose representatives share one domain and use the identity tag covers a point at every tag. -/
private theorem holomorphic_domain_retag {Tag : Type} {d : ℕ}
    {U : Set (ComplexSpace d)} {Fv : ComplexSpace d → ℂ}
    {hopen : IsOpen U} {hanalytic : AnalyticOnNhd ℂ Fv U}
    {g : LiftedFunction Tag d}
    (hg : g = ExactZeroCharts.holomorphicLiftedFunction Tag d U Fv hopen hanalytic)
    (r : g.Representative) (t : Tag) {x : ComplexSpace d}
    (hx : x ∈ g.domain r) :
    ∃ s, g.tag s = t ∧ x ∈ g.domain s := by
  obtain rfl := hg
  exact ⟨t, rfl, hx⟩

/-- The canonical prefix raw is the central jet up to the outer lead, and an identity-tagged
constant domain after it. -/
private theorem additivePrefixRaw_domain_retag (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) {g : LiftedFunction (FlagLift F) (n + k)}
    (hg : g = additivePrefixRaw hmodel X G word sign α)
    (r : g.Representative) (t : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ g.domain r) :
    ∃ s, g.tag s = t ∧ x ∈ g.domain s := by
  by_cases hle : α.1.val ≤ (additiveOuterLeadNode hmodel G).val
  · have hbranch : additivePrefixRaw hmodel X G word sign α =
        additiveCentral X (additiveChartData G) word := by
      unfold additivePrefixRaw
      exact dite_eq_left hle
    unfold additiveCentral at hbranch
    exact holomorphic_domain_retag (hg.trans hbranch) r t hx
  · unfold additivePrefixRaw at hg
    rw [dite_eq_right hle] at hg
    obtain rfl := hg
    exact ⟨t, rfl, hx⟩

/-- Every branch of the canonical additive raw — central, absent, terminal, prefix — has an
identity tag and a domain independent of the representative. The root test comes first, so the
case `m = 0` stays on the central jet. -/
private theorem additiveRaw_canonical_domain_retag (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) {g : LiftedFunction (FlagLift F) (n + k)}
    (hg : g = additiveRaw X (additiveChartData G) word
      (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign α)
    (r : g.Representative) (t : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ g.domain r) :
    ∃ s, g.tag s = t ∧ x ∈ g.domain s := by
  classical
  let Y := additiveChartData G
  let tree := additiveTree X G word (additivePrefixData_mk hmodel X G word)
  let pref := additivePrefixRaw hmodel X G word
  have hraw : g = additiveRaw X Y word tree pref sign α := hg
  by_cases hroot : α.1 = 0
  · have hbranch : additiveRaw X Y word tree pref sign α = additiveCentral X Y word := by
      unfold additiveRaw
      exact ite_eq_left hroot
    unfold additiveCentral at hbranch
    exact holomorphic_domain_retag (hraw.trans hbranch) r t hx
  · by_cases habsent : labelAbsent_local tree sign α
    · have hbranch : additiveRaw X Y word tree pref sign α =
          zeroLifted_local (FlagLift F) (n + k) := by
        unfold additiveRaw
        rw [ite_eq_right hroot, ite_eq_left habsent]
      unfold zeroLifted_local at hbranch
      exact holomorphic_domain_retag (hraw.trans hbranch) r t hx
    · by_cases hterminal : α.1 = Fin.last m
      · have hbranch : additiveRaw X Y word tree pref sign α =
            ordinaryCoefficientLift_local
              (flagCoefficient_local ((tree.array sign).coeff
                (exponentOfCoordinates m (leafExponent_local α hterminal))))
              (FlagLift F) := by
          unfold additiveRaw
          rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_left hterminal]
        unfold ordinaryCoefficientLift_local at hbranch
        exact holomorphic_domain_retag (hraw.trans hbranch) r t hx
      · have hbranch : additiveRaw X Y word tree pref sign α = pref sign α := by
          unfold additiveRaw
          rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hterminal]
        exact additivePrefixRaw_domain_retag hmodel X G word sign α (hraw.trans hbranch) r t hx

/-- Every covered point of a canonical additive raw has a representative at every flag lift.

Proof sketch. Unfold the raw of `additivePrefixJet`, `additiveRawJet` and `additiveRaw`.
Split into central, absent, terminal coefficient and prefix branches. The first three are
`holomorphicLiftedFunction`, with representative type `FlagLift F`, identity tag and constant
domain. The prefix branch unfolds `additivePrefixData_mk` and `additivePrefixRaw`: its
central case has the same form, and the other case explicitly has the same representative,
tag and domain fields. Choose the requested lift itself and retain the domain hypothesis.
Source: `03-separation.tex:62–76`; `06-additive.tex:1209–1434`. -/
theorem additivePrefix_raw_domain_retag (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let J := additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)
    ∀ sign (α : PacketLabel m) (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
      ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s := by
  intro J sign α r t x hx
  exact additiveRaw_canonical_domain_retag hmodel X G word sign α rfl r t hx

end Hilbert16.AdditiveA
