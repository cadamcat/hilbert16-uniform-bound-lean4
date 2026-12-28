import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
/-! # Later-order chart controls of a family of chart tests, from common starts

A family of selected chart tests is continued to later finite requests on the same paths. A later
request may ask for a higher finite order; the source then takes the path estimates, the background
Taylor controls and the ordinary-test jets of that order on the same paths, with starts farther out
(`02-flags.tex:352–407`; `03-separation.tex:1211–1218,1277–1284`). There is no uniformity over the
order (`03-separation.tex:1237`), but for each fixed order the controls of the family's paths hold
with common constants from a common offset of the working anchors: the paths form one explicit
family whose controlled variations exist at every finite order (`ChartVariationSupply`,
`UniformPathEstimates`). `ChartFamilyStarts` records this for each order, with its own control order
`J ≥ N + 2` and its own offset. The return time to a smaller ordinary neighbourhood is individual to
each test and is not part of it (`03-separation.tex:106–112`).
Source: 02-flags.tex:338–407; 03-separation.tex:91–112,1211–1299.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The chart controls of order `N` of one chart test from the start `S₀`, with the given common
constants: a retained chart path of the test whose chart determination is the test's, the path
estimates of order `N` on the width `width` from `S₀` (constant, polylog power, error and
exceptional errors bounded by the given ones), the chart backgrounds controlled at order `J` on the
angular ranges from `S₀` (constants bounded by `constant`), and an ordinary test of order `N` with
the test's ordinary function, starting within one unit after `S₀` inside the chart region, whose
positive-order real jets are bounded by `jetModulus`; and the derivative of the ordinary function
is bounded by `constant` on those angular ranges. Its start follows `S₀`, so the controls of
order `N` reach every real point beyond `S₀ + 1` of the path (the start of the order-`N` ordinary
test is uniform as anchors recede, 03-separation.tex:91–98; only the return to a smaller ordinary
neighbourhood is individual, 03-separation.tex:110–112).
Source: 02-flags.tex:338–407; 03-separation.tex:91–105,1211–1218; 04-calculus.tex:34–77. -/
def ChartPathControlFrom (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (t : PacketTest F n b R) (N J : ℕ) (width constant : ℝ) (polylogPower : ℕ)
    (error : VanishingModulus) (exceptional : ℕ → VanishingModulus)
    (jetModulus : VanishingModulus) (S₀ : ℝ) : Prop :=
  ∃ Cx : ChartPathContext E t.path t.ordinary.value,
    (∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) ∧
    (∃ H : PathEstimates t.path (fun _ _ => chartDetermination E t.path t.ordinary.value
        Cx.region Cx.region_open Cx.analytic) N width S₀,
      H.constant ≤ constant ∧ H.polylogPower ≤ polylogPower ∧
      (∀ u, H.error.value u ≤ error.value u) ∧
      ∀ power u, (H.exceptional_error power).value u ≤ (exceptional power).value u) ∧
    (∀ j l : Fin m, ∃ c : ControlledBackground J, angularRange t.path j width S₀ ⊆ c.domain ∧
      Set.EqOn c.value (fun z => E.background (t.ordinary.value z) l)
        (angularRange t.path j width S₀) ∧
      (∀ u, c.reference u = (t.path.referenceBackground u l : ℂ)) ∧ c.constant ≤ constant) ∧
    (∃ O : OrdinaryTest n b N, O.value = t.ordinary.value ∧ S₀ ≤ O.start ∧ O.start ≤ S₀ + 1 ∧
      O.domain ⊆ Cx.region ∧
      ∀ (j : Fin n) (r : ℕ), 0 < r → r ≤ N → ∀ u : ℝ, (u : ℂ) ∈ O.domain →
        ‖realJet r (fun w => (O.real_reference w j : ℂ)) u‖ ≤ jetModulus.value u) ∧
    ∀ (j : Fin m) (z : ℂ), z ∈ angularRange t.path j width S₀ → ‖deriv t.ordinary.value z‖ ≤ constant

/-- Later-order chart controls of a family of chart tests from common starts: for every finite
order `N` there are a control order `J ≥ N + 2`, an offset `M ≥ 0`, a width and common constants
such that every member has the chart controls of order `N` (`ChartPathControlFrom`) from every start
at least its working anchor plus `M`. The witnesses depend on the order; nothing is uniform in it.
Source: 02-flags.tex:352–407; 03-separation.tex:91–112,1211–1218,1237,1277–1284. -/
def ChartFamilyPathStarts (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (t : ι → PacketTest F n b R) : Prop :=
  ∀ N : ℕ, ∃ (J : ℕ) (M width constant : ℝ) (polylogPower : ℕ) (error : VanishingModulus)
      (exceptional : ℕ → VanishingModulus) (jetModulus : VanishingModulus),
    N + 2 ≤ J ∧ 0 ≤ M ∧ 4 ≤ width ∧
    ∀ (i : ι) (S₀ : ℝ), (t i).workingAnchor + M ≤ S₀ →
      ChartPathControlFrom E (t i) N J width constant polylogPower error exceptional jetModulus S₀

/-- A selected chart family retains its common forward ordinary strip in
addition to the finite-order path controls. The strip concerns the literal
ordinary tests of the family. Source: 04-calculus.tex:46–77,746–784. -/
def ChartFamilyStarts (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (t : ι → PacketTest F n b R) : Prop :=
  ChartFamilyPathStarts E t ∧
    OrdinaryForwardUnitStrip (fun i => (t i).ordinary) (fun i => (t i).workingAnchor)

/-- Selecting members preserves both common start controls. -/
theorem ChartFamilyStarts.reindex {R : PacketRequest m n k b} {ι κ : Type}
    {t : ι → PacketTest F n b R} (H : ChartFamilyStarts E t) (index : κ → ι) :
    ChartFamilyStarts E (fun i => t (index i)) := by
  refine ⟨?_, H.2.restrictForward index (fun _ => rfl) (fun _ => le_rfl) (fun _ _ _ h => h)⟩
  intro N
  obtain ⟨J, M, width, bound, power, error, exceptional, jet, hJ, hM, hw, control⟩ := H.1 N
  exact ⟨J, M, width, bound, power, error, exceptional, jet, hJ, hM, hw,
    fun i => control (index i)⟩

/-- The certificate of the families of selected chart states that the chart path supply produces
and continues: their labels grow at the chart's growth constants, and their members have the
later-order chart controls from common starts.
Source: 03-separation.tex:91–112,1211–1299,1335–1374; 04-calculus.tex:288–304. -/
def SuppliedFreeCertified (X : ChartDispersal A word array E) {V : PacketAvailability X.core X.plan}
    {rateConstant : ℝ} (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R) :
    Prop :=
  S.LabelGrowth X.growthBound ∧ ChartFamilyStarts E S.family.test

end Hilbert16.OneRateLayers.PathSupply
