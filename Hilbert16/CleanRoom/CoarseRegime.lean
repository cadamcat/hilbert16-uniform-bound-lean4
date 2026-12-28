import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialUpper
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.CleanRoom.ZeroExit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unscaled scalar at the immediate coarse exit

For a fixed tolerance take one further power of the pure width
monomial. It absorbs the bounded normalized scalar and the cost of
the positive regular unit on every regime. If the formal arrays
vanish, separation gives exact zeros on each of those tails.
Source: `05-elimination.tex:636–649,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {J : Endpoint source}
  {i : Fin (J.d + 1)} {w : StageWidth J}

theorem Width.Regular.unit_on_regime (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J) (B : PacketRegimeWitness J.field.core) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (J.history.value w.unit ∘ B.point) atTop (𝓝 c) := by
  obtain ⟨ok, _, _⟩ := (calculus.1 J).1 _ reg.1
  obtain ⟨c, pos, lim⟩ := reg.2.2
  have conv := J.history.tendsto_on_regime w.unit ok reg.2.1 J.anchors true
  have same := tendsto_nhds_unique conv (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
  have tail := J.history.tendsto_on_regime w.unit ok reg.2.1 B true
  rw [same] at tail
  exact ⟨c, pos, Complex.continuous_re.continuousAt.tendsto.comp tail⟩

theorem Endpoint.zero_on_regime (zero : (J.slots i).core.tree.array.IsZero)
    (B : PacketRegimeWitness J.field.core) :
    ∀ᶠ a in atTop, (J.slots i).value (B.point a) = 0 := by
  let W := packetRestriction_regime_tail (J.history.compatible i) B 0
    (fun a => (J.history.slot_domain i).symm.subset (B.admissible a))
  obtain ⟨R, _, hR⟩ := realZeroSeparation (J.history.laws i).choose zero
    (PacketRequest.nonempty J.m J.n J.k J.b).some
  apply packetRegime_eventually_of_targets W R (fun x => (J.slots i).value x = 0)
  intro Q
  filter_upwards [hR Q] with a ha
  rw [Target.actual (P := J.slots i) Q] at ha
  exact Complex.ofReal_eq_zero.mp ha

theorem Endpoint.coarse_on_regime (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J) (B : PacketRegimeWitness J.field.core)
    (small : ∀ nz : ¬ (J.slots i).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize i nz a| ≤ w.current J (J.anchors.point a) ^ N) (M : ℕ) :
    ∀ᶠ a in atTop, 0 < w.current J (B.point a) ∧
      |(J.slots i).value (B.point a)| ≤ w.current J (B.point a) ^ M := by
  obtain ⟨c, pc, unit⟩ := reg.unit_on_regime calculus B
  have positive : ∀ᶠ a in atTop, 0 < w.current J (B.point a) := by
    filter_upwards [unit.eventually (lt_mem_nhds pc)] with a ha
    rw [Width.current_product]
    exact mul_pos ha (Real.exp_pos _)
  by_cases zero : (J.slots i).core.tree.array.IsZero
  · filter_upwards [positive, zero_on_regime zero B] with a ha hz
    rw [hz, abs_zero]
    exact ⟨ha, pow_nonneg ha.le _⟩
  obtain ⟨ok, _, _, ⟨L⟩, _, actual⟩ := J.leading_normalization calculus i zero
  let Q := (J.history.packet (J.division i zero)).get ok
  have cut := (J.history.packet_result _ (Option.some_get ok).symm).1
  have lim := limit_at_anchors (P := J.field) (A := B) cut L true
  have decay := strict_monomial_decay J.field B w.strict
  have pay := decay.mul lim.norm
  rw [zero_mul] at pay
  filter_upwards [positive, packetRestriction_eventually_mem_regime cut B
      (PacketRequest.nonempty J.m J.n J.k J.b).some,
    negligible_monomial reg zero (small zero) B (M + 1),
    pay.eventually_lt (unit.pow M) (pow_pos pc _)] with a pos inside bound cost
  let x := B.point a
  let d := J.field.monomial (exponentOfCoordinates J.m w.exponent) x
  have pd : 0 < d := Real.exp_pos _
  have estimate : d * |Q.value x| ≤ J.history.value w.unit x ^ M := by
    rw [Complex.norm_real, Real.norm_eq_abs] at cost
    exact cost.le
  refine ⟨pos, ?_⟩
  have first : 0 < J.field.monomial (J.firstExponent i zero) x := Real.exp_pos _
  change |(J.slots i).value x| ≤ w.current J x ^ M
  rw [actual x inside, abs_mul, abs_of_pos first, Width.current_product J w x, mul_pow]
  calc
    _ ≤ d ^ (M + 1) * |Q.value x| := mul_le_mul_of_nonneg_right bound (abs_nonneg _)
    _ = (d * |Q.value x|) * d ^ M := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right estimate (pow_nonneg pd.le _)

#print axioms Width.Regular.unit_on_regime
#print axioms Endpoint.zero_on_regime
#print axioms Endpoint.coarse_on_regime

end Hilbert16.CleanRoom
