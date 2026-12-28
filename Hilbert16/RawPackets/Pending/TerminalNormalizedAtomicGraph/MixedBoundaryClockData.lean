import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFieldIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryRationalSlope
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundarySpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeBoundaryAlternative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RatioLimitSelection
/-! # Actual boundary inputs select a zero-slope clock normalization -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The clock shear and new rate data are constructed from the original
admitted family. Its oriented second clock is positive on the entire old
domain and has one selected finite or divergent limit. -/
structure MixedBoundaryClockData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) where
  root : ℚ
  root_positive : 0 < root
  sign : ℚ
  sign_unit : sign = 1 ∨ sign = -1
  undamped : S.damped = false
  ratio : Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 (root : ℝ))
  side : ∀ x ∈ K.domain, 0 < (sign : ℝ)*((C.layout x).2.1/(C.layout x).1-(root : ℝ))
  left : ∀ j, 0 ≤ (mixedBoundaryRates S.left root sign).intercept j ∧
    ((mixedBoundaryRates S.left root sign).intercept j = 0 → 0 < (mixedBoundaryRates S.left root sign).slope j)
  right : ∀ j, 0 ≤ (mixedBoundaryRates S.right root sign).intercept j ∧
    ((mixedBoundaryRates S.right root sign).intercept j = 0 → 0 < (mixedBoundaryRates S.right root sign).slope j)
  fast_left : ∀ j ∈ S.left.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.left root sign).intercept j : ℝ)
  fast_right : ∀ j ∈ S.right.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.right root sign).intercept j : ℝ)
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  second_limit :
    (∃ w : ℝ, 0 ≤ w ∧ Tendsto
      (fun n => (mixedBoundaryArguments S root sign (C.layout (sequence (subsequence n)))).2.1) atTop (𝓝 w)) ∨
    Tendsto (fun n => (mixedBoundaryArguments S root sign (C.layout (sequence (subsequence n)))).2.1) atTop atTop

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a}

namespace MixedBoundaryClockData

def spec (D : MixedBoundaryClockData C sequence) : MixedSpec :=
  mixedBoundarySpec S D.root D.sign D.left D.right D.fast_left D.fast_right

def arguments (D : MixedBoundaryClockData C sequence) (x : Space a) : MixedFiniteParameters D.spec :=
  mixedBoundaryArguments S D.root D.sign (C.layout x)

theorem arguments_ratio (D : MixedBoundaryClockData C sequence) {x : Space a} (hL : (C.layout x).1 ≠ 0) :
    (D.arguments x).2.1/(D.arguments x).1 =
      (D.sign : ℝ)*((C.layout x).2.1/(C.layout x).1-(D.root : ℝ)) := by
  change ((D.sign : ℝ)*((C.layout x).2.1-(D.root : ℝ)*(C.layout x).1))/(C.layout x).1 = _
  field_simp
  <;> ring

theorem arguments_positive (D : MixedBoundaryClockData C sequence) {x : Space a} (hx : x ∈ K.domain) :
    0 < (D.arguments x).1 ∧ 0 < (D.arguments x).2.1 := by
  have hL := ((C.admitted x).mp hx).1
  refine ⟨hL,?_⟩
  have hratio : 0 < (D.arguments x).2.1/(D.arguments x).1 := by
    rw [D.arguments_ratio hL.ne']
    exact D.side x hx
  exact (div_pos_iff.mp hratio).resolve_right (fun h => (not_lt_of_ge hL.le) h.2) |>.1

theorem arguments_zero_ratio (D : MixedBoundaryClockData C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain) :
    Tendsto (fun n => (D.arguments (sequence n)).2.1/(D.arguments (sequence n)).1) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (D.sign : ℝ)*
      ((C.layout (sequence n)).2.1/(C.layout (sequence n)).1-(D.root : ℝ))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      (tendsto_const_nhds (x := (D.sign : ℝ))).mul (D.ratio.sub_const (D.root : ℝ))
  exact hlim.congr' (Eventually.of_forall fun n =>
    (D.arguments_ratio ((C.admitted _).mp (admitted n)).1.ne').symm)

theorem zero_rates (D : MixedBoundaryClockData C sequence) : MixedUndampedSlopeData D.spec 0 := by
  refine ⟨le_rfl,by norm_num,fun _ => D.spec.zero_limit_rates rfl rfl,?_,?_⟩
  · intro j hj
    exact (half_le_self D.spec.fastLower_positive.le).trans (D.spec.fast_rates.1 j hj)
  · intro j hj
    exact (half_le_self D.spec.fastLower_positive.le).trans (D.spec.fast_rates.2 j hj)

end MixedBoundaryClockData

/-- Original positive-boundary data supply the rational signed clock
normalization and select its finite or divergent second clock. No rate,
source, admission or transformed-limit service is an input.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem mixed_boundary_clock_data_exists (admitted : ∀ n, sequence n ∈ K.domain)
    (boundary : MixedUndampedPositiveBoundaryData C sequence) : Nonempty (MixedBoundaryClockData C sequence) := by
  obtain ⟨q,ε,hq,hε,hdamp,ratio,side⟩ := mixed_boundary_rational_side C admitted boundary
  obtain ⟨hl,hr,hfl,hfr⟩ := mixed_boundary_shifted_rates C admitted q ε hε ratio side
  have positive (n : ℕ) : 0 < (mixedBoundaryArguments S q ε (C.layout (sequence n))).2.1 := by
    let L : ℝ := (C.layout (sequence n)).1
    let W : ℝ := (C.layout (sequence n)).2.1
    have hL : 0 < L := ((C.admitted _).mp (admitted n)).1
    have heq : (ε : ℝ)*(W-(q : ℝ)*L) = ((ε : ℝ)*(W/L-(q : ℝ)))*L := by
      field_simp [hL.ne']
      <;> ring
    change 0 < (ε : ℝ)*(W-(q : ℝ)*L)
    rw [heq]
    exact mul_pos (side _ (admitted n)) hL
  obtain ⟨σ,hσ,hlimit⟩ := nonnegative_ratio_limit_subsequence
    (fun n => (mixedBoundaryArguments S q ε (C.layout (sequence n))).2.1) (fun n => (positive n).le)
  exact ⟨⟨q,hq,ε,hε,hdamp,ratio,side,hl,hr,hfl,hfr,σ,hσ,hlimit⟩⟩

end Hilbert16.RawPackets
