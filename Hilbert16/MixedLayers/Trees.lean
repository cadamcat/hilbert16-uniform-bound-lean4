import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients2Statement
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.MajorantDouble
import Hilbert16.MixedLayers.Pending.TreeWeightAnalytic
import Hilbert16.MixedLayers.Pending.TreeWeightBound
import Hilbert16.MixedLayers.TreeExpansion
import Hilbert16.MixedLayers.TreeGeometric
import Hilbert16.MixedLayers.TreeIdentification
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Ordered-tree coefficients of the mixed scalar fields

The explicit Cauchy majorants are geometric in the mass after factorial
compensation of chronological orderings, for small fixed amplitude and input
rooms. The ordered-tree series of the original kernel converges to its actual
output with its exact homogeneous free term.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Factorial-compensated geometric bounds for the explicit majorants on small
fixed rooms: the planar tree count is exponential in the event number, every
event has a fast factor, and the total arity is bounded by the mass.
Source: `08-mixed.tex:363–382`. -/
theorem exists_mixedTreeMajorant_geometric :
    ∃ amplitude₀ inputRadius₀ : MixedRoomData → ℝ,
      (∀ D, 0 < amplitude₀ D ∧ 0 < inputRadius₀ D) ∧ ∀ S : MixedSpec,
      ∀ amplitude inputRadius : ℝ, 0 < amplitude → amplitude ≤ amplitude₀ (mixedRoomData S) →
        0 < inputRadius → inputRadius ≤ inputRadius₀ (mixedRoomData S) →
        Summable (fun T : OrderedMixedTree S =>
          mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ)) ∧
        ∀ M : ℕ, (∑' T : OrderedMixedTree S, if T.mass = M then
          mixedTreeMajorant S amplitude inputRadius T / (T.eventCount.factorial : ℝ) else 0) ≤
            (1 / 2 : ℝ) ^ M := by
  obtain ⟨a₁f, ρ₁f, hpos, hsum'⟩ := exists_summable_mixedTreeMajorant
  refine ⟨fun D => a₁f D / 2, fun D => ρ₁f D / 2,
    fun D => ⟨half_pos (hpos D).1, half_pos (hpos D).2⟩, fun S => ?_⟩
  have hsum := hsum' S
  set a₁ := a₁f (mixedRoomData S)
  set ρ₁ := ρ₁f (mixedRoomData S)
  have hnonneg : ∀ a ρ : ℝ, 0 ≤ a → 0 ≤ ρ → ∀ T : OrderedMixedTree S,
      0 ≤ mixedTreeMajorant S a ρ T / (T.eventCount.factorial : ℝ) := fun a ρ ha hρ T =>
    div_nonneg (mixedTreeMajorant_nonneg S ha hρ T) (Nat.cast_nonneg _)
  intro a ρ ha ha' hρ hρ'
  obtain ⟨hs, -⟩ := hsum a ρ ha.le (by linarith) hρ.le (by linarith)
  obtain ⟨hs2, hle2⟩ := hsum (2 * a) (2 * ρ) (by positivity) (by linarith) (by positivity)
    (by linarith)
  refine ⟨hs, fun M => ?_⟩
  have hpt : ∀ T : OrderedMixedTree S,
      (if T.mass = M then mixedTreeMajorant S a ρ T / (T.eventCount.factorial : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ M * (mixedTreeMajorant S (2 * a) (2 * ρ) T / (T.eventCount.factorial : ℝ)) := by
    intro T
    split_ifs with hM
    · have h2 : (1 / 2 : ℝ) ^ M * 2 ^ M = 1 := by
        rw [← mul_pow]; norm_num
      rw [mixedTreeMajorant_double, hM, mul_div_assoc, ← mul_assoc, h2, one_mul]
    · exact mul_nonneg (by positivity) (hnonneg _ _ (by positivity) (by positivity) T)
  have hsM : Summable (fun T : OrderedMixedTree S =>
      if T.mass = M then mixedTreeMajorant S a ρ T / (T.eventCount.factorial : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun T => by split_ifs <;> [exact hnonneg _ _ ha.le hρ.le T; exact le_rfl])
      (fun T => by split_ifs <;> [exact le_rfl; exact hnonneg _ _ ha.le hρ.le T]) hs
  calc _ ≤ ∑' T : OrderedMixedTree S,
        (1 / 2 : ℝ) ^ M * (mixedTreeMajorant S (2 * a) (2 * ρ) T / (T.eventCount.factorial : ℝ)) :=
        Summable.tsum_le_tsum hpt hsM (hs2.mul_left _)
    _ = (1 / 2 : ℝ) ^ M * ∑' T : OrderedMixedTree S,
        mixedTreeMajorant S (2 * a) (2 * ρ) T / (T.eventCount.factorial : ℝ) := tsum_mul_left
    _ ≤ (1 / 2 : ℝ) ^ M * 1 := by gcongr
    _ = (1 / 2 : ℝ) ^ M := mul_one _

/-- For small fixed rooms the ordered-tree series is the actual kernel output:
Picard expansion of the integral equation, one fast profile integral per event,
and identification with the actual solution by uniqueness.
Source: `08-mixed.tex:306–325,1491–1508`. -/
theorem exists_mixedTree_realExpansion : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, ∃ amplitude₁ inputRadius₁ parameterRadius₁ : ℝ,
      κ (mixedRoomData S) ≤ amplitude₁ ∧ κ (mixedRoomData S) ≤ inputRadius₁ ∧
      κ (mixedRoomData S) ≤ parameterRadius₁ ∧
      0 < amplitude₁ ∧ 16 * amplitude₁ < S.profileRadius ∧
      0 < inputRadius₁ ∧ 16 * inputRadius₁ < S.stateRadius ∧
      0 < parameterRadius₁ ∧ 16 * parameterRadius₁ < S.parameterRadius ∧
      MixedTreeRealExpansion S amplitude₁ inputRadius₁ parameterRadius₁ := by
  obtain ⟨κ₁, hκ₁, hsum'⟩ := exists_mixedTree_summable
  obtain ⟨κ₂, hκ₂, hid'⟩ := exists_mixedTree_identification
  refine ⟨fun D => min (κ₁ D) (κ₂ D), fun D => lt_min (hκ₁ D) (hκ₂ D), fun S => ?_⟩
  obtain ⟨a₁, i₁, p₁, ka₁, ki₁, kp₁, ha₁, ha₁', hi₁, hi₁', hp₁, hp₁', hsum⟩ := hsum' S
  obtain ⟨a₂, i₂, p₂, ka₂, ki₂, kp₂, ha₂, ha₂', hi₂, hi₂', hp₂, hp₂', hid⟩ := hid' S
  refine ⟨min a₁ a₂, min i₁ i₂, min p₁ p₂, min_le_min ka₁ ka₂, min_le_min ki₁ ki₂,
    min_le_min kp₁ kp₂, lt_min ha₁ ha₂,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) ha₁',
    lt_min hi₁ hi₂,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hi₁',
    lt_min hp₁ hp₂,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hp₁', ?_⟩
  intro a K C hA hI hP x hx
  have hs := hsum a K C (hA.trans (min_le_left _ _)) (hI.trans (min_le_left _ _))
    (hP.trans (min_le_left _ _)) x hx
  have he := hid a K C (hA.trans (min_le_right _ _)) (hI.trans (min_le_right _ _))
    (hP.trans (min_le_right _ _)) x hx
  rcases hlay : C.layout x with ⟨L, W, e, d, z, η⟩
  simp only [hlay] at hs he ⊢
  exact (he hs) ▸ hs.hasSum

/-- The canonical ordered-tree coefficients on explicit rooms: every room
choice is a positive function of the room data only (the field enters through
its bound and its radii). Source: `08-mixed.tex:54–64,209–343,1491–1508`. -/
theorem exists_explicit_mixedTreeCoefficients : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, ∃ G : MixedTreeCoefficients S,
      κ (mixedRoomData S) ≤ G.amplitude ∧ κ (mixedRoomData S) ≤ G.inputRadius ∧
        κ (mixedRoomData S) ≤ G.parameterRadius := by
  obtain ⟨a₀f, i₀f, hpos₀, hgeo'⟩ := exists_mixedTreeMajorant_geometric
  obtain ⟨κ₁, hκ₁, hexp'⟩ := exists_mixedTree_realExpansion
  refine ⟨fun D => min (min (a₀f D) (i₀f D)) (κ₁ D),
    fun D => lt_min (lt_min (hpos₀ D).1 (hpos₀ D).2) (hκ₁ D), fun S => ?_⟩
  have hgeo := hgeo' S
  obtain ⟨ha₀, hi₀⟩ := hpos₀ (mixedRoomData S)
  obtain ⟨a₁, i₁, p₁, ka₁, ki₁, kp₁, ha₁, ha₁', hi₁, hi₁', hp₁, hp₁', hexp⟩ := hexp' S
  set a₀ := a₀f (mixedRoomData S)
  set i₀ := i₀f (mixedRoomData S)
  set a := min a₀ a₁ with ha_def
  set i := min i₀ i₁ with hi_def
  have ha : 0 < a := lt_min ha₀ ha₁
  have hi : 0 < i := lt_min hi₀ hi₁
  have ha' : 16 * a < S.profileRadius := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ha₁'
  have hi' : 16 * i < S.stateRadius := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hi₁'
  obtain ⟨hsum, hgeom⟩ := hgeo a i ha (min_le_left _ _) hi (min_le_left _ _)
  refine ⟨{
    amplitude := a
    amplitude_positive := ha
    amplitude_inside := ha'
    inputRadius := i
    input_positive := hi
    input_inside := hi'
    parameterRadius := p₁
    parameter_positive := hp₁
    parameter_inside := hp₁'
    ratio := 1 / 2
    ratio_positive := by norm_num
    ratio_small := by norm_num
    majorant := mixedTreeMajorant S a i
    majorant_nonnegative := mixedTreeMajorant_nonneg S ha.le hi.le
    analytic := fun T => mixedTree_weight_analytic S ha ha' hi hi' hp₁ hp₁' T
    majorizes := fun T x hx => mixedTree_weight_le_majorant S ha ha' hi hi' hp₁ hp₁' T x hx
    summable := hsum
    geometric := hgeom
    real_expansion := (hexp.mono (min_le_right _ _) (min_le_right _ _) le_rfl) }, ?_, ?_, ?_⟩
  · exact le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans ka₁)
  · exact le_min ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans ki₁)
  · exact (min_le_right _ _).trans kp₁

end Hilbert16.MixedLayers

namespace Hilbert16.Blueprint.Packages

/-- The ordered planar-tree expansion of the actual mixed integral equation,
with common analytic rooms and factorial-compensated geometric majorants.
Source: `08-mixed.tex:209–343,363–382,1491–1508`. -/
theorem mixed_tree_coefficients_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.mixed_tree_coefficients_wiredStatement :=
  Hilbert16.MixedLayers.exists_explicit_mixedTreeCoefficients

#print axioms Hilbert16.Blueprint.Packages.mixed_tree_coefficients_proof

end Hilbert16.Blueprint.Packages
