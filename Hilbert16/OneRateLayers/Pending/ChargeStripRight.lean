import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeStripBasics
import Hilbert16.OneRateLayers.EndpointTransformBasics
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.Pending.EndpointTransformBounds
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The right-endpoint charge strip
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Task sheet. source: `07-regular.tex:334–397` (endpoint arguments `(e, d ζ^b)` and `(e ζ^a, d)`, charge budget), `07-regular.tex:184–303`.
Idea: reindex each fast index by its left and right parts. If it is retained at `K'`, one part has charge at most `K'`; positivity of the charge weights bounds every coordinate of that part by `K'`. The two finite families of bounded side parts therefore give summable majorants through `N.majorizes`, `N.summable`, and the endpoint monomial radius bound. On the strip `chargeRetained K' ∧ ¬ chargeRetained K`, `omitted_charge_lower_bounds` gives both charges at least `K + 1`; at slow time zero `fastMonomial (layerEndpointRight S w ζ) μ = fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ layerRightCharge S μ`, so the strip terms carry `‖ζ‖ ^ (K + 1)`. The bound for each slow order is the sum of the two side-majorant tsums; sum those bounds with `‖h‖ ≤ 1` over `j < J`. -/
private theorem chargeTransform_single_strip_right {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) {K K' : ℕ} (hK : K ≤ K')
    (j : ℕ) (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OneRatePoint S.ordinaryDimension) (ζ : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖ζ‖ ≤ 1 →
      ‖(∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
          N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
        (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
          N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0)‖ ≤
        C * ‖ζ‖ ^ (K + 1) := by
  classical
  let Pair : Type := (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)
  let LeftIndex : Type := {m : Fin S.left.count → ℕ // ∀ i, m i ≤ K'}
  let RightIndex : Type := {n : Fin S.right.count → ℕ // ∀ i, n i ≤ K'}
  let leftMajorant : Pair → ℝ := fun p =>
    if h : ∀ i, p.1 i ≤ K' then
      N.majorant true (.left p.1) j p.2 *
        N.fastRadius ^ (additiveFastDegree p.1 + additiveFastDegree p.2)
    else 0
  let rightMajorant : Pair → ℝ := fun p =>
    if h : ∀ i, p.2 i ≤ K' then
      N.majorant true (.right p.2) j p.1 *
        N.fastRadius ^ (additiveFastDegree p.2 + additiveFastDegree p.1)
    else 0
  let leftEmbed : LeftIndex × (Fin S.right.count → ℕ) → Pair :=
    fun p => (p.1.1, p.2)
  let rightEmbed : RightIndex × (Fin S.left.count → ℕ) → Pair :=
    fun p => (p.2, p.1.1)
  have hleftFamily : Summable (fun p : LeftIndex × (Fin S.right.count → ℕ) =>
      N.majorant true (.left p.1.1) j p.2 *
        N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)) := by
    simpa [LeftIndex] using
      EndpointBasics.summable_leftSideMajorantFamily (S := S) (N := N) K' j
  have hrightFamily : Summable (fun p : RightIndex × (Fin S.left.count → ℕ) =>
      N.majorant true (.right p.1.1) j p.2 *
        N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)) := by
    simpa [RightIndex] using
      EndpointBasics.summable_rightSideMajorantFamily (S := S) (N := N) K' j
  have hleftInj : Function.Injective leftEmbed := by
    intro p q hpq
    rcases p with ⟨m, n⟩
    rcases q with ⟨m', n'⟩
    have hm : m.1 = m'.1 := congrArg (fun z : Pair => z.1) hpq
    have hn : n = n' := congrArg (fun z : Pair => z.2) hpq
    exact Prod.ext (Subtype.ext hm) hn
  have hrightInj : Function.Injective rightEmbed := by
    intro p q hpq
    rcases p with ⟨n, m⟩
    rcases q with ⟨n', m'⟩
    have hm : m = m' := congrArg (fun z : Pair => z.1) hpq
    have hn : n.1 = n'.1 := congrArg (fun z : Pair => z.2) hpq
    exact Prod.ext (Subtype.ext hn) hm
  have hleftZero : ∀ p ∉ Set.range leftEmbed, leftMajorant p = 0 := by
    intro p hp
    by_cases hb : ∀ i, p.1 i ≤ K'
    · exact False.elim (hp ⟨(⟨p.1, hb⟩, p.2), rfl⟩)
    · simp [leftMajorant, hb]
  have hrightZero : ∀ p ∉ Set.range rightEmbed, rightMajorant p = 0 := by
    intro p hp
    by_cases hb : ∀ i, p.2 i ≤ K'
    · exact False.elim (hp ⟨(⟨p.2, hb⟩, p.1), rfl⟩)
    · simp [rightMajorant, hb]
  have hleftComp (p : LeftIndex × (Fin S.right.count → ℕ)) :
      leftMajorant (leftEmbed p) =
        N.majorant true (.left p.1.1) j p.2 *
          N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2) := by
    rcases p with ⟨m, n⟩
    simp [leftMajorant, leftEmbed, m.property]
  have hrightComp (p : RightIndex × (Fin S.left.count → ℕ)) :
      rightMajorant (rightEmbed p) =
        N.majorant true (.right p.1.1) j p.2 *
          N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2) := by
    rcases p with ⟨n, m⟩
    simp [rightMajorant, rightEmbed, n.property]
  have hleftPull : Summable (fun p : LeftIndex × (Fin S.right.count → ℕ) =>
      leftMajorant (leftEmbed p)) := by
    have heq : (fun p : LeftIndex × (Fin S.right.count → ℕ) => leftMajorant (leftEmbed p)) =
        (fun p => N.majorant true (.left p.1.1) j p.2 *
          N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)) := by
      funext p
      exact hleftComp p
    rw [heq]
    exact hleftFamily
  have hrightPull : Summable (fun p : RightIndex × (Fin S.left.count → ℕ) =>
      rightMajorant (rightEmbed p)) := by
    have heq : (fun p : RightIndex × (Fin S.left.count → ℕ) => rightMajorant (rightEmbed p)) =
        (fun p => N.majorant true (.right p.1.1) j p.2 *
          N.fastRadius ^ (additiveFastDegree p.1.1 + additiveFastDegree p.2)) := by
      funext p
      exact hrightComp p
    rw [heq]
    exact hrightFamily
  have hleftSum : Summable leftMajorant :=
    (Function.Injective.summable_iff hleftInj hleftZero).mp hleftPull
  have hrightSum : Summable rightMajorant :=
    (Function.Injective.summable_iff hrightInj hrightZero).mp hrightPull
  have hleftNonneg (p : Pair) : 0 ≤ leftMajorant p := by
    dsimp [leftMajorant]
    split_ifs with hb
    · exact mul_nonneg (N.majorant_nonnegative true (.left p.1) j p.2)
        (pow_nonneg N.fast_positive.le _)
    · exact le_rfl
  have hrightNonneg (p : Pair) : 0 ≤ rightMajorant p := by
    dsimp [rightMajorant]
    split_ifs with hb
    · exact mul_nonneg (N.majorant_nonnegative true (.right p.2) j p.1)
        (pow_nonneg N.fast_positive.le _)
    · exact le_rfl
  let C : ℝ := (∑' p : Pair, leftMajorant p) + (∑' p : Pair, rightMajorant p)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (tsum_nonneg hleftNonneg) (tsum_nonneg hrightNonneg)
  refine ⟨C, hC, ?_⟩
  intro x ζ hx hζ
  let leftPart : LayerFastIndex S → (Fin S.left.count → ℕ) :=
    fun μ i => μ (Fin.castAdd S.right.count i)
  let rightPart : LayerFastIndex S → (Fin S.right.count → ℕ) :=
    fun μ i => μ (Fin.natAdd S.left.count i)
  let appendPair : Pair → LayerFastIndex S := fun p => Fin.append p.1 p.2
  let F : LayerFastIndex S → ℝ := fun μ =>
    leftMajorant (leftPart μ, rightPart μ) + rightMajorant (leftPart μ, rightPart μ)
  let A : LayerFastIndex S → ℂ := fun μ => fastMonomial (Fin.append w.1 w.2.1) μ
  let c : LayerFastIndex S → ℝ := fun μ => ‖A μ‖
  let E : ComplexSpace (layerFastDimension S) := layerEndpointRight S w ζ
  let H : LayerFastIndex S → ℝ := fun μ =>
    if chargeRetained S K' μ then ‖N.transform j μ x‖ * c μ else 0
  let f' : LayerFastIndex S → ℂ := fun μ =>
    if chargeRetained S K' μ then N.transform j μ x * fastMonomial E μ else 0
  let f : LayerFastIndex S → ℂ := fun μ =>
    if chargeRetained S K μ then N.transform j μ x * fastMonomial E μ else 0
  have hc_nonneg : ∀ μ, 0 ≤ c μ := by
    intro μ
    simp [c]
  have hc_le : ∀ μ, c μ ≤ N.fastRadius ^ additiveFastDegree μ := by
    intro μ
    exact EndpointBasics.norm_layerAmplitude_fastMonomial_le_radius B hw μ
  have hdecomp (μ : LayerFastIndex S) : Fin.append (leftPart μ) (rightPart μ) = μ := by
    exact Fin.append_castAdd_natAdd
  have hdegree (μ : LayerFastIndex S) : additiveFastDegree μ =
      additiveFastDegree (leftPart μ) + additiveFastDegree (rightPart μ) := by
    calc
      additiveFastDegree μ = additiveFastDegree (Fin.append (leftPart μ) (rightPart μ)) := by
        rw [hdecomp μ]
        rfl
      _ = additiveFastDegree (leftPart μ) + additiveFastDegree (rightPart μ) :=
        EndpointBasics.additiveFastDegree_append _ _
  have happendInj : Function.Injective appendPair := by
    intro p q hpq
    apply Prod.ext
    · funext i
      have h := congrFun hpq (Fin.castAdd S.right.count i)
      simpa [appendPair, Fin.append_left] using h
    · funext i
      have h := congrFun hpq (Fin.natAdd S.left.count i)
      simpa [appendPair, Fin.append_right] using h
  have happendZero : ∀ μ ∉ Set.range appendPair, F μ = 0 := by
    intro μ hμ
    exact False.elim (hμ ⟨(leftPart μ, rightPart μ), hdecomp μ⟩)
  have happendPull : Summable (fun p : Pair => F (appendPair p)) := by
    have heq : (fun p : Pair => F (appendPair p)) =
        (fun p : Pair => leftMajorant p + rightMajorant p) := by
      funext p
      simp [F, leftPart, rightPart, appendPair]
    rw [heq]
    exact hleftSum.add hrightSum
  have hFsum : Summable F :=
    (Function.Injective.summable_iff happendInj happendZero).mp happendPull
  have hFnonneg (μ : LayerFastIndex S) : 0 ≤ F μ := by
    dsimp [F]
    exact add_nonneg (hleftNonneg _) (hrightNonneg _)
  have hHdom (μ : LayerFastIndex S) : H μ ≤ F μ := by
    by_cases hret : chargeRetained S K' μ
    · have hkeep := hret
      rcases hret with hleft | hright
      · have hcoords : ∀ i, leftPart μ i ≤ K' := by
          intro i
          have hcoord := EndpointBasics.layerLeftCoordinate_le_of_charge_le
            (S := S) hleft i
          simpa [leftPart] using hcoord
        have hcoef : ‖N.transform j μ x‖ ≤
            N.majorant true (.left (leftPart μ)) j (rightPart μ) := by
          have h := N.majorizes true (.left (leftPart μ)) j (rightPart μ) x hx
          simpa [LayerTailRequest.index, hdecomp μ] using h
        have hterm : ‖N.transform j μ x‖ * c μ ≤
            leftMajorant (leftPart μ, rightPart μ) := by
          dsimp [leftMajorant]
          rw [if_pos hcoords]
          calc
            ‖N.transform j μ x‖ * c μ ≤
                N.majorant true (.left (leftPart μ)) j (rightPart μ) * c μ :=
              mul_le_mul_of_nonneg_right hcoef (hc_nonneg μ)
            _ ≤ N.majorant true (.left (leftPart μ)) j (rightPart μ) *
                N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left (hc_le μ)
                (N.majorant_nonnegative true (.left (leftPart μ)) j (rightPart μ))
            _ = N.majorant true (.left (leftPart μ)) j (rightPart μ) *
                N.fastRadius ^ (additiveFastDegree (leftPart μ) + additiveFastDegree (rightPart μ)) := by
              rw [hdegree μ]
        calc
          H μ = ‖N.transform j μ x‖ * c μ := by simp [H, hkeep]
          _ ≤ leftMajorant (leftPart μ, rightPart μ) := hterm
          _ ≤ F μ := by
            dsimp [F]
            exact le_add_of_nonneg_right (hrightNonneg (leftPart μ, rightPart μ))
      · have hcoords : ∀ i, rightPart μ i ≤ K' := by
          intro i
          have hcoord := EndpointBasics.layerRightCoordinate_le_of_charge_le
            (S := S) hright i
          simpa [rightPart] using hcoord
        have hcoef : ‖N.transform j μ x‖ ≤
            N.majorant true (.right (rightPart μ)) j (leftPart μ) := by
          have h := N.majorizes true (.right (rightPart μ)) j (leftPart μ) x hx
          simpa [LayerTailRequest.index, hdecomp μ] using h
        have hterm : ‖N.transform j μ x‖ * c μ ≤
            rightMajorant (leftPart μ, rightPart μ) := by
          dsimp [rightMajorant]
          rw [if_pos hcoords]
          calc
            ‖N.transform j μ x‖ * c μ ≤
                N.majorant true (.right (rightPart μ)) j (leftPart μ) * c μ :=
              mul_le_mul_of_nonneg_right hcoef (hc_nonneg μ)
            _ ≤ N.majorant true (.right (rightPart μ)) j (leftPart μ) *
                N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left (hc_le μ)
                (N.majorant_nonnegative true (.right (rightPart μ)) j (leftPart μ))
            _ = N.majorant true (.right (rightPart μ)) j (leftPart μ) *
                N.fastRadius ^ (additiveFastDegree (rightPart μ) + additiveFastDegree (leftPart μ)) := by
              rw [hdegree μ, Nat.add_comm]
        calc
          H μ = ‖N.transform j μ x‖ * c μ := by simp [H, hkeep]
          _ ≤ rightMajorant (leftPart μ, rightPart μ) := hterm
          _ ≤ F μ := by
            dsimp [F]
            exact le_add_of_nonneg_left (hleftNonneg (leftPart μ, rightPart μ))
    · simp [H, hret]
      exact hFnonneg μ
  have hHnonneg (μ : LayerFastIndex S) : 0 ≤ H μ := by
    dsimp [H]
    split_ifs
    · positivity
    · exact le_rfl
  have hHsum : Summable H := Summable.of_nonneg_of_le hHnonneg hHdom hFsum
  have hHsum_le : (∑' μ : LayerFastIndex S, H μ) ≤ C := by
    calc
      (∑' μ : LayerFastIndex S, H μ) ≤ ∑' μ : LayerFastIndex S, F μ :=
        hHsum.tsum_le_tsum hHdom hFsum
      _ = C := by
        dsimp [C]
        rw [EndpointBasics.tsum_layerIndex_eq_tsum_sidePair F]
        have hAppendEq : (fun p : Pair => F (Fin.append p.1 p.2)) =
            (fun p : Pair => leftMajorant p + rightMajorant p) := by
          funext p
          simp [F, leftPart, rightPart]
        rw [hAppendEq, Summable.tsum_add hleftSum hrightSum]
  have hmono (μ : LayerFastIndex S) : ‖fastMonomial E μ‖ ≤ c μ := by
    rw [show fastMonomial E μ = A μ * ζ ^ layerRightCharge S μ by
      dsimp [E, A]
      exact fastMonomial_layerEndpointRight w ζ μ]
    rw [norm_mul, norm_pow]
    dsimp [c]
    calc
      ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ * ‖ζ‖ ^ layerRightCharge S μ ≤
          ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ * 1 := by
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg ζ) hζ) (norm_nonneg _)
      _ = ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ := by ring
  have hnorm_f' (μ : LayerFastIndex S) : ‖f' μ‖ ≤ H μ := by
    by_cases hret : chargeRetained S K' μ
    · simp [f', H, hret, norm_mul]
      exact mul_le_mul_of_nonneg_left (hmono μ) (norm_nonneg (N.transform j μ x))
    · simp [f', H, hret]
  have hnorm_f (μ : LayerFastIndex S) : ‖f μ‖ ≤ H μ := by
    by_cases hret : chargeRetained S K μ
    · have hret' : chargeRetained S K' μ := by
        unfold chargeRetained at hret ⊢
        rcases hret with hleft | hright
        · exact Or.inl (le_trans hleft hK)
        · exact Or.inr (le_trans hright hK)
      simp [f, H, hret, hret', norm_mul]
      exact mul_le_mul_of_nonneg_left (hmono μ) (norm_nonneg (N.transform j μ x))
    · simp [f, H, hret]
      positivity
  have hf' : Summable f' := Summable.of_norm_bounded hHsum hnorm_f'
  have hf : Summable f := Summable.of_norm_bounded hHsum hnorm_f
  have hdiff : Summable (fun μ => f' μ - f μ) := hf'.sub hf
  let p : ℝ := ‖ζ‖ ^ (K + 1)
  have hp : 0 ≤ p := by positivity
  have hboundSummable : Summable (fun μ : LayerFastIndex S => p * H μ) := by
    simpa [p] using hHsum.mul_left p
  have hdiffBound (μ : LayerFastIndex S) : ‖f' μ - f μ‖ ≤ p * H μ := by
    by_cases hret : chargeRetained S K μ
    · have hret' : chargeRetained S K' μ := by
        unfold chargeRetained at hret ⊢
        rcases hret with hleft | hright
        · exact Or.inl (le_trans hleft hK)
        · exact Or.inr (le_trans hright hK)
      simp [f', f, H, p, hret, hret']
      positivity
    · by_cases hret' : chargeRetained S K' μ
      · have hcharge := (omitted_charge_lower_bounds (K := K) hret).2
        have hpow : ‖ζ‖ ^ layerRightCharge S μ ≤ ‖ζ‖ ^ (K + 1) :=
          pow_le_pow_of_le_one (norm_nonneg ζ) hζ hcharge
        simp only [f', f, H, p, if_pos hret', if_neg hret, sub_zero, norm_mul]
        rw [fastMonomial_layerEndpointRight w ζ μ]
        simp only [norm_mul, norm_pow]
        calc
          ‖N.transform j μ x‖ *
              (‖fastMonomial (Fin.append w.1 w.2.1) μ‖ * ‖ζ‖ ^ layerRightCharge S μ) ≤
              ‖N.transform j μ x‖ *
                (‖fastMonomial (Fin.append w.1 w.2.1) μ‖ * ‖ζ‖ ^ (K + 1)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (norm_nonneg _)
          _ = p * (‖N.transform j μ x‖ * c μ) := by
            simp [p, c]
            ring
      · simp [f', f, H, p, hret, hret']
  have hnorm_tsum := norm_tsum_le_tsum_norm hdiff.norm
  have hsum_le := hdiff.norm.tsum_le_tsum hdiffBound hboundSummable
  calc
    ‖(∑' μ, f' μ) - (∑' μ, f μ)‖ = ‖∑' μ, (f' μ - f μ)‖ := by
      rw [← hf'.tsum_sub hf]
    _ ≤ ∑' μ, ‖f' μ - f μ‖ := hnorm_tsum
    _ ≤ ∑' μ, p * H μ := hsum_le
    _ = p * ∑' μ, H μ := by rw [tsum_mul_left]
    _ ≤ p * C := mul_le_mul_of_nonneg_left hHsum_le hp
    _ = C * ‖ζ‖ ^ (K + 1) := by simp [p, mul_comm]

/-- The difference of the right-endpoint transforms at two charge budgets is bounded by the `(K + 1)`-st power of the layer
exponential: the omitted monomials carry that power of the right charge, and they lie in finitely many fixed-side tails with
summable majorants. -/
theorem chargeTransform_strip_right {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) {K K' : ℕ} (hK : K ≤ K')
    (J : ℕ) (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OneRatePoint S.ordinaryDimension) (ζ h : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖ζ‖ ≤ 1 → ‖h‖ ≤ 1 →
      ‖chargeTransform N K' J x (layerEndpointRight S w ζ) h -
        chargeTransform N K J x (layerEndpointRight S w ζ) h‖ ≤ C * ‖ζ‖ ^ (K + 1) := by
  let H : (j : ℕ) → ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OneRatePoint S.ordinaryDimension) (ζ : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖ζ‖ ≤ 1 →
      ‖(∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
          N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
        (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
          N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0)‖ ≤
        C * ‖ζ‖ ^ (K + 1) := fun j => chargeTransform_single_strip_right B hK j w hw
  let Cj : ℕ → ℝ := fun j => Classical.choose (H j)
  have hCj : ∀ j, 0 ≤ Cj j := by
    intro j
    exact (Classical.choose_spec (H j)).1
  have hCj_bound : ∀ j (x : OneRatePoint S.ordinaryDimension) (ζ : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖ζ‖ ≤ 1 →
      ‖(∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
          N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
        (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
          N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0)‖ ≤
        Cj j * ‖ζ‖ ^ (K + 1) := by
    intro j x ζ hx hζ
    exact (Classical.choose_spec (H j)).2 x ζ hx hζ
  refine ⟨∑ j ∈ Finset.range J, Cj j, Finset.sum_nonneg (fun j hj => hCj j), ?_⟩
  intro x ζ h hbox hζ hh
  have hsumEq :
      chargeTransform N K' J x (layerEndpointRight S w ζ) h -
        chargeTransform N K J x (layerEndpointRight S w ζ) h =
      ∑ j ∈ Finset.range J, h ^ j *
        ((∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
            N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
          (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
            N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0)) := by
    simp only [chargeTransform, mul_sub, Finset.sum_sub_distrib]
  calc
    ‖chargeTransform N K' J x (layerEndpointRight S w ζ) h -
        chargeTransform N K J x (layerEndpointRight S w ζ) h‖ =
        ‖∑ j ∈ Finset.range J, h ^ j *
          ((∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
              N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
            (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
              N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0))‖ := by
      rw [hsumEq]
    _ ≤ ∑ j ∈ Finset.range J, ‖h ^ j *
          ((∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
              N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
            (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
              N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, Cj j * ‖ζ‖ ^ (K + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hbound := hCj_bound j x ζ hbox hζ
      have hpow : ‖h‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg h) hh
      rw [norm_mul, norm_pow]
      calc
        ‖h‖ ^ j *
            ‖(∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
                N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
              (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
                N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0)‖ ≤
            1 * (Cj j * ‖ζ‖ ^ (K + 1)) := by
          calc
            _ ≤ 1 * ‖(∑' μ : LayerFastIndex S, if chargeRetained S K' μ then
                    N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0) -
                  (∑' μ : LayerFastIndex S, if chargeRetained S K μ then
                    N.transform j μ x * fastMonomial (layerEndpointRight S w ζ) μ else 0)‖ :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
            _ ≤ 1 * (Cj j * ‖ζ‖ ^ (K + 1)) :=
              mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = Cj j * ‖ζ‖ ^ (K + 1) := by ring
    _ = (∑ j ∈ Finset.range J, Cj j) * ‖ζ‖ ^ (K + 1) := by
      rw [Finset.sum_mul]

end Hilbert16.OneRateLayers
