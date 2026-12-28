import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ChainFactors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPairCut
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.SourceRequirements
/-! # One numerical cut for polynomial coefficient absorption -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Hilbert16.CleanRoom.JointGrowth Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b R ι} {u : ℕ} {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core (T.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin u),
    PacketEvaluation (Z e).core T → Prop}

variable (B : FrameEstimates T u Z seed Good)

private theorem frameCommonSourcePrecision :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∀ e, p₀ ≤ (B.bounds e).sourcePrecision := by
  classical
  let values : Finset ℝ := insert 1 (Finset.univ.image fun e : Fin u => (B.bounds e).sourcePrecision)
  have hne : values.Nonempty := Finset.insert_nonempty _ _
  let p₀ := values.inf' hne id
  refine ⟨p₀, ?_, Finset.inf'_le (s := values) id (Finset.mem_insert_self _ _), ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      exact (B.bounds e).sourcePrecision_positive
  · intro e
    exact Finset.inf'_le (s := values) id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))

private theorem frameNumericalSourceRawBound_local
    (p₀ : ℝ) (hp : 0 < p₀) (hp1 : p₀ ≤ 1)
    (hpB : ∀ e, p₀ ≤ (B.bounds e).sourcePrecision)
    (e e' : Fin u) (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds)
    (H : RateThreshold m) (eta c : ℝ) (heta : 0 ≤ eta)
    (hcross : NumericalCrossLossAt (B.bounds e).toUniformPacketBounds
      (B.bounds e).fixedSourceLossData src H eta c (B.crossJoinWeight e e'))
    (β : Space src.band.val)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ src.active) (hr : H.Ready (T.test src.member).path z.re)
    (paid : z ∈ (T.test src.member).mainRegion R (B.bounds e).threshold src.sign src.band β) :
    logPlusNorm (((B.evaluation e src.member).raw src.sign ⟨src.band.castSucc, β⟩).jet word z) ≤
      eta * (p₀⁻¹ * src.term.cost z) + c := by
  have inside := ((B.bounds e).coverage src.member z paid.1.2).1 _ _ paid.2
  have pos := src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
    (PacketSourceIndex.ready_of_mem_active hz) hz.2
  have transfer (cost : ℝ) (le : cost ≤ p₀⁻¹ * src.term.cost z) :
      eta * cost + c ≤ eta * (p₀⁻¹ * src.term.cost z) + c :=
    add_le_add (mul_le_mul_of_nonneg_left le heta) le_rfl
  cases tag : src.term.mechanism.joinIndex with
  | none =>
    have cut := (hcross.1 tag z hz hr).1 src.sign ⟨src.band.castSucc, β⟩ (.inl paid.2)
      word hw (by rw [PacketEvaluation.lossDomain_castSucc]; exact ⟨paid.1.1,inside⟩)
    exact cut.trans (transfer _ (le_mul_of_one_le_left pos.le ((one_le_inv₀ hp).mpr hp1)))
  | some j =>
    have key : j < src.band ∧ src.term.mechanism.baseline src.sign (T.test src.member) z =
        (T.test src.member).path.joinCost j z.re := by
      cases hm : src.term.mechanism with
      | cutoff => simp [hm,SourceMechanism.joinIndex] at tag
      | join j' lt =>
        have eq : j' = j := by simpa [hm,SourceMechanism.joinIndex] using tag
        subst j'
        exact ⟨lt,rfl⟩
    have loss := (hcross.2 j tag z hz hr).2.2.1 src.sign src.band β key.1 paid.2 word hw
      paid.1.1.1 inside
    apply loss.trans
    apply transfer
    have fee := src.term.cost_comparison z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2
    rw [key.2] at fee
    by_cases nonneg : 0 ≤ (T.test src.member).path.joinCost j z.re
    · have low : p₀ ≤ src.term.costLower :=
        (hpB e').trans ((B.bounds e').source_cost_lower _ _ _ _ _ _ _ _ _)
      exact (le_inv_mul_iff₀ hp).mpr ((mul_le_mul_of_nonneg_right low nonneg).trans fee)
    · exact (le_of_not_ge nonneg).trans (mul_pos (inv_pos.mpr hp) pos).le

/- Take a positive finite minimum p₀ of the source precisions and 1.
Set D₁,D₀ to the finite polynomial coefficient bounds and choose
eta = (1-lam)*p₀*p₀/(D₁+1). Use the selected cut for the fixed ordered pairs at this eta, keeping
every input baseline and the common cut.
Fix c = D₁*c_event+D₀ before all source/jet choices; apply the numerical raw
bound and polyChainFactors_coef_logLe, then p₀ ≤ each source precision. -/
/-- A single comparison cut absorbs the finite polynomial coefficients into
the unretained source precision. The coefficients are evaluated on a
common domain of the actual factors, with every prefix paid at this point.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:305–313,407–452. -/
theorem frameNumericalChainCoefficientAbsorption_with_tail {s : ℕ} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Nf : ℝ) (K : ℕ) (hNf : 0 ≤ Nf)
    (lam : ℝ) (hlam : lam < 1) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      (FrameRatePairLosses B → PaidByNumericalTail T B.commonThreshold H) ∧
      ∀ e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds)
        (inp : Fin s → Fin u) (L : Tag) (P : Space src.band.val → Prop) (D : Set ℂ)
        (E_in : ∀ e β, P β →
          LiftedEvaluation ((A.core e).raw src.sign ⟨src.band.castSucc, β⟩)
            D (T.test src.member).input)
        (hL : ∀ e β hβ, (E_in e β hβ).lift = L)
        (_hjet : ∀ e β hβ word z, (E_in e β hβ).jet word z =
          ((B.evaluation (inp e) src.member).raw src.sign ⟨src.band.castSucc, β⟩).jet word z)
        (W : List (ComplexDerivativeSlot (n + k)))
        (_hW : ∀ v, v.Sublist W → v ∈ R.derivatives)
        (π : Space src.band.val)
        (hπ : ∀ β ∈ polyRawSourcePrefixes A src.sign p src.band.castSucc π, P β),
        (polyMaxFiberCard A src.sign p src.band.castSucc π : ℝ) ≤ Nf →
        ∀ (w : List (ComplexDerivativeSlot (n + k))), w.Sublist W → w.length ≤ K →
        ∀ t ∈ polyChainFactors A src.sign src.band (T.test src.member) L P E_in hL p π hπ w,
        ∀ z, z ∈ src.active → H.Ready (T.test src.member).path z.re → z ∈ D →
          (∀ β, P β → (T.test src.member).MainDemandAt R src.sign ⟨src.band.castSucc,β⟩ z) →
          logPlusNorm (t.coef z) ≤ (1 - lam) * src.term.precision * src.term.cost z + c := by
  classical
  obtain ⟨p₀, hp, hp1, hpB⟩ := frameCommonSourcePrecision B
  let D₁ := polyCoefCoeff₁ Nf ((2 ^ K : ℕ) : ℝ) p
  let D₀ := polyCoefCoeff₀ Nf ((2 ^ K : ℕ) : ℝ) p
  have hD₁ : 0 ≤ D₁ := polyCoefCoeff₁_nonneg Nf _ hNf (Nat.cast_nonneg _) p
  have hD₀ : 0 ≤ D₀ := polyCoefCoeff₀_nonneg Nf _ hNf (Nat.cast_nonneg _) p
  let eta := (1 - lam) * p₀ * p₀ / (D₁ + 1)
  have heta : 0 < eta := div_pos (mul_pos (mul_pos (by linarith) hp) hp) (by linarith)
  have heta0 : 0 ≤ eta := heta.le
  obtain ⟨H, c_event, hc_ev, hH_expr, hH_ready, paid, losses⟩ :=
    framePairCut_with_numerical_tail B eta heta
  let c := D₁ * c_event + D₀
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hD₁ hc_ev) hD₀
  refine ⟨H, c, hc0, hH_expr, hH_ready, paid, ?_⟩
  intro e' src inp L P D E_in hL _hjet W _hW π hπ hFiber w hw hwK t ht z hz hr inD uses
  let Y := eta * (p₀⁻¹ * src.term.cost z) + c_event
  have hU : 0 < src.term.cost z := src.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
  have hY : 0 ≤ Y := add_nonneg
    (mul_nonneg heta0 (mul_nonneg (inv_pos.mpr hp).le hU.le)) hc_ev
  have budget (e : Fin s) (β : Space src.band.val) (hb : P β) (v) (hv : v.Sublist W) :
      logPlusNorm ((E_in e β hb).jet v z) ≤ Y := by
    have loss := losses (inp e) e' src
    rw [_hjet]
    exact frameNumericalSourceRawBound_local B p₀ hp hp1 hpB (inp e) e' src H eta c_event
      heta0 loss β v (_hW v hv) z hz hr
      ⟨⟨hz.1.1.1,hz.1.1.2.1,B.bounds_ready (inp e) _ _ (hH_ready _ _ hr)⟩,uses β hb⟩
  have hcoef := polyChainFactors_coef_logLe A src.sign src.band (T.test src.member) L P E_in hL
    Y Nf K hY hNf z inD W p (fun e _ => budget e) π hπ hFiber w hw hwK t ht
  have hpPrec : p₀ ≤ src.term.precision :=
    (hpB e').trans ((B.bounds e').source_precision _ _ _ _ _ _ _ _ _)
  have hDε : D₁ * eta ≤ (1 - lam) * p₀ * p₀ := by
    dsimp only [eta]
    rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < D₁ + 1)]
    have hn : 0 ≤ (1 - lam) * p₀ * p₀ := mul_nonneg (mul_nonneg (by linarith) hp.le) hp.le
    nlinarith
  have hinv : D₁ * eta * p₀⁻¹ ≤ (1 - lam) * p₀ := by
    have h := mul_le_mul_of_nonneg_right hDε (inv_pos.mpr hp).le
    have heq : (1 - lam) * p₀ * p₀ * p₀⁻¹ = (1 - lam) * p₀ := by
      rw [mul_assoc ((1 - lam) * p₀), mul_inv_cancel₀ hp.ne', mul_one]
    linarith
  have hprec : (1 - lam) * p₀ ≤ (1 - lam) * src.term.precision :=
    mul_le_mul_of_nonneg_left hpPrec (by linarith)
  have hterm : D₁ * eta * p₀⁻¹ * src.term.cost z ≤ (1 - lam) * src.term.precision * src.term.cost z :=
    mul_le_mul_of_nonneg_right (hinv.trans hprec) hU.le
  dsimp only [c]
  nlinarith

/-- The selected common cut absorbs the polynomial coefficients into
the unretained source precision at each active source.
Source: 04-calculus.tex:305–313,407–452. -/
theorem frameNumericalChainCoefficientAbsorption {s : ℕ} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Nf : ℝ) (K : ℕ) (hNf : 0 ≤ Nf)
    (lam : ℝ) (hlam : lam < 1) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      ∀ e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds)
        (inp : Fin s → Fin u) (L : Tag) (P : Space src.band.val → Prop) (D : Set ℂ)
        (E_in : ∀ e β, P β →
          LiftedEvaluation ((A.core e).raw src.sign ⟨src.band.castSucc, β⟩)
            D (T.test src.member).input)
        (hL : ∀ e β hβ, (E_in e β hβ).lift = L)
        (_hjet : ∀ e β hβ word z, (E_in e β hβ).jet word z =
          ((B.evaluation (inp e) src.member).raw src.sign ⟨src.band.castSucc, β⟩).jet word z)
        (W : List (ComplexDerivativeSlot (n + k)))
        (_hW : ∀ v, v.Sublist W → v ∈ R.derivatives)
        (π : Space src.band.val)
        (hπ : ∀ β ∈ polyRawSourcePrefixes A src.sign p src.band.castSucc π, P β),
        (polyMaxFiberCard A src.sign p src.band.castSucc π : ℝ) ≤ Nf →
        ∀ (w : List (ComplexDerivativeSlot (n + k))), w.Sublist W → w.length ≤ K →
        ∀ t ∈ polyChainFactors A src.sign src.band (T.test src.member) L P E_in hL p π hπ w,
        ∀ z, z ∈ src.active → H.Ready (T.test src.member).path z.re → z ∈ D →
          (∀ β, P β → (T.test src.member).MainDemandAt R src.sign ⟨src.band.castSucc,β⟩ z) →
          logPlusNorm (t.coef z) ≤ (1 - lam) * src.term.precision * src.term.cost z + c := by
  obtain ⟨H, c, nonnegative, names, ready, _, absorption⟩ :=
    frameNumericalChainCoefficientAbsorption_with_tail B A p Nf K hNf lam hlam
  exact ⟨H, c, nonnegative, names, ready, absorption⟩

#print axioms frameNumericalChainCoefficientAbsorption_with_tail

end Hilbert16.FramePolynomial
