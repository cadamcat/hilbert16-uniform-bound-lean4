import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalRawBound
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Polynomial raw losses from actual input jet bounds

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The linear coefficient in the finite polynomial raw jet bound. -/
def frameRawLossSlope (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : ℝ :=
  polyRawLogCoeff₁ 1 (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
    ((2 ^ (R.derivatives.sup List.length) : ℕ) : ℝ) p

/-- The constant term in the finite polynomial raw jet bound. -/
def frameRawLossIntercept (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : ℝ :=
  polyRawLogCoeff₀ 1 0 (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
    ((2 ^ (R.derivatives.sup List.length) : ℕ) : ℝ) p

theorem frameRawLossCoefficients_nonnegative (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : 0 ≤ frameRawLossSlope A p R ∧ 0 ≤ frameRawLossIntercept A p R :=
  ⟨polyRawLogCoeff₁_nonneg _ _ _ zero_le_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) p,
    polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) p⟩

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T context source bands

/-- The nonterminal bound needs just the prefixes of this output
on their own lift. Their demand and membership follow from the output.
Source: 04-calculus.tex:95–109,245–313,407–429. -/
theorem framePolyOverlay_input_factor (i : ι) (z : ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (use : (T.test i).MainDemandAt R sign ⟨j.castSucc,α⟩ z)
    (hd : z ∈ (Output i).domain sign ⟨j.castSucc,α⟩)
    (e : Fin s) (β : Space j.val) (hb : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    (T.test i).MainDemandAt X sign ⟨j.castSucc,β⟩ z ∧
      z ∈ (source e i).domain sign ⟨j.castSucc,β⟩ := by
  have hc := frameMainDemand_mono (polyTransitionClosure_refines A p R) use
  exact ⟨frameMainDemand_mono hsrc (polyPrefixDemand A p hc β hb),
    polyOperandRegion_factor A p (fun e => source e i)
      (frameRawOutput_operands A p R X O hsrc hXO hRO T context source bands i sign j α hd)
      e β hb⟩

/-- A common input bound controls the requested polynomial losses.
At a leaf use the compact ordinary bound, at each earlier depth use
the actual subwords and input domains on the same band.
Source: 03-separation.tex:174–205 and 04-calculus.tex:245–313,407–452. -/
theorem framePolyOverlay_raw_loss_of_inputs :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (z : ℂ) (Y : ℝ), 0 ≤ Y →
      (∀ e sign (j : Fin m) (β : Space j.val),
        (T.test i).MainDemandAt X sign ⟨j.castSucc,β⟩ z → ∀ word ∈ X.derivatives,
        z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (source e i).domain sign ⟨j.castSucc,β⟩ →
        logPlusNorm (((source e i).raw sign ⟨j.castSucc, β⟩).jet word z) ≤ Y) →
      ∀ sign α, (T.test i).MainLossDemandAt R sign α z → ∀ word ∈ R.derivatives,
        z ∈ (Output i).lossDomain sign α →
        logPlusNorm (((Output i).raw sign α).jet word z) ≤
          (1 + frameRawLossSlope A p R) * Y + frameRawLossIntercept A p R + M := by
  obtain ⟨M, hM, leaf⟩ := framePolyLeafRaw_bounded A p R X O hsrc hXO hRO T context source bands
  have coeff := frameRawLossCoefficients_nonnegative A p R
  refine ⟨M,hM,?_⟩
  rintro i z Y hY input sign ⟨d,α⟩ demand w hw hd
  induction d using Fin.lastCases with
  | last =>
    have bound := leaf i sign α demand.requestedMainLabel w hw z
      (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hd)
    exact bound.trans (le_add_of_nonneg_left (add_nonneg
      (mul_nonneg (add_nonneg zero_le_one coeff.1) hY) coeff.2))
  | cast j =>
    rw [PacketEvaluation.lossDomain_castSucc] at hd
    have use : (T.test i).MainDemandAt R sign ⟨j.castSucc,α⟩ z :=
      demand.elim id fun leaf => False.elim (j.isLt.ne leaf.1)
    have smaller : R.Refines X := ((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
    have price := framePolyOverlay_raw_logLe A p R X O hsrc hXO hRO T context source bands Y hY
      i sign j α use.requestedMainLabel w hw z hd.2 (fun e _ β hb v hv => by
        have pair := framePolyOverlay_input_factor A p R X O hsrc hXO hRO T context source bands
          i z sign j α use hd.2 e β hb
        exact input e sign j β pair.1 v (smaller.2.2.1 (R.derivatives_sublist w hw v hv))
          ((T.test i).ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)
            sign j .band hd.1) pair.2)
    exact price.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hY) le_rfl) (le_add_of_nonneg_right hM))

/-- Later factors at a join use their own raw domains. The domain
intersection includes every actual input prefix.
Source: 03-separation.tex:187–205 and 04-calculus.tex:407–429. -/
theorem framePolyOverlay_later_raw_loss_of_inputs (i : ι) (z : ℂ) (j₀ : Fin m)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hIn : ∀ e sign (j : Fin m) (β : Space j.val), j₀ < j →
      (T.test i).MainDemandAt X sign ⟨j.castSucc,β⟩ z → ∀ word ∈ X.derivatives,
      z ∈ ((T.test i).geometry.room sign j).domain →
      z ∈ (source e i).domain sign ⟨j.castSucc,β⟩ →
      logPlusNorm (((source e i).raw sign ⟨j.castSucc, β⟩).jet word z) ≤ Y)
    (sign : Bool) (j : Fin m) (β : Space j.val) (hj : j₀ < j)
    (hβ : (T.test i).MainDemandAt R sign ⟨j.castSucc,β⟩ z)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hd : z ∈ (Output i).domain sign ⟨j.castSucc,β⟩) :
    logPlusNorm (((Output i).raw sign ⟨j.castSucc, β⟩).jet word z) ≤
      (1 + frameRawLossSlope A p R) * Y + frameRawLossIntercept A p R := by
  have smaller : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  refine (framePolyOverlay_raw_logLe A p R X O hsrc hXO hRO T context source bands
    Y hY i sign j β hβ.requestedMainLabel word hw z hd ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hY) le_rfl)
  intro e _ γ hγ v hv
  obtain ⟨use,mem⟩ := framePolyOverlay_input_factor A p R X O hsrc hXO hRO T context source bands
    i z sign j β hβ hd e γ hγ
  exact hIn e sign j γ hj use v (smaller.2.2.1 (R.derivatives_sublist word hw v hv)) hz mem

end Hilbert16.FramePolynomial
