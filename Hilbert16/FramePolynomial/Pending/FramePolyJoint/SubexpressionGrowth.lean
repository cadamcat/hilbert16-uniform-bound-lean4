import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Growth of subexpressions on the actual input family

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- Input jet growth controls every actual scoped subexpression on a positive-scale region. -/
theorem frameSubBandEvaluation_growth (q : PacketPolynomial s)
    (labels : Finset (Bool × PacketLabel m))
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (sign, ⟨j.castSucc, α⟩) ∈ labels)
    (hcover : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈ X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ words)
    (z : ℂ) (hz : z ∈ (frameRawBandDomain A X O hXO T source i sign j))
    (hlow : c ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hIn : ∀ e, q.UsesInput e → ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α,
      ∀ v, v.Sublist word →
        logPlusNorm (((source e i).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
          C_in * (((T.test i).geometry.determination sign j).scale j z).re + C_in * ent) :
    logPlusNorm ((frameSubBandEvaluation A X O hXO T context source bands i sign j q α hcover).jet word z) ≤
      polyGrowthConst A q labels words C_in c *
          (((T.test i).geometry.determination sign j).scale j z).re +
        polyGrowthConst A q labels words C_in c * ent := by
  let P : Space j.val → Prop := fun β => β ∈ polyRawSourcePrefixes A sign q j.castSucc α
  let E := fun e β (hβ : P β) => frameRawBandInputs A X O hXO T source i sign j e β
    (hcover β hβ)
  let hL := fun e β (hβ : P β) => frameRawBandInputs_lift A X O hXO T context source bands
    i sign j e β (hcover β hβ)
  let hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α, P β := fun _ h => h
  let V := polyRawScopedEval A sign j.castSucc (T.test i)
    (frameRawBandDomain A X O hXO T source i sign j) ((context i).lift sign j) P E hL q α hπ
  have hlift : (frameSubBandEvaluation A X O hXO T context source bands i
      sign j q α hcover).lift = V.1.lift :=
    (frameSubBandEvaluation_lift A X O hXO T context source bands i sign j q α hcover).trans V.2.symm
  rw [liftedEvaluation_jet_agree_fun rfl
    (frameSubBandEvaluation A X O hXO T context source bands i sign j q α hcover)
    V.1 hlift rfl z hz hz word]
  let S := (((T.test i).geometry.determination sign j).scale j z).re
  have hS : 0 ≤ S := hc.le.trans hlow
  let C' := max 0 C_in
  have hC' : 0 ≤ C' := le_max_left _ _
  let Y := C' * (S + ent)
  have hY : 0 ≤ Y := mul_nonneg hC' (add_nonneg hS hent)
  let Nf : ℝ := (polyRequestMaxFiberCard A q labels : ℝ)
  let K : ℕ := words.sup List.length
  have hIn' : ∀ e, q.UsesInput e → ∀ β (hβ : P β) v, v.Sublist word →
      logPlusNorm ((E e β hβ).jet v z) ≤ Y := by
    intro e he β hβ v hv
    refine (hIn e he β hβ v hv).trans ?_
    change C_in * S + C_in * ent ≤ C' * (S + ent)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hS hent)
  have hlog := polyRawScopedEval_jet_logLe A sign j.castSucc (T.test i)
    (frameRawBandDomain A X O hXO T source i sign j) ((context i).lift sign j) P E hL
    Y Nf K hY (Nat.cast_nonneg _) z hz word q hIn' α hπ
    (Nat.cast_le.mpr (polyMaxFiberCard_le_request A q hα)) word (List.Sublist.refl _)
    (Finset.le_sup hw)
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  let c₁ := polyRawLogCoeff₁ C' Nf Ns q
  let c₀ := polyRawLogCoeff₀ C' 0 Nf Ns q
  have hc₀ : 0 ≤ c₀ := polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) q
  have hc₀S : c₀ ≤ c₀ / c * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hlow hc₀
  have hdiv : 0 ≤ c₀ / c := div_nonneg hc₀ hc.le
  have hG : polyGrowthConst A q labels words C_in c = c₁ + c₀ / c := rfl
  have haff := polyRawLogBound_affine Y C' 0 Nf Ns (S + ent)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by dsimp [Y]; linarith) q
  calc
    _ ≤ polyRawLogBound Y Nf Ns q := hlog
    _ ≤ c₁ * (S + ent) + c₀ := haff
    _ ≤ (c₁ + c₀ / c) * S + (c₁ + c₀ / c) * ent := by nlinarith
    _ = _ := by rw [hG]

end Hilbert16.FramePolynomial
