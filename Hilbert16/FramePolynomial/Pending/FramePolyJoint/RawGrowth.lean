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
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawAgreement
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyGrowth
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Growth of frame polynomial raws from their actual input evaluations

Source: 03-separation.tex:149–172; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Growth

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

/-- A common logarithmic bound on the actual input jets bounds the output raw jets.
Source: 04-calculus.tex:95–109,245–313,407–429. -/
theorem framePolyOverlay_raw_logLe (Y : ℝ) (hY : 0 ≤ Y)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ (Output i).domain sign ⟨j.castSucc, α⟩)
    (hIn : ∀ e, p.UsesInput e → ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      ∀ v, v.Sublist word → logPlusNorm (((source e i).raw sign ⟨j.castSucc, β⟩).jet v z) ≤ Y) :
    logPlusNorm (((Output i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      polyRawLogCoeff₁ 1 (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
          ((2 ^ (R.derivatives.sup List.length) : ℕ) : ℝ) p * Y +
        polyRawLogCoeff₀ 1 0 (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
          ((2 ^ (R.derivatives.sup List.length) : ℕ) : ℝ) p := by
  let P : Space j.val → Prop := fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α
  let E := frameRawOperands A p X O hXO T source i sign j α
  let hL := frameRawOperands_lift A p X O hXO T context source bands i sign j α
  have operands := frameRawOutput_operands A p R X O hsrc hXO hRO T context source bands
    i sign j α hz
  let hπ : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := fun _ h => h
  rw [framePolyOverlay_raw_jet A p R X O hsrc hXO hRO (T.test i) (context i)
    (fun e => source e i) (fun e => bands e i) sign j P E hL α hπ word z operands hz]
  let Nf : ℝ := (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
  let K : ℕ := R.derivatives.sup List.length
  have h := polyRawScopedEval_jet_logLe A sign j.castSucc (T.test i)
    (polyOperandRegion A p (fun e => source e i) sign ⟨j.castSucc, α⟩)
    ((context i).lift sign j) P E hL
    Y Nf K hY (Nat.cast_nonneg _) z operands word p
    (fun e he β hβ v hv => hIn e he β hβ v hv) α hπ
    (Nat.cast_le.mpr (polyMaxFiberCard_le_request A p (mem_polyGrowthLabels hα))) word (List.Sublist.refl _)
    (Finset.le_sup hw)
  exact h.trans (polyRawLogBound_affine Y 1 0 Nf ((2 ^ K : ℕ) : ℝ) Y
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) p)

/-- Polynomial growth on finite labels and words inside the output request.
Source: 04-calculus.tex:46–77,95–109,245–313. -/
theorem framePolyOverlay_raw_growth_on
    (labels : Finset (Bool × PacketLabel m))
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (sign, ⟨j.castSucc, α⟩) ∈ labels)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ words)
    (z : ℂ) (hz : z ∈ (Output i).domain sign ⟨j.castSucc, α⟩)
    (hlow : c ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hIn : ∀ e, p.UsesInput e → ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      ∀ v, v.Sublist word →
        logPlusNorm (((source e i).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
          C_in * (((T.test i).geometry.determination sign j).scale j z).re + C_in * ent) :
    logPlusNorm (((Output i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      polyGrowthConst A p labels words C_in c *
          (((T.test i).geometry.determination sign j).scale j z).re +
        polyGrowthConst A p labels words C_in c * ent := by
  let P : Space j.val → Prop := fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α
  let E := frameRawOperands A p X O hXO T source i sign j α
  let hL := frameRawOperands_lift A p X O hXO T context source bands i sign j α
  have operands := frameRawOutput_operands A p R X O hsrc hXO hRO T context source bands
    i sign j α hz
  let hπ : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := fun _ h => h
  rw [framePolyOverlay_raw_jet A p R X O hsrc hXO hRO (T.test i) (context i)
    (fun e => source e i) (fun e => bands e i) sign j P E hL α hπ word z operands hz]
  let S := (((T.test i).geometry.determination sign j).scale j z).re
  have hS : 0 ≤ S := hc.le.trans hlow
  let C' := max 0 C_in
  have hC' : 0 ≤ C' := le_max_left _ _
  let Y := C' * (S + ent)
  have hY : 0 ≤ Y := mul_nonneg hC' (add_nonneg hS hent)
  let Nf : ℝ := (polyRequestMaxFiberCard A p labels : ℝ)
  let K : ℕ := words.sup List.length
  have hIn' : ∀ e, p.UsesInput e → ∀ β (hβ : P β) v, v.Sublist word →
      logPlusNorm ((E e β hβ).jet v z) ≤ Y := by
    intro e he β hβ v hv
    refine (hIn e he β hβ v hv).trans ?_
    change C_in * S + C_in * ent ≤ C' * (S + ent)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hS hent)
  have hlog := polyRawScopedEval_jet_logLe A sign j.castSucc (T.test i)
    (polyOperandRegion A p (fun e => source e i) sign ⟨j.castSucc, α⟩)
    ((context i).lift sign j) P E hL
    Y Nf K hY (Nat.cast_nonneg _) z operands word p hIn' α hπ
    (Nat.cast_le.mpr (polyMaxFiberCard_le_request A p hα)) word (List.Sublist.refl _)
    (Finset.le_sup hw)
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  let c₁ := polyRawLogCoeff₁ C' Nf Ns p
  let c₀ := polyRawLogCoeff₀ C' 0 Nf Ns p
  have hc₀ : 0 ≤ c₀ := polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) p
  have hc₀S : c₀ ≤ c₀ / c * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hlow hc₀
  have hdiv : 0 ≤ c₀ / c := div_nonneg hc₀ hc.le
  have hG : polyGrowthConst A p labels words C_in c = c₁ + c₀ / c := rfl
  have haff := polyRawLogBound_affine Y C' 0 Nf Ns (S + ent)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by dsimp [Y]; linarith) p
  calc
    _ ≤ polyRawLogBound Y Nf Ns p := hlog
    _ ≤ c₁ * (S + ent) + c₀ := haff
    _ ≤ (c₁ + c₀ / c) * S + (c₁ + c₀ / c) * ent := by nlinarith
    _ = _ := by rw [hG]


/-- Affine input growth gives affine polynomial growth wherever the scale is positive. -/
theorem framePolyOverlay_raw_growth (C_in ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ (Output i).domain sign ⟨j.castSucc, α⟩)
    (hlow : c ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hIn : ∀ e, p.UsesInput e → ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      ∀ v, v.Sublist word →
        logPlusNorm (((source e i).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
          C_in * (((T.test i).geometry.determination sign j).scale j z).re + C_in * ent) :
    logPlusNorm (((Output i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      polyGrowthConst A p (polyGrowthLabels R) R.derivatives C_in c *
          (((T.test i).geometry.determination sign j).scale j z).re +
        polyGrowthConst A p (polyGrowthLabels R) R.derivatives C_in c * ent := by
  exact framePolyOverlay_raw_growth_on A p R X O hsrc hXO hRO T context source bands
    (polyGrowthLabels R) R.derivatives C_in ent c hc hent i sign j α (mem_polyGrowthLabels hα) word hw z hz hlow hIn

end Growth

end Hilbert16.FramePolynomial
