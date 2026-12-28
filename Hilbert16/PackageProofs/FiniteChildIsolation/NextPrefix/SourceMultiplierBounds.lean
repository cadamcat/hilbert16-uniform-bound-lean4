import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogDefectWeightBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogDefectWeights
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceSourceExpansion
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SourceLossConstants
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SourceScaleLoss
/-!
# Loss estimates for the actual coupled source multipliers

The exponential factor, original raw packet and triangular background
multiplier are estimated on every active source point of the original band.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem coupledFactor_logBound {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {epsilon Kloss : ℝ} {Hloss : RateThreshold m}
    (losses : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
      epsilon Kloss Hloss) (hepsilon : 0 ≤ epsilon) (hKloss : 0 ≤ Kloss)
    (s : PacketSourceIndex B.toUniformPacketBounds) (p : Fin m) (ell : Space m)
    (hband : s.band ≤ p) {z : ℂ}
    (hzs : z ∈ (A.test s.member).sourceRegion B.threshold s.sign s.band s.atom)
    (hready : B.threshold.Ready (A.test s.member).path z.re)
    (hreadyLoss : Hloss.Ready (A.test s.member).path z.re)
    (hne : s.term.value z ≠ 0) :
    logPlusNorm (coupledFactor (A.test s.member) s.sign s.band p ell z) ≤
      ellAbsSum ell *
        (max epsilon (epsilon / B.sourcePrecision) *
          s.term.cost z + Kloss) := by
  have hz : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain :=
    BandRoom.belowSide_subset_domain _ hzs.1.1
  let coeff : Fin m → ℝ := fun l => if s.band ≤ l ∧ l < p then ell l else 0
  let D := (A.test s.member).geometry.determination s.sign s.band
  let arg : ℂ := ∑ l : Fin m, (coeff l : ℂ) * D.scale l z
  let L : ℝ := max epsilon (epsilon / B.sourcePrecision) *
    s.term.cost z + Kloss
  have hL0 : 0 ≤ L := by
    dsimp [L]
    apply add_nonneg
    · exact mul_nonneg (le_max_of_le_left hepsilon)
        (s.term.cost_positive z hz hready hne).le
    · exact hKloss
  have hArgRe : arg.re = ∑ l : Fin m, coeff l * (D.scale l z).re := by
    dsimp [arg]
    simp [coeff, Complex.mul_re]
  have hscale (l : Fin m) (hl : s.band ≤ l) :
      |(D.scale l z).re| ≤ L := by
    exact (packetSource_scale_log_loss B losses hepsilon hKloss s hl hzs hready hreadyLoss hne).1
  have hterm (l : Fin m) : |coeff l * (D.scale l z).re| ≤ |ell l| * L := by
    by_cases hl : s.band ≤ l ∧ l < p
    · have hsl := hscale l hl.1
      calc
        |coeff l * (D.scale l z).re| = |ell l| * |(D.scale l z).re| := by
                simp [coeff, hl, Complex.mul_re]
        _ ≤ |ell l| * L := mul_le_mul_of_nonneg_left hsl (abs_nonneg _)
    · simp [coeff, hl]
      positivity
  have hAbs : |arg.re| ≤ ∑ l : Fin m, |coeff l * (D.scale l z).re| := by
    rw [hArgRe]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsumBound : (∑ l : Fin m, |coeff l * (D.scale l z).re|) ≤ ellAbsSum ell * L := by
    calc
      _ ≤ ∑ l : Fin m, |ell l| * L := Finset.sum_le_sum fun l _ => hterm l
      _ = ellAbsSum ell * L := by rw [← Finset.sum_mul, ellAbsSum]
  have hnonneg : 0 ≤ ellAbsSum ell * L := by
    apply mul_nonneg
    · exact Finset.sum_nonneg fun l _ => abs_nonneg _
    · exact hL0
  have hreal : arg.re ≤ ellAbsSum ell * L := (le_abs_self _).trans (hAbs.trans hsumBound)
  have hmax : max 0 arg.re ≤ ellAbsSum ell * L := max_le hnonneg hreal
  have hfactor : coupledFactor (A.test s.member) s.sign s.band p ell z = Complex.exp arg := by
    simp [coupledFactor, arg, coeff, D]
  calc
    logPlusNorm (coupledFactor (A.test s.member) s.sign s.band p ell z) ≤ max 0 arg.re := by
      rw [hfactor]
      exact logPlusNorm_exp_le_re _
    _ ≤ _ := hmax

theorem packetSource_raw_log_loss {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {epsilon Kloss : ℝ} {Hloss : RateThreshold m}
    (losses : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
      epsilon Kloss Hloss) (hepsilon : 0 ≤ epsilon) (hKloss : 0 ≤ Kloss) {hzeroth : [] ∈ R.derivatives}
    (s : PacketSourceIndex B.toUniformPacketBounds) {α : Space s.band.val}
    (hlabel : (s.sign, ⟨s.band.castSucc, α⟩) ∈ R.labels) {z : ℂ}
    (hzs : z ∈ (A.test s.member).sourceRegion B.threshold s.sign s.band s.atom)
    (hready : B.threshold.Ready (A.test s.member).path z.re)
    (hreadyLoss : Hloss.Ready (A.test s.member).path z.re)
    (hne : s.term.value z ≠ 0) :
    logPlusNorm (((E s.member).raw s.sign ⟨s.band.castSucc, α⟩).jet [] z) ≤
      max epsilon (epsilon / B.sourcePrecision) *
        s.term.cost z + Kloss := by
  have hz : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain :=
    BandRoom.belowSide_subset_domain _ hzs.1.1
  let ρ := max epsilon (epsilon / B.sourcePrecision)
  have hactive : z ∈ s.active := ⟨hzs, hne⟩
  have hmain : (A.test s.member).MainDemandAt R s.sign ⟨s.band.castSucc, α⟩ z :=
    Or.inl ⟨s.band, α, rfl, hlabel, hzs.1.1⟩
  have hdom : z ∈ (E s.member).domain s.sign ⟨s.band.castSucc, α⟩ :=
    (B.coverage s.member z hzs.1.2).1 s.sign _ hmain
  cases hmechanism : s.term.mechanism with
  | cutoff rule node hnode hdep hchild cosine hlater =>
      have hnone : s.term.mechanism.joinIndex = none := by rw [hmechanism]; rfl
      calc
        _ ≤ epsilon * s.term.cost z + Kloss :=
          losses.cutoff_raw_loss s hnone s.sign ⟨s.band.castSucc, α⟩ [] hzeroth
            z hactive hreadyLoss (Or.inl hmain)
            (by rw [PacketEvaluation.lossDomain_castSucc]; exact ⟨hzs.1.1, hdom⟩)
        _ ≤ ρ * s.term.cost z + Kloss := by
          dsimp [ρ]
          exact add_le_add_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (s.term.cost_positive z hz hready hne).le) Kloss
  | join node hnode =>
      have hjoin : s.term.mechanism.joinIndex = some node := by rw [hmechanism]; rfl
      have hFactors := losses.join_factor_loss s node hjoin z hactive hreadyLoss
      have hnodeStart : ((A.test s.member).geometry.room s.sign node).start < z.re := by
        calc
          ((A.test s.member).geometry.room s.sign node).start =
              (A.test s.member).geometry.commonStart :=
            (A.test s.member).geometry.common_start s.sign node
          _ = ((A.test s.member).geometry.room s.sign s.band).start :=
            ((A.test s.member).geometry.common_start s.sign s.band).symm
          _ < z.re := hz.1
      have hcostLower : B.sourcePrecision ≤ s.term.costLower :=
        B.source_cost_lower s.member s.sign s.band s.atom s.requested s.word
          s.word_requested s.direction s.index
      have hrate : 0 < (A.test s.member).path.rate node z.re :=
        (A.test s.member).geometry.rates_positive s.sign node z.re hnodeStart
      have hjoinCost : 0 ≤ (A.test s.member).path.joinCost node z.re := by
        dsimp [FreePath.joinCost, FreePath.scale]
        exact div_nonneg (Real.exp_pos _).le hrate.le
      have hcostComp := s.term.cost_comparison z hz hready hne
      rw [hmechanism] at hcostComp
      have hcostComp' : s.term.costLower * (A.test s.member).path.joinCost node z.re ≤
          s.term.cost z := hcostComp
      have hpcost : B.sourcePrecision * (A.test s.member).path.joinCost node z.re ≤
          s.term.cost z :=
        (mul_le_mul_of_nonneg_right hcostLower hjoinCost).trans hcostComp'
      have hjoinCost_le : (A.test s.member).path.joinCost node z.re ≤
          s.term.cost z / B.sourcePrecision :=
        (le_div_iff₀ B.sourcePrecision_positive).2 (by simpa [mul_comm] using hpcost)
      have hlossCost : epsilon *
          (A.test s.member).path.joinCost node z.re ≤
          (epsilon / B.sourcePrecision) * s.term.cost z := by
        calc
          _ ≤ epsilon * (s.term.cost z / B.sourcePrecision) :=
            mul_le_mul_of_nonneg_left hjoinCost_le hepsilon
          _ = _ := by field_simp [ne_of_gt B.sourcePrecision_positive]
      have hlossCost' : (epsilon / B.sourcePrecision) * s.term.cost z ≤
          ρ * s.term.cost z := by
        dsimp [ρ]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (s.term.cost_positive z hz hready hne).le
      calc
        _ ≤ epsilon * (A.test s.member).path.joinCost node z.re +
              Kloss :=
          hFactors.1 s.sign s.band α hnode hmain [] hzeroth hz hdom
        _ ≤ ρ * s.term.cost z + Kloss := by
          exact add_le_add_left (hlossCost.trans hlossCost') Kloss

theorem coupledBackgroundMultiplier_logBound {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {epsilon Kloss : ℝ} {Hloss : RateThreshold m}
    (losses : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
      epsilon Kloss Hloss) (hepsilon : 0 ≤ epsilon) (hKloss : 0 ≤ Kloss) {hzeroth : [] ∈ R.derivatives}
    (s : PacketSourceIndex B.toUniformPacketBounds) (p : Fin m) (ell : Space m)
    (hband : s.band ≤ p) {α : Space s.band.val}
    (hlabel : (s.sign, ⟨s.band.castSucc, α⟩) ∈ R.labels)
    (l r : Fin m) (hle : s.band ≤ l) (hlt : l < p) {z : ℂ}
    (hzs : z ∈ (A.test s.member).sourceRegion B.threshold s.sign s.band s.atom)
    (hready : B.threshold.Ready (A.test s.member).path z.re)
    (hreadyLoss : Hloss.Ready (A.test s.member).path z.re)
    (hne : s.term.value z ≠ 0) :
    logPlusNorm (coupledBackgroundMultiplier (A.test s.member) s.sign s.band p ell l r
      (fun w => ((E s.member).raw s.sign ⟨s.band.castSucc, α⟩).jet [] w) z) ≤
      sourceLossSlope ell *
          (max epsilon (epsilon / B.sourcePrecision) * s.term.cost z) +
        sourceLossOffset F ell Kloss := by
  have hz : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain :=
    BandRoom.belowSide_subset_domain _ hzs.1.1
  let ρ : ℝ := max epsilon (epsilon / B.sourcePrecision)
  let L : ℝ := ρ * s.term.cost z + Kloss
  let C₀ : ℝ := flagCoefficientLogBound F
  let Q : ℝ := (m + 1 : ℝ) ^ (m + 6)
  have hcost : 0 ≤ s.term.cost z := (s.term.cost_positive z hz hready hne).le
  have hρ : 0 ≤ ρ := le_max_of_le_left hepsilon
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hρ hcost) hKloss
  have hC₀ : 0 ≤ C₀ := flagCoefficientLogBound_nonneg F
  have hq : 1 ≤ (m + 1 : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
  have hcoeff (a b : Fin m) :
      logPlusNorm ((F.coefficient a b : ℝ) : ℂ) ≤ C₀ := by
    exact flagCoefficient_logPlusNorm_le F a b
  have hscaleAll (a : Fin m) (ha : s.band ≤ a) :
      logPlusNorm (((A.test s.member).geometry.determination s.sign s.band).scale a z) ≤ L :=
    (packetSource_scale_log_loss B losses hepsilon hKloss s ha hzs hready hreadyLoss hne).2
  have hraw := packetSource_raw_log_loss (hzeroth := hzeroth) B losses hepsilon hKloss s hlabel hzs hready hreadyLoss hne
  have hfactor := coupledFactor_logBound B losses hepsilon hKloss s p ell hband hzs hready hreadyLoss hne
  have hell : logPlusNorm ((ell l : ℝ) : ℂ) ≤ ellLogSum ell :=
    fin_single_le_sum_real (fun a : Fin m => logPlusNorm ((ell a : ℝ) : ℂ))
      (fun _ => logPlusNorm_nonneg _) l
  have hweight0 := logDefectWeight_logBound (A.test s.member).geometry s.sign s.band l r
    (z := z)
    hle hL hC₀ hcoeff hscaleAll
  have hpow : (m + 1 : ℝ) ^ (m - l.val + 6) ≤ Q := by
    apply pow_le_pow_right₀ hq
    omega
  have hweight : logPlusNorm (logDefectWeight (A.test s.member).geometry s.sign s.band l r z) ≤
      Q * (L + C₀ + 1) := by
    calc
      _ ≤ (m + 1 : ℝ) ^ (m - l.val + 6) * (L + C₀ + 1) := by simpa using hweight0
      _ ≤ Q * (L + C₀ + 1) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
  let rawVal := ((E s.member).raw s.sign ⟨s.band.castSucc, α⟩).jet [] z
  let factorVal := coupledFactor (A.test s.member) s.sign s.band p ell z
  let ellVal : ℂ := ell l
  let scaleVal := (A.test s.member).geometry.determination s.sign s.band |>.scale l z
  let weightVal := logDefectWeight (A.test s.member).geometry s.sign s.band l r z
  have hscaleOuter : logPlusNorm scaleVal ≤ L := hscaleAll l hle
  have hProduct : logPlusNorm (rawVal * factorVal * (ellVal * (scaleVal * weightVal))) ≤
      logPlusNorm rawVal + logPlusNorm factorVal + logPlusNorm ellVal +
        logPlusNorm scaleVal + logPlusNorm weightVal := by
    have h1 := logPlusNorm_mul_le rawVal factorVal
    have h2 := logPlusNorm_mul_le ellVal (scaleVal * weightVal)
    have h3 := logPlusNorm_mul_le scaleVal weightVal
    have h4 := logPlusNorm_mul_le (rawVal * factorVal) (ellVal * (scaleVal * weightVal))
    nlinarith [h1, h2, h3, h4]
  have hmultiplier : coupledBackgroundMultiplier (A.test s.member) s.sign s.band p ell l r
      (fun w => ((E s.member).raw s.sign ⟨s.band.castSucc, α⟩).jet [] w) z =
        rawVal * factorVal * (ellVal * (scaleVal * weightVal)) := by
    simp [coupledBackgroundMultiplier, rawVal, factorVal, ellVal, scaleVal, weightVal,
      hle, hlt]
  have hfinal : logPlusNorm (rawVal * factorVal * (ellVal * (scaleVal * weightVal))) ≤
      sourceLossSlope ell * (ρ * s.term.cost z) + sourceLossOffset F ell Kloss := by
    have hsum : logPlusNorm rawVal + logPlusNorm factorVal + logPlusNorm ellVal +
          logPlusNorm scaleVal + logPlusNorm weightVal ≤
        L + ellAbsSum ell * L + ellLogSum ell + L + Q * (L + C₀ + 1) := by
      nlinarith [hraw, hfactor, hell, hscaleOuter, hweight]
    have h := hProduct.trans hsum
    dsimp [sourceLossSlope, sourceLossOffset, L, C₀, Q, ellAbsSum, ellLogSum] at h ⊢
    nlinarith
  rw [hmultiplier]
  simpa [ρ] using hfinal

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
