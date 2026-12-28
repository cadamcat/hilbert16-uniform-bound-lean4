import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveMultiplierUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedFactorUniform
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The factor error multiplied by the actual positive exponential -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The full factor-truncation contribution, including the actual positive
exponential, retains a quarter unit of decay beyond the requested budget. -/
theorem displayedFactorContribution_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) (hc : τ.coeff ≠ 0)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (Rcur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          Rcur.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ Rcur.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
          (∀ f ∈ τ.factors, ∀ a ∈ kids.kids f.1 f.2,
            (f.1, Fin.snoc f.2 a) ∈ termFactors terms) →
        SubJetBound (fun x =>
          ((TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (S.valuation x)) *
          ((τ.factors.map fun f => (Rcur.valuation x).factor f).prod -
            TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
              (BandExpansion.factorProduct kids τ))) *
            Complex.exp (positiveRoomExponent hnext τ Rcur.room S.room x))
          ((A.test idx).input z) word
          (D * Real.exp (-(t.budget + (1 / 4 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨Hf, Df, hDf, hHf, hfactor⟩ := displayedWeightedFactorProduct_error_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG hside t ht τ hτ hc hword
  obtain ⟨Hp, Dp, hDp, hHp, hpos⟩ := positiveRoomMultiplier_fringe_subJetBound
    A E B t.sign t.band τ (1 / 4 : ℝ) (by norm_num)
  let r := R.derivatives.sup List.length
  let D := (2 : ℝ) ^ r * Df * Dp
  have hDp0 : 0 ≤ Dp := zero_le_one.trans hDp
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let H : RateThreshold m := ⟨Hf.comparisons ++ Hp.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHf e he
    · exact hHp e he
  · intro hnext idx word hw z hz hb hr Rcur hR hxR terms S hS hxS hfac
    have hrf : Hf.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hxRoom := ((Rcur.mem_domain _).mp hxR).1
    have hxSRoom := ((S.mem_domain _).mp hxS).1
    have hfjet := hfactor hnext idx word hw z hz hb hrf Rcur hR hxR terms S hS hxS hfac
    have hpjet := hpos hnext idx word (h_src.2.2.1 hw) z hz hb.2 hrp
      Rcur.room hR hxRoom S.room hS hxSRoom
    let U := Rcur.domain ∩ S.domain
    have hU : IsOpen U := Rcur.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxR, hxS⟩
    have hUR : U ⊆ Rcur.room.domain := fun x hx => ((Rcur.mem_domain x).mp hx.1).1
    have hUS : U ⊆ S.room.domain := fun x hx => ((S.mem_domain x).mp hx.2).1
    have hW : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band)) U :=
      (scaledExponential_smooth Rcur.room (-(τ.rate t.band : ℂ)) t.band).mono hUR
    have hBase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (BandExpansion.baseTerm τ).value (S.valuation x)) U :=
      (TaylorRoom.term_value_smooth S (BandExpansion.baseTerm τ)
        (fun f hf => by simp [BandExpansion.baseTerm] at hf)).mono inter_subset_right
    have hFin := (TaylorRoom.factorProduct_value_smooth hnext Rcur.room S kids τ hfac).mono
      (fun x hx => ⟨hUR hx, hx.2⟩)
    have hCur : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (τ.factors.map fun f => (Rcur.valuation x).factor f).prod) U :=
      (TaylorRoom.factorList_value_smooth Rcur τ
        (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left
    have hPos : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp (positiveRoomExponent hnext τ Rcur.room S.room x)) U :=
      ((positiveRoomExponent_smooth hnext τ Rcur.room S.room).mono
        (fun x hx => ⟨hUR hx, hUS hx⟩)).cexp
    have hmul := subJetBound_mul hU ((hW.mul hBase).mul (hCur.sub hFin)) hPos hxU hfjet hpjet
    refine hmul.mono ?_
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have heq : Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) * Real.exp ((1 / 4 : ℝ) * u) =
        Real.exp (-(t.budget + (1 / 4 : ℝ)) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ((2 : ℝ) ^ word.length * Df * Dp) *
          (Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) * Real.exp ((1 / 4 : ℝ) * u)) := by ring
      _ = ((2 : ℝ) ^ word.length * Df * Dp) * Real.exp (-(t.budget + (1 / 4 : ℝ)) * u) := by rw [heq]
      _ ≤ D * Real.exp (-(t.budget + (1 / 4 : ℝ)) * u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) hDf) hDp0) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
