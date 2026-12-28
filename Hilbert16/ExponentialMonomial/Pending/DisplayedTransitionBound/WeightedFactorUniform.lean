import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedBaseUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedFactorError
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # A uniform factor-truncation contribution to the transition remainder -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factor-truncation contribution keeps half a unit of extra decay
with one threshold and prefactor for a fixed parent term. -/
theorem displayedWeightedFactorProduct_error_uniform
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
          (TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (S.valuation x)) *
          ((τ.factors.map fun f => (Rcur.valuation x).factor f).prod -
            TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
              (BandExpansion.factorProduct kids τ))) ((A.test idx).input z) word
          (D * Real.exp (-(t.budget + (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  let etaC := 1 / (2 * ((τ.factors.length : ℝ) + 1))
  let etaW := 1 / (4 * ((τ.factors.length : ℝ) + 1))
  have hn : 0 ≤ (τ.factors.length : ℝ) := Nat.cast_nonneg _
  have heta : 0 ≤ etaW + etaC := by dsimp [etaW, etaC]; positivity
  have hloss : (τ.factors.length : ℝ) * (etaW + etaC) ≤ 3 / 4 := by
    have heq : etaW + etaC = 3 / (4 * ((τ.factors.length : ℝ) + 1)) := by
      dsimp [etaW, etaC]
      field_simp
      <;> ring
    rw [heq, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((τ.factors.length : ℝ) + 1))).2
    linarith
  obtain ⟨Hs, Ds, hDs, hHs, hseries⟩ := displayedDeepFactorSeries_uniform_bound
    C γ scaleCoeff scaleRep h_src A E B K hG hside t ht τ hτ hc hword
  obtain ⟨Ho, Do, hDo, hHo, houter⟩ := displayedWeightedBaseTerm_fringe_subJetBound
    C γ scaleCoeff scaleRep h_src A E B K hside t ht τ hτ
  let r := R.derivatives.sup List.length
  let Cp := (τ.factors.length : ℝ) * ((2 : ℝ) ^ r * (Ds + B.constant)) ^ τ.factors.length * B.constant
  let D := (2 : ℝ) ^ r * Do * Cp
  have hB : 0 ≤ B.constant := B.constant_positive.le
  have hDs0 : 0 ≤ Ds := zero_le_one.trans hDs
  have hDo0 : 0 ≤ Do := zero_le_one.trans hDo
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let H : RateThreshold m := ⟨Hs.comparisons ++ Ho.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHs e he
    · exact hHo e he
  · intro hnext idx word hw z hz hb hr Rcur hR hxR terms S hS hxS hfac
    have hrs : Hs.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hro : Ho.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hxRoom := ((Rcur.mem_domain _).mp hxR).1
    have hs0 := hseries hnext idx word hw z hz hb hrs Rcur.room hR hxRoom terms S hS hxS hfac
    have hs' : ∀ f ∈ τ.factors,
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
          (BandExpansion.factorSeries kids f.1 f.2)) ((A.test idx).input z) word
          (Ds * Real.exp (-(atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 - (etaW + etaC)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
      intro f hf
      simpa only [sub_sub] using hs0 f hf
    have ho0 := houter hnext idx word hw z hz hb.2 hro Rcur.room hR hxRoom terms S hS hxS
    have hpoint := displayedWeightedFactorProduct_error_nonterminal C γ scaleCoeff scaleRep h_src A E B
      t ht τ hτ hnext idx hz hb Rcur hxR hR S hxS hS hfac hw hDs heta hDo0 hloss hs' ho0
    refine hpoint.mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    change (2 : ℝ) ^ word.length * Do *
      ((τ.factors.length : ℝ) * ((2 : ℝ) ^ word.length * (Ds + B.constant)) ^ τ.factors.length * B.constant) ≤ D
    dsimp [D, Cp]
    gcongr <;> first | exact Finset.le_sup hw | norm_num

end Hilbert16.ExponentialMonomial
