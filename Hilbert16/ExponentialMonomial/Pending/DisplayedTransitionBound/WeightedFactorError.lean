import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorProductBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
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
/-! # The extracted weight preserves a positive factor-error margin -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Multiplying the deep factor-product error by the extracted weight and
base term still leaves half a unit beyond the requested budget. -/
theorem displayedWeightedFactorProduct_error_nonterminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hnext : t.band.val + 1 < m) (idx : ι) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hb : (A.test idx).InWindow B.threshold z.re)
    (Rcur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hxR : (A.test idx).input z ∈ Rcur.domain) (hR : Rcur.room.lift = (E idx).lift t.sign t.band)
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hxS : (A.test idx).input z ∈ S.domain)
    (hS : S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩)
    (hfac : ∀ f ∈ τ.factors,
      ∀ a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2,
        (f.1, Fin.snoc f.2 a) ∈ termFactors terms)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    {D eta Douter : ℝ} (hD : 1 ≤ D) (heta : 0 ≤ eta) (hDouter : 0 ≤ Douter)
    (hloss : (τ.factors.length : ℝ) * eta ≤ 3 / 4)
    (hseries : ∀ f ∈ τ.factors,
      SubJetBound (fun x => TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
        (BandExpansion.factorSeries (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2))
        ((A.test idx).input z) word
        (D * Real.exp (-(atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 - eta) *
          (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)))
    (houter : SubJetBound (fun x =>
      TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band) *
        (BandExpansion.baseTerm τ).value (S.valuation x)) ((A.test idx).input z) word
      (Douter * Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re))) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    let Cprod := (τ.factors.length : ℝ) * ((2 : ℝ) ^ word.length * (D + B.constant)) ^ τ.factors.length * B.constant
    SubJetBound (fun x =>
      (TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band) *
        (BandExpansion.baseTerm τ).value (S.valuation x)) *
      ((τ.factors.map fun f => (Rcur.valuation x).factor f).prod -
        TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
          (BandExpansion.factorProduct kids τ))) ((A.test idx).input z) word
      ((2 : ℝ) ^ word.length * Douter * Cprod *
        Real.exp (-(t.budget + (1 / 2 : ℝ)) * u)) := by
  intro kids u Cprod
  let T := max 0 t.budget + displayedTransitionDepth C γ t
  let lower := fun f : Fin m × Space t.band.val =>
    atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2
  let U := Rcur.domain ∩ S.domain
  have hU : IsOpen U := Rcur.domain_open.inter S.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨hxR, hxS⟩
  have hUR : U ⊆ Rcur.room.domain := fun x hx => ((Rcur.mem_domain x).mp hx.1).1
  have hWSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band)) U :=
    (scaledExponential_smooth Rcur.room (-(τ.rate t.band : ℂ)) t.band).mono hUR
  have hBaseSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (BandExpansion.baseTerm τ).value (S.valuation x)) U :=
    (TaylorRoom.term_value_smooth S (BandExpansion.baseTerm τ)
      (fun f hf => by simp [BandExpansion.baseTerm] at hf)).mono inter_subset_right
  have hFinSmooth := (TaylorRoom.factorProduct_value_smooth hnext Rcur.room S kids τ hfac).mono
    (fun x hx => ⟨hUR hx, hx.2⟩)
  have hCurSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (τ.factors.map fun f => (Rcur.valuation x).factor f).prod) U :=
    (TaylorRoom.factorList_value_smooth Rcur τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left
  have hprod := displayedDeepFactorProduct_error_nonterminal C γ scaleCoeff scaleRep h_src A E B
    t ht τ hτ hnext idx hz hb Rcur hxR hR S hxS hS hfac hw hD heta hseries
  have hmul := subJetBound_mul hU (hWSmooth.mul hBaseSmooth) (hCurSmooth.sub hFinSmooth)
    hxU houter hprod
  refine hmul.mono ?_
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hB : 0 ≤ B.constant := B.constant_positive.le
  have hCprod : 0 ≤ Cprod := by dsimp [Cprod]; positivity
  have hdepth := displayedTerm_sourceDepth C γ t τ hτ
  have hTterm : t.budget + 2 ≤ T + termLower C t.sign t.band.val t.band.isLt τ := by
    dsimp [T]
    unfold coreKidShift at hdepth
    linarith [min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ),
      le_max_right (0 : ℝ) t.budget]
  have hterm : (τ.factors.map lower).sum + τ.rate t.band =
      termLower C t.sign t.band.val t.band.isLt τ := rfl
  have heq : Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) * u) *
      Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u) =
      Real.exp (-(T + termLower C t.sign t.band.val t.band.isLt τ -
        (τ.factors.length : ℝ) * eta - (1 / 2 : ℝ)) * u) := by
    rw [← Real.exp_add]
    congr 1
    rw [← hterm]
    ring
  have hexp : Real.exp (-(T + termLower C t.sign t.band.val t.band.isLt τ -
      (τ.factors.length : ℝ) * eta - (1 / 2 : ℝ)) * u) ≤
      Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) := by
    apply Real.exp_le_exp.mpr
    have hrate : t.budget + (1 / 2 : ℝ) ≤
        T + termLower C t.sign t.band.val t.band.isLt τ -
          (τ.factors.length : ℝ) * eta - (1 / 2 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hrate hu
    nlinarith
  change (2 : ℝ) ^ word.length *
    (Douter * Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) * u)) *
    (Cprod * Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u)) ≤ _
  calc
    _ = (2 : ℝ) ^ word.length * Douter * Cprod *
        (Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) * u) *
          Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u)) := by ring
    _ = (2 : ℝ) ^ word.length * Douter * Cprod *
        Real.exp (-(T + termLower C t.sign t.band.val t.band.isLt τ -
          (τ.factors.length : ℝ) * eta - (1 / 2 : ℝ)) * u) := by rw [heq]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end Hilbert16.ExponentialMonomial
