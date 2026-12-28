import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Deep terminal factor products preserve the sum of support lower bounds -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The full deep terminal factor product is smooth on the paid ordinary
room and any current room, before choosing a family member or a word. -/
theorem terminalDeepFactorProduct_smooth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (s : CurrentRoom C t.sign t.band) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
      (s.scaleValue t.band x)
      (BandExpansion.factorProduct (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ))
      (s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  simp_rw [BandExpansion.factorProduct_value]
  apply list_prod_contDiffOn_local
  intro f hf
  apply terminalAtlasChildSeries_smooth C hm s Q f.1 f.2 _
  exact fun a ha => displayedDeepFactorChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B
    t ht hm f (mem_termFactors hτ hf) ha

/-- Multiplying the actual terminal factor transitions retains their full
deep error and the sum of the opposite factors' support lower bounds. -/
theorem terminalDeepFactorProduct_error
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (idx : ι) {z : ℂ} (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hb : (A.test idx).InWindow B.threshold z.re)
    (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hxS : (A.test idx).input z ∈ S.domain) (hS : S.room.lift = (E idx).lift t.sign t.band)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    {D eta : ℝ} (hD : 1 ≤ D) (heta : 0 ≤ eta)
    (hseries : ∀ f ∈ τ.factors,
      SubJetBound (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
        (S.room.scaleValue t.band x)
        (BandExpansion.factorSeries (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2))
        ((A.test idx).input z) word
        (D * Real.exp (-(atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 - eta) *
          (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re))) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let T := max 0 t.budget + displayedTransitionDepth C γ t
    let lower := fun f : Fin m × Space t.band.val => atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    SubJetBound (fun x => (τ.factors.map fun f => (S.valuation x).factor f).prod -
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
        (BandExpansion.factorProduct kids τ)) ((A.test idx).input z) word
      ((τ.factors.length : ℝ) * ((2 : ℝ) ^ word.length * (D + B.constant)) ^ τ.factors.length * B.constant *
        Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u)) := by
  intro kids T lower u
  let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := S.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxO := ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1
  have hxU : (A.test idx).input z ∈ U := ⟨hxS, hxO⟩
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hB : 0 ≤ B.constant := B.constant_positive.le
  have hT : 0 ≤ T := le_trans (by norm_num) (displayedDeepBudget_ge_two C γ t)
  have hlower : ∀ f ∈ τ.factors, lower f ≤ 0 := by
    intro f _
    dsimp [lower, atlasChildLower]
    rw [Finset.fold_min_le]
    exact Or.inl le_rfl
  let Acur := fun (f : Fin m × Space t.band.val) x => (S.valuation x).factor f
  let Afin := fun (f : Fin m × Space t.band.val) x =>
    TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
      (BandExpansion.factorSeries kids f.1 f.2)
  have hcur : ∀ f ∈ τ.factors, ContDiffOn ℝ (⊤ : ℕ∞) (Acur f) U := by
    intro f hf
    have hf' := mem_termFactors hτ hf
    have heq : Acur f = fun x => S.factorValue x ⟨f, hf'⟩ := by
      funext x; simp [Acur, TaylorRoom.valuation, hf']
    rw [heq]
    exact (S.factorValue_smooth _).mono inter_subset_left
  have hfin : ∀ f ∈ τ.factors, ContDiffOn ℝ (⊤ : ℕ∞) (Afin f) U := by
    intro f hf
    apply (terminalAtlasChildSeries_smooth C hm S.room Q f.1 f.2 (kids.kids f.1 f.2) ?_).mono
      (fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩)
    exact fun a ha => displayedDeepFactorChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B
      t ht hm f (mem_termFactors hτ hf) ha
  have herr : ∀ f ∈ τ.factors, SubJetBound (fun x => Acur f x - Afin f x)
      ((A.test idx).input z) word (B.constant * Real.exp (-T * u)) := by
    intro f hf
    exact factorSeries_deep_subJetBound_terminal C γ scaleCoeff scaleRep h_src A E B
      t ht hm idx hz hb S hxS hS f (mem_termFactors hτ hf) hw
  have hcurBound : ∀ f ∈ τ.factors, SubJetBound (Acur f) ((A.test idx).input z) word
      ((D + B.constant) * Real.exp ((-lower f + eta) * u)) := by
    intro f hf
    have hh := subJetBound_add hU ((hcur f hf).sub (hfin f hf)) (hfin f hf) hxU (herr f hf) (hseries f hf)
    have heq : (fun x => Acur f x - Afin f x + Afin f x) = Acur f := by funext x; ring
    rw [heq] at hh
    refine hh.mono ?_
    have hexp : Real.exp (-T * u) ≤ Real.exp ((-lower f + eta) * u) :=
      Real.exp_le_exp.mpr (by nlinarith [hlower f hf])
    have he : -(lower f - eta) * u = (-lower f + eta) * u := by ring
    change B.constant * Real.exp (-T * u) + D * Real.exp (-(lower f - eta) * u) ≤ _
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hexp hB]
  have hfinBound : ∀ f ∈ τ.factors, SubJetBound (Afin f) ((A.test idx).input z) word
      ((D + B.constant) * Real.exp ((-lower f + eta) * u)) := by
    intro f hf
    refine (hseries f hf).mono ?_
    have he : -(lower f - eta) * u = (-lower f + eta) * u := by ring
    change D * Real.exp (-(lower f - eta) * u) ≤ _
    rw [he]
    nlinarith [Real.exp_nonneg ((-lower f + eta) * u)]
  have hprod := subJetBound_list_prod_exp_error hU hcur hfin hxU lower hlower
    (by linarith : 1 ≤ D + B.constant) hB heta hu hcurBound hfinBound herr
  simpa only [BandExpansion.factorProduct_value] using hprod

end Hilbert16.ExponentialMonomial
