import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Deep factor-product approximation with its support-based decay -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The exact deep factor transitions preserve the sum of all support lower
bounds when their errors are multiplied by the other factors. -/
theorem displayedDeepFactorProduct_error_nonterminal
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
    {D eta : ℝ} (hD : 1 ≤ D) (heta : 0 ≤ eta)
    (hseries : ∀ f ∈ τ.factors,
      SubJetBound (fun x => TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
        (BandExpansion.factorSeries (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2))
        ((A.test idx).input z) word
        (D * Real.exp (-(atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 - eta) *
          (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re))) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let T := max 0 t.budget + displayedTransitionDepth C γ t
    let lower := fun f : Fin m × Space t.band.val =>
      atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    SubJetBound (fun x => (τ.factors.map fun f => (Rcur.valuation x).factor f).prod -
      TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
        (BandExpansion.factorProduct kids τ)) ((A.test idx).input z) word
      ((τ.factors.length : ℝ) * ((2 : ℝ) ^ word.length * (D + B.constant)) ^ τ.factors.length *
        B.constant * Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u)) := by
  intro kids T lower u
  let U := Rcur.domain ∩ S.domain
  have hU : IsOpen U := Rcur.domain_open.inter S.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨hxR, hxS⟩
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hB : 0 ≤ B.constant := B.constant_positive.le
  have hshift : 0 ≤ coreKidShift C t.sign t.band.val t.band.isLt τ := by
    unfold coreKidShift
    exact neg_nonneg.mpr (min_le_left _ _)
  have hT : 0 ≤ T := by
    have hdepth := displayedTerm_sourceDepth C γ t τ hτ
    dsimp [T]
    linarith [le_max_left (0 : ℝ) t.budget]
  have hlower : ∀ f ∈ τ.factors, lower f ≤ 0 := by
    intro f _
    dsimp [lower, atlasChildLower]
    rw [Finset.fold_min_le]
    exact Or.inl le_rfl
  have hsub : ∀ f ∈ τ.factors,
      TaylorSeries.FactorsWithin (termFactors terms) (BandExpansion.factorSeries kids f.1 f.2) := by
    intro f hf p hp g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    simp only [TaylorTerm.factor, List.mem_singleton] at hg
    subst g
    exact hfac f hf a (Finset.mem_toList.mp ha)
  let Acur := fun (f : Fin m × Space t.band.val) (x : ComplexSpace (n + k)) => (Rcur.valuation x).factor f
  let Afin := fun (f : Fin m × Space t.band.val) (x : ComplexSpace (n + k)) => TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
    (BandExpansion.factorSeries kids f.1 f.2)
  have hcur : ∀ f ∈ τ.factors, ContDiffOn ℝ (⊤ : ℕ∞) (Acur f) U := by
    intro f hf
    have hf' := mem_termFactors hτ hf
    have hfun : Acur f = fun x => Rcur.factorValue x ⟨f, hf'⟩ := by
      funext x
      simp [Acur, TaylorRoom.valuation, hf']
    rw [hfun]
    exact (Rcur.factorValue_smooth _).mono inter_subset_left
  have hfin : ∀ f ∈ τ.factors, ContDiffOn ℝ (⊤ : ℕ∞) (Afin f) U := by
    intro f hf
    exact (TaylorRoom.series_value_smooth Rcur.room S _ (hsub f hf)).mono
      (fun x hx => ⟨((Rcur.mem_domain x).mp hx.1).1, hx.2⟩)
  have herr : ∀ f ∈ τ.factors,
      SubJetBound (fun x => Acur f x - Afin f x) ((A.test idx).input z) word
        (B.constant * Real.exp (-T * u)) := by
    intro f hf
    exact factorSeries_deep_subJetBound_nonterminal C γ scaleCoeff scaleRep h_src A E B
      t ht hnext idx hz hb Rcur hxR hR S hxS hS f (mem_termFactors hτ hf) (hsub f hf) hw
  have hcurBound : ∀ f ∈ τ.factors,
      SubJetBound (Acur f) ((A.test idx).input z) word
        ((D + B.constant) * Real.exp ((-lower f + eta) * u)) := by
    intro f hf
    have hsum := subJetBound_add hU ((hcur f hf).sub (hfin f hf)) (hfin f hf) hxU
      (herr f hf) (hseries f hf)
    have heq : (fun x => Acur f x - Afin f x + Afin f x) = Acur f := by funext x; ring
    rw [heq] at hsum
    refine hsum.mono ?_
    have hexp : Real.exp (-T * u) ≤ Real.exp ((-lower f + eta) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hlower f hf]
    have heqArg : -(lower f - eta) * u = (-lower f + eta) * u := by ring
    change B.constant * Real.exp (-T * u) + D * Real.exp (-(lower f - eta) * u) ≤ _
    rw [heqArg]
    nlinarith [mul_le_mul_of_nonneg_left hexp hB]
  have hfinBound : ∀ f ∈ τ.factors,
      SubJetBound (Afin f) ((A.test idx).input z) word
        ((D + B.constant) * Real.exp ((-lower f + eta) * u)) := by
    intro f hf
    refine (hseries f hf).mono ?_
    have heqArg : -(lower f - eta) * u = (-lower f + eta) * u := by ring
    change D * Real.exp (-(lower f - eta) * u) ≤ _
    rw [heqArg]
    nlinarith [Real.exp_nonneg ((-lower f + eta) * u)]
  have hprod := subJetBound_list_prod_exp_error hU hcur hfin hxU lower hlower
    (by linarith : 1 ≤ D + B.constant) hB heta hu hcurBound hfinBound herr
  have hvalue (x : ComplexSpace (n + k)) :
      TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
        (BandExpansion.factorProduct kids τ) = (τ.factors.map fun f => Afin f x).prod := by
    have hfold : ∀ fs : List (Fin m × Space t.band.val),
        TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
          (fs.foldr (fun f acc => TaylorSeries.mul (BandExpansion.factorSeries kids f.1 f.2) acc)
            TaylorSeries.one) = (fs.map fun f => Afin f x).prod := by
      intro fs
      induction fs with
      | nil => simp [TaylorSeries.value_one]
      | cons f fs ih =>
        simp only [List.foldr_cons, TaylorSeries.value_mul, ih, List.map_cons, List.prod_cons]
        rfl
    exact hfold τ.factors
  have heq : (fun x => (τ.factors.map fun f => (Rcur.valuation x).factor f).prod -
      TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
        (BandExpansion.factorProduct kids τ)) =
      fun x => (τ.factors.map fun f => Acur f x).prod - (τ.factors.map fun f => Afin f x).prod := by
    funext x
    rw [hvalue]
  rw [heq]
  exact hprod

end Hilbert16.ExponentialMonomial
