import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderOrder
import Hilbert16.ExponentialMonomial.Pending.MixedExponentialRemainderWord
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Taylor approximation of exponential deep background increments -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Positive background series are smooth in every room containing their children. -/
theorem BandExpansion.backgroundIncrement_room_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms) (kids : BandChildren m j.val) (l : Fin m)
    (hsub : TaylorSeries.FactorsWithin (termFactors terms)
      (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (BandExpansion.backgroundIncrement kids l)) (s.domain ∩ S.domain) := by
  have heq : (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (BandExpansion.backgroundIncrement kids l)) =
      fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
        (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) := by
    funext x
    exact BandExpansion.backgroundIncrement_value_eq_positive kids l _ _
  rw [heq]
  exact TaylorRoom.series_value_smooth s S _ hsub

/-- The exponential of a scalar multiple of the aggregate deep increment
has a common analytic Taylor approximation of any prescribed decay. -/
theorem deepBackgroundIncrement_taylor_uniformOrder
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (c : ℂ) (M : ℝ) (N0 : ℕ) :
    let r := R.derivatives.sup List.length
    ∃ (N : ℕ) (D : ℝ), N0 ≤ N ∧ r ≤ N ∧ 1 ≤ D ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain → ∀ l : Fin m,
        let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
        TaylorSeries.FactorsWithin (termFactors terms)
          (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) →
        let f := fun x => c * TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.backgroundIncrement kids l)
        SubJetBound (fun x => Complex.exp (f x) - exponentialTaylor N (f x))
          ((A.test idx).input z) word
          (D * Real.exp (-M * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro r
  obtain ⟨D0, hD0, hbounds⟩ := deepBackgroundIncrement_uniform_value_jets
    C γ scaleCoeff scaleRep h_src A E B
  let sigma := min B.fringePrecision 2
  have hsigma : 0 < sigma := lt_min B.fringePrecision_positive (by norm_num)
  let Av := ‖c‖ * (2 * B.constant)
  have hAv : 0 ≤ Av := mul_nonneg (norm_nonneg c) (mul_nonneg (by norm_num) B.constant_positive.le)
  let Dj := max 1 (‖c‖ * D0)
  have hDj : 1 ≤ Dj := le_max_left _ _
  obtain ⟨N, hN0, hrN, horder⟩ :=
    exponentialRemainderOrder_exists sigma 0 M hsigma le_rfl r N0
  let D := (r.factorial : ℝ) * Dj ^ r * (max 1 Av) ^ N * Real.exp Av
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) (one_le_pow₀ hDj))
      (one_le_pow₀ (le_max_left _ _))) (Real.one_le_exp hAv)
  refine ⟨N, D, hN0, hrN, hD, ?_⟩
  intro t ht hnext idx word hw z hz hb s hs hxs terms S hS hxS l kids hsub f v hv
  let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  obtain ⟨hvalue, hjets⟩ := hbounds t ht hnext idx word hw z hz hb s hs hxs terms S hS hxS l hsub
  have hfin := BandExpansion.backgroundIncrement_room_smooth hnext s S kids l hsub
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (s.domain ∩ S.domain) := contDiffOn_const.mul hfin
  have hval : ‖f ((A.test idx).input z)‖ ≤ Av * Real.exp (-sigma * u) := by
    dsimp [f]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hvalue (norm_nonneg c)).trans_eq (by dsimp [Av]; ring)
  have hscaled : SubJetBound f ((A.test idx).input z) word Dj :=
    (subJetBound_scalar_mul (s.domain_open.inter S.domain_open) hfin ⟨hxs, hxS⟩ c hjets).mono
      (le_max_right _ _)
  have hvR : v.length ≤ r := hv.length_le.trans (Finset.le_sup hw)
  have hTaylor := independentJet_exp_sub_taylor_separate_bounds
    (s.domain_open.inter S.domain_open) hf v N ⟨hxs, hxS⟩ Av Dj sigma 0 u
    hAv hDj hsigma.le le_rfl hu (hvR.trans hrN) hval
    (fun w hwv => by simpa using hscaled w (hwv.trans hv))
  have hcoef : (v.length.factorial : ℝ) * Dj ^ v.length ≤ (r.factorial : ℝ) * Dj ^ r :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hvR)
      (pow_le_pow_right₀ hDj hvR) (by positivity) (by positivity)
  have hdecay : Real.exp (-(((N - v.length : ℕ) : ℝ) * sigma - (v.length : ℝ) * 0) * u) ≤
      Real.exp (-M * u) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (horder v.length hvR) hu
    nlinarith
  exact hTaylor.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.exp_nonneg _))
    hdecay (Real.exp_nonneg _) (by dsimp [D]; positivity))

end Hilbert16.ExponentialMonomial
