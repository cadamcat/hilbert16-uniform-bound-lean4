import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FringePhaseThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Exponential replacement of actual background increments by deep series -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Substituting the aggregate deep increment into an exponential preserves
its complete deep transition error rate, with one common prefactor. -/
theorem backgroundExponential_deep_replacement_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) (c : ℂ) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain → ∀ l : Fin m,
        let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
        TaylorSeries.FactorsWithin (termFactors terms)
          (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) →
        SubJetBound (fun x => Complex.exp (c * backgroundRoomIncrement hnext l s S.room x) -
          Complex.exp (c * TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.backgroundIncrement kids l))) ((A.test idx).input z) word
          (D * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Dg, hDg, hfinite⟩ := deepBackgroundIncrement_uniform_value_jets
    C γ scaleCoeff scaleRep h_src A E B
  obtain ⟨_, _, hinc⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  let C0 := ‖c‖ * B.constant
  have hC0 : 0 ≤ C0 := mul_nonneg (norm_nonneg c) B.constant_positive.le
  obtain ⟨H, hH, hphase⟩ := owningFringe_phase_ge_uniform A C0
  let Dj := max 1 (‖c‖ * Dg)
  have hDj : 1 ≤ Dj := le_max_left _ _
  let r := R.derivatives.sup List.length
  let De := (r.factorial : ℝ) * Dj ^ r * Real.exp Dj
  have hDe : 0 ≤ De := by dsimp [De]; positivity
  let D := (2 : ℝ) ^ r * De * (r.factorial : ℝ) * C0 * Real.exp 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨H, D, hD, hH.expressions, ?_⟩
  intro t ht hnext idx word hw z hz hb hr s hs hxs terms S hS hxS l kids hsub
  let T := max 0 t.budget + displayedTransitionDepth C γ t
  let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
  let x0 := (A.test idx).input z
  let g := fun x => c * TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
    (BandExpansion.backgroundIncrement kids l)
  let f := fun x => c * backgroundRoomIncrement hnext l s S.room x
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hxU : x0 ∈ U := ⟨hxs, hxS⟩
  have hfin := BandExpansion.backgroundIncrement_room_smooth hnext s S kids l hsub
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_const.mul hfin
  have hi := (hinc idx t.sign t.band hnext l s S.room z hs hS hxs
    (((S.mem_domain _).mp hxS).1) hz hb.2).1
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := contDiffOn_const.mul
    (hi.mono fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)
  have hgj : SubJetBound g x0 word Dj :=
    (subJetBound_scalar_mul hU hfin hxU c
      (hfinite t ht hnext idx word hw z hz hb s hs hxs terms S hS hxS l hsub).2).mono
      (le_max_right _ _)
  have hbase : SubJetBound (fun x => Complex.exp (g x)) x0 word De := by
    apply (subJetBound_exp hU hg hxU hDj hgj).mono
    have hnorm : ‖Complex.exp (g x0)‖ ≤ Real.exp Dj := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hgj.value_le)
    exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le (Finset.le_sup hw))
      (pow_le_pow_right₀ hDj (Finset.le_sup hw)) (by positivity) (by positivity))
      hnorm (norm_nonneg _) (by positivity)
  have herr0 := backgroundIncrement_deep_subJetBound_nonterminal C γ scaleCoeff scaleRep
    h_src A E B t ht hnext idx hz hb s hs hxs S hxS hS l hsub hw
  let delta := C0 * Real.exp (-T * u)
  have herr : SubJetBound (fun x => f x - g x) x0 word delta := by
    have heq : (fun x => f x - g x) = fun x => c * (backgroundRoomIncrement hnext l s S.room x -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.backgroundIncrement kids l)) := by funext x; dsimp [f, g]; ring
    rw [heq]
    exact (subJetBound_scalar_mul hU ((hi.mono fun x hx =>
      ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩).sub hfin) hxU c herr0).mono
      (le_of_eq (by dsimp [delta, C0]; ring))
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hT : 2 ≤ T := displayedDeepBudget_ge_two C γ t
  have hCu : C0 ≤ u := hphase idx t.sign t.band z hz hr
  have hdelta : 0 ≤ delta := mul_nonneg hC0 (Real.exp_nonneg _)
  have hdelta1 : delta ≤ 1 := by
    have hCe : C0 ≤ Real.exp C0 := by linarith [Real.add_one_le_exp C0]
    calc
      delta ≤ Real.exp C0 * Real.exp (-T * u) :=
        mul_le_mul_of_nonneg_right hCe (Real.exp_nonneg _)
      _ = Real.exp (C0 - T * u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hbound := subJetBound_exponential_difference hU hf hg hxU hdelta hdelta1 hbase herr
  refine hbound.mono ?_
  calc
    _ ≤ (2 : ℝ) ^ word.length * De * (word.length.factorial : ℝ) * delta * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdelta1) (by positivity)
    _ = ((2 : ℝ) ^ word.length * De * (word.length.factorial : ℝ) * C0 * Real.exp 1) *
        Real.exp (-T * u) := by dsimp [delta]; ring
    _ ≤ D * Real.exp (-T * u) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have hlen : word.length ≤ r := Finset.le_sup hw
      dsimp [D]
      gcongr <;> first | exact hlen | norm_num

end Hilbert16.ExponentialMonomial
