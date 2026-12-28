import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedGrowthNumerical
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceLossEvent
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Rate and gap cuts for the fixed displayed monomial sources -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The installed displayed bounds require the base cut, the numerical
scale cut, and the selected raw cut. Any additional cost of the raw cut
retains its own numerical tail. Source: 04-calculus.tex:46–77,288–354. -/
theorem displayedMergedThreshold_paidBy (B : DifferentiatedPacketBounds A E)
    (N : ℕ) {H : RateThreshold m} (raw : PaidByNumericalTail A B.threshold H) :
    PaidByNumericalTail A B.threshold (displayedMergedThreshold B N H) := by
  obtain ⟨tail, names, ready⟩ := raw
  have scale : CommonFar A (scaleThreshold m N) := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact Or.inl ⟨j, rfl⟩
  refine ⟨⟨(scaleThreshold m N).comparisons ++ tail.comparisons⟩, scale.append names, ?_⟩
  intro i u base far
  obtain ⟨scaleReady, tailReady⟩ := (RateThreshold.ready_append (scaleThreshold m N) tail).mp far
  exact (RateThreshold.ready_append _ _).mpr
    ⟨base, (RateThreshold.ready_append _ _).mpr ⟨scaleReady, ready i u base tailReady⟩⟩

/-- The monomial keeps the base numerical source-loss tail, even when the
family uses other comparisons. Its baseline already contains the old baseline
and the selected displayed raw threshold.
Source: 04-calculus.tex:59–72,315–354,407–429. -/
theorem displayedSourceLosses_of_base (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (paid : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (raw : DisplayedBaseRawInput F C γ scaleCoeff scaleRep paid ι A E B)
    (baseLosses : NumericalSourceLossesOn E B) :
    NumericalSourceLossesOn
      (A := A.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q paid) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep paid (E i))
      (displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep paid ι A E B N raw) := by
  intro ε positive
  have factor : 0 < raw.lossFactor := one_pos.trans_le raw.raw_loss.factor_ge_one
  let η := ε / raw.lossFactor
  have ηpos : 0 < η := div_pos positive factor
  obtain ⟨c, H, hc, numerical, losses⟩ := baseLosses η ηpos
  let K := raw.lossFactor * c + raw.lossShift
  let B' := displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep paid ι A E B N raw
  let cut : RateThreshold m := ⟨B'.threshold.comparisons ++ H.comparisons⟩
  have includeBase (i : ι) (u : ℝ) (ready : cut.Ready (A.test i).path u) :
      RateThreshold.Ready ⟨B.threshold.comparisons ++ H.comparisons⟩ (A.test i).path u := by
    intro d hd
    rcases List.mem_append.mp hd with base | tail
    · have h : B'.threshold.Ready (A.test i).path u := fun d hd => ready d (List.mem_append_left _ hd)
      exact displayedMergedThreshold_ready_base B N raw.rawThreshold h d base
    · exact ready d (List.mem_append_right _ tail)
  have inherited := displayedNumericalSourceLossBoundsOfBase F C γ scaleCoeff scaleRep paid ι A E B N raw
    ηpos.le hc cut (losses.imp_cut includeBase) (K := K) le_rfl
  have level : raw.lossFactor * η = ε := mul_div_cancel₀ ε factor.ne'
  rw [level] at inherited
  exact ⟨K, H, add_nonneg (mul_nonneg factor.le hc) raw.raw_loss.shift_nonneg, numerical, inherited⟩

#print axioms displayedSourceLosses_of_base
#print axioms displayedGrowthThreshold_commonFar
#print axioms displayedMergedThreshold_paidBy

end Hilbert16.CleanRoom
