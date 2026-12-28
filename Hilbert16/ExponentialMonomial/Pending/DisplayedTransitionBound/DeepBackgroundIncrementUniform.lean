import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform bounds for aggregate deep background increments -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every deep transition has at least two units of positive depth. -/
theorem displayedDeepBudget_ge_two (C : PacketCore Tag F n b) (γ : Space m)
    (t : TransitionRequest m) :
    2 ≤ max 0 t.budget + displayedTransitionDepth C γ t := by
  have hfold : ∀ xs : List ℝ, 0 ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => exact ih.trans (le_max_right _ _)
  unfold displayedTransitionDepth
  linarith [hfold ((displayedTerms C γ t.sign t.band t.prefixValues).map
    (coreKidShift C t.sign t.band.val t.band.isLt)), le_max_left (0 : ℝ) t.budget]

/-- The whole deep positive series has uniformly bounded requested jets.
Its value retains the minimum of the background precision and two. -/
theorem deepBackgroundIncrement_uniform_value_jets
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    ∃ D : ℝ, 1 ≤ D ∧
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
        let f := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.backgroundIncrement kids l)
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        ‖f ((A.test idx).input z)‖ ≤
          (2 * B.constant) * Real.exp (-(min B.fringePrecision 2) * u) ∧
        SubJetBound f ((A.test idx).input z) word D := by
  obtain ⟨Di, hDi, hinc⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  refine ⟨Di + B.constant, by linarith [B.constant_positive], ?_⟩
  intro t ht hnext idx word hw z hz hb s hs hxs terms S hS hxS l kids hsub f u
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hxSroom := ((S.mem_domain _).mp hxS).1
  obtain ⟨hismooth, hivalue, hijets⟩ := hinc idx t.sign t.band hnext l s S.room z
    hs hS hxs hxSroom hz hb.2
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomIncrement hnext l s S.room) U :=
    hismooth.mono (fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
    have hh := TaylorRoom.series_value_smooth s S
      (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) hsub
    have heq : f = fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
        (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) := by
      funext x
      exact BandExpansion.backgroundIncrement_value_eq_positive kids l _ _
    rw [heq]
    exact hh
  have herr := backgroundIncrement_deep_subJetBound_nonterminal C γ scaleCoeff scaleRep
    h_src A E B t ht hnext idx hz hb s hs hxs S hxS hS l hsub hw
  let T := max 0 t.budget + displayedTransitionDepth C γ t
  have hT : 2 ≤ T := displayedDeepBudget_ge_two C γ t
  have heT : Real.exp (-T * u) ≤ Real.exp (-(min B.fringePrecision 2) * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_right B.fringePrecision (2 : ℝ)]
  have heB : Real.exp (-B.fringePrecision * u) ≤
      Real.exp (-(min B.fringePrecision 2) * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_left B.fringePrecision (2 : ℝ)]
  have he1 : Real.exp (-T * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hcancel : (fun x => backgroundRoomIncrement hnext l s S.room x -
      (backgroundRoomIncrement hnext l s S.room x - f x)) = f := by funext x; ring
  constructor
  · have heval := herr.value_le
    change ‖backgroundRoomIncrement hnext l s S.room ((A.test idx).input z) -
      f ((A.test idx).input z)‖ ≤ B.constant * Real.exp (-T * u) at heval
    calc
      _ = ‖backgroundRoomIncrement hnext l s S.room ((A.test idx).input z) -
          (backgroundRoomIncrement hnext l s S.room ((A.test idx).input z) -
            f ((A.test idx).input z))‖ := by congr 1; ring
      _ ≤ ‖backgroundRoomIncrement hnext l s S.room ((A.test idx).input z)‖ +
          ‖backgroundRoomIncrement hnext l s S.room ((A.test idx).input z) -
            f ((A.test idx).input z)‖ := norm_sub_le _ _
      _ ≤ B.constant * Real.exp (-B.fringePrecision * u) + B.constant * Real.exp (-T * u) :=
        add_le_add hivalue heval
      _ ≤ (2 * B.constant) * Real.exp (-(min B.fringePrecision 2) * u) := by
        have h1 := mul_le_mul_of_nonneg_left heB B.constant_positive.le
        have h2 := mul_le_mul_of_nonneg_left heT B.constant_positive.le
        linarith
  · have hib : SubJetBound (backgroundRoomIncrement hnext l s S.room)
        ((A.test idx).input z) word Di :=
      fun v hv => hijets v (h_src.2.2.1 (R.derivatives_sublist word hw v hv))
    have hh := subJetBound_sub hU hi (hi.sub hf) hxU hib herr
    rw [hcancel] at hh
    exact hh.mono (by nlinarith [mul_le_mul_of_nonneg_left he1 B.constant_positive.le])

end Hilbert16.ExponentialMonomial
