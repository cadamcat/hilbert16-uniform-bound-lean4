import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesFringe
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateTranslationExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleJetUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductValues
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SelectedBackgroundChildGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SelectedBackgroundChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform coefficient bounds with cost proportional to atlas factor count -/

noncomputable section

open Classical Set Filter
open scoped Topology

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A positive coefficient pays a fixed loss only for its raw atlas
factors. Its legal dependent scales spend any prescribed positive loss. -/
theorem scaleProductCoefficient_fringe_subJetBound_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m (t.band.val + 1)) (hτ : TaylorTerm.ScaleProduct F t.band.val τ)
    (hfac : ∀ f ∈ τ.factors, f ∈ deepChildFactorSet
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
      (displayedTerms C γ t.sign t.band t.prefixValues))
    (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
          (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => τ.value (S.valuation x)) ((A.test idx).input z) word
          (D * Real.exp ((((τ.factors.length : ℝ) * eta) + epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨L, hL, hvalue⟩ := hτ.exists_scale_list
  let zeta := epsilon / ((L.length : ℝ) + 1)
  have hzeta : 0 < zeta := div_pos heps (by positivity)
  obtain ⟨Hc, hHc, hcoef⟩ := selectedBackgroundChild_fringe_growth_at_margin A E B
    (displayedSourceRequest F C γ scaleCoeff scaleRep R) K hG eta heta hside
  obtain ⟨Hs, Ds, hDs, hHs, hscale⟩ := currentRoom_scale_fringe_subJetBound A E B zeta hzeta
  let r := R.derivatives.sup List.length
  let D := ‖τ.coeff‖ * (2 : ℝ) ^ r *
    ((2 : ℝ) ^ r * Real.exp |K|) ^ τ.factors.length * ((2 : ℝ) ^ r * Ds) ^ L.length
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let H : RateThreshold m := ⟨Hc.comparisons ++ Hs.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHc e he
    · exact hHs e he
  · intro idx word hw z hz hb hr terms S hS hxS hDset
    have hrc : Hc.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrs : Hs.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    let jN : Fin m := ⟨t.band.val + 1, hnext⟩
    have hzN := (fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
    have hxroom := ((S.mem_domain _).mp hxS).1
    let V := fun f x => (S.valuation x).factor f
    let Z := fun l x => S.room.scaleValue l x
    have hVs : ∀ f ∈ τ.factors, ContDiffOn ℝ (⊤ : ℕ∞) (V f) S.domain := by
      intro f hf
      have hmem := hDset (hfac f hf)
      have heq : V f = fun x => S.factorValue x ⟨f, hmem⟩ := by
        funext x
        simp [V, TaylorRoom.valuation, hmem]
      rw [heq]
      exact S.factorValue_smooth _
    have hZj : ∀ l ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (Z l) S.domain := fun l _ =>
      (S.room.scale_smooth l).mono fun x hx => ((S.mem_domain x).mp hx).1
    have hVj : ∀ f ∈ τ.factors, SubJetBound (V f) ((A.test idx).input z) word (Real.exp (eta * u + |K|)) := by
      intro f hf
      have occurrence := displayedDeepSeries_factor_fringe C γ scaleCoeff scaleRep h_src A E B t ht f (hfac f hf)
      refine selectedBackgroundChild_room_subJetBound (E idx) h_src S hS
        (B.coverage idx z hb) hxS f (hDset (hfac f hf))
        ⟨_, occurrence, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩ ?_
      intro v hv
      exact hcoef idx t.sign t.band hnext f.1 f.2 occurrence v
        (R.derivatives_sublist word hw v hv) z hz hb hrc
    have hZb : ∀ l ∈ L, SubJetBound (Z l) ((A.test idx).input z) word (Ds * Real.exp (zeta * u)) := by
      intro l hl
      have hband : t.band ≤ jN := by rw [Fin.le_def]; dsimp [jN]; omega
      have hnl : jN ≤ l := by rw [Fin.le_def]; dsimp [jN]; have := (hL l hl).1; omega
      exact hscale idx t.sign t.band word (h_src.2.2.1 hw) z hz hb.2 hrs jN hband hzN S.room hS hxroom l hnl
    have hprodV := subJetBound_list_prod_const S.domain_open hVs hxS (Real.exp_nonneg _) hVj
    have hprodZ := subJetBound_list_prod_const S.domain_open hZj hxS
      (mul_nonneg (zero_le_one.trans hDs) (Real.exp_nonneg _)) hZb
    have hpVs := list_prod_contDiffOn_local V hVs
    have hpZs := list_prod_contDiffOn_local Z hZj
    have hmul := subJetBound_mul S.domain_open hpVs hpZs hxS hprodV hprodZ
    have hh := subJetBound_scalar_mul S.domain_open (hpVs.mul hpZs) hxS τ.coeff hmul
    have heq : (fun x => τ.value (S.valuation x)) =ᶠ[𝓝 ((A.test idx).input z)]
        (fun x => τ.coeff * ((τ.factors.map fun f => V f x).prod * (L.map fun l => Z l x).prod)) := by
      filter_upwards [S.domain_open.mem_nhds hxS] with x hx
      rw [hvalue (S.valuation x) (fun l hl hfree => dependentScale_value_eq_room hnext S l
        (by rw [Fin.lt_def]; exact hl) hfree x hx)]
      dsimp only [V, Z, TaylorRoom.valuation, CurrentRoom.scaleValue]
      ring
    intro v hv
    rw [(complexIndependentJet_eventuallyEq heq v).self_of_nhds]
    refine (hh v hv).trans ?_
    have hpow : (2 : ℝ) ^ word.length ≤ 2 ^ r :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.le_sup hw)
    have hconst : ‖τ.coeff‖ * ((2 : ℝ) ^ word.length *
        ((2 : ℝ) ^ word.length * Real.exp |K|) ^ τ.factors.length *
        ((2 : ℝ) ^ word.length * Ds) ^ L.length) ≤ D := by
      calc
        _ ≤ ‖τ.coeff‖ * ((2 : ℝ) ^ r *
            ((2 : ℝ) ^ r * Real.exp |K|) ^ τ.factors.length *
            ((2 : ℝ) ^ r * Ds) ^ L.length) := by gcongr
        _ = D := by dsimp [D]; ring
    have hpay : (L.length : ℝ) * zeta ≤ epsilon := by
      dsimp [zeta]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (L.length : ℝ) + 1)).mpr
      nlinarith
    have hbnd : Real.exp (((τ.factors.length : ℝ) * eta + (L.length : ℝ) * zeta) * u) ≤
        Real.exp (((τ.factors.length : ℝ) * eta + epsilon) * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hraw : ((2 : ℝ) ^ word.length * Real.exp (eta * u + |K|)) ^ τ.factors.length =
        ((2 : ℝ) ^ word.length * Real.exp |K|) ^ τ.factors.length *
          Real.exp ((τ.factors.length : ℝ) * eta * u) := by
      rw [show (2 : ℝ) ^ word.length * Real.exp (eta * u + |K|) =
        ((2 : ℝ) ^ word.length * Real.exp |K|) * Real.exp (eta * u) by
          rw [Real.exp_add]; ring, mul_pow, ← Real.exp_nat_mul]
      congr 1
      congr 1
      ring
    have hscales : ((2 : ℝ) ^ word.length * (Ds * Real.exp (zeta * u))) ^ L.length =
        ((2 : ℝ) ^ word.length * Ds) ^ L.length * Real.exp ((L.length : ℝ) * zeta * u) := by
      rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]
      congr 1
      congr 1
      ring
    have hexp : Real.exp ((τ.factors.length : ℝ) * eta * u) *
        Real.exp ((L.length : ℝ) * zeta * u) =
        Real.exp (((τ.factors.length : ℝ) * eta + (L.length : ℝ) * zeta) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (‖τ.coeff‖ * ((2 : ℝ) ^ word.length *
          ((2 : ℝ) ^ word.length * Real.exp |K|) ^ τ.factors.length *
          ((2 : ℝ) ^ word.length * Ds) ^ L.length)) *
          Real.exp (((τ.factors.length : ℝ) * eta + (L.length : ℝ) * zeta) * u) := by
        rw [hraw, hscales]
        calc
          _ = (‖τ.coeff‖ * ((2 : ℝ) ^ word.length *
              ((2 : ℝ) ^ word.length * Real.exp |K|) ^ τ.factors.length *
              ((2 : ℝ) ^ word.length * Ds) ^ L.length)) *
              (Real.exp ((τ.factors.length : ℝ) * eta * u) *
                Real.exp ((L.length : ℝ) * zeta * u)) := by ring
          _ = _ := by rw [hexp]
      _ ≤ D * Real.exp (((τ.factors.length : ℝ) * eta + epsilon) * u) :=
        mul_le_mul hconst hbnd (Real.exp_nonneg _) hD

#print axioms scaleProductCoefficient_fringe_subJetBound_uniform

end Hilbert16.ExponentialMonomial
