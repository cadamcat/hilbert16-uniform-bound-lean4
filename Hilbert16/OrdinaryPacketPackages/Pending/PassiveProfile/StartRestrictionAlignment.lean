import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private theorem finish_replaceControlled
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {cut anchor : ι → ℝ}
    {D : ControlledPacketStartRestriction A cut anchor}
    {eval₀ : ∀ i, PacketEvaluation C (D.family.test i)}
    {F₁ : ControlledPacketTests F b R ι}
    {eval₁ : ∀ i, PacketEvaluation C (F₁.test i)}
    (agree : ∀ i, PacketStartEvaluationAgreement (E i) (eval₀ i))
    (U₁ : UniformPacketBounds F₁ eval₁)
    (L₁ : FixedSourceLossData F₁ eval₁ U₁)
    (U₂ : UniformPacketBounds D.family eval₀)
    (hconst : U₂.constant = B.toUniformPacketBounds.constant)
    (hth : U₂.threshold = B.toUniformPacketBounds.threshold)
    (hjp : U₂.joinPrecision = B.toUniformPacketBounds.joinPrecision)
    (hfp : U₂.fringePrecision = B.toUniformPacketBounds.fringePrecision)
    (hsc : U₂.sourceCount = B.toUniformPacketBounds.sourceCount)
    (hsp : U₂.sourcePrecision = B.toUniformPacketBounds.sourcePrecision)
    (hcounts : ∀ i sign j atom ha word hw direction,
      (U₂.sources i sign j atom ha word hw direction).count =
        (B.toUniformPacketBounds.sources i sign j atom ha word hw direction).count)
    (hterms : ∀ i sign j atom ha word hw direction
        (q : Fin (U₂.sources i sign j atom ha word hw direction).count),
      PacketSourceStartRestriction
        ((B.toUniformPacketBounds.sources i sign j atom ha word hw direction).source
          (Fin.cast (hcounts i sign j atom ha word hw direction) q))
        ((U₂.sources i sign j atom ha word hw direction).source q) (cut i))
    (L₂ : FixedSourceLossData D.family eval₀ U₂)
    (hev₁ : FixedSourceLossEvent F₁ eval₁ U₁ L₁)
    (hlosses₁ : ∀ (epsilon K : ℝ) (H : RateThreshold m),
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData epsilon K H →
        NumericalSourceLossBounds F₁ eval₁ U₁ L₁ epsilon K H)
    (hcomp_thresh : F₁.threshold.comparisons = D.family.threshold.comparisons)
    (hth_u12 : U₁.threshold = U₂.threshold)
    (htrans_num : ∀ (epsilon K : ℝ) (H : RateThreshold m),
      NumericalSourceLossBounds F₁ eval₁ U₁ L₁ epsilon K H →
        NumericalSourceLossBounds D.family eval₀ U₂ L₂ epsilon K H)
    (hbg_tr₂ : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
      UniformBackgroundTransition D.family eval₀ l sign j t.budget U₂.threshold U₂.constant)
    (hbg_trunc₂ : ∀ l sign j t (ht : t ∈ R.transitions) matchAt,
      (hbg_tr₂ l sign j t ht matchAt).truncation =
        (B.background_transition l sign j t ht matchAt).truncation)
    (hbg_ltr₂ : ∀ l sign (j : Fin m) (α : Space j.val) t, t ∈ R.transitions →
      α ≠ 0 → RequestedBackgroundTransition R l sign j α t →
        UniformBackgroundLabelTransition D.family eval₀ l sign j α t.budget U₂.threshold U₂.constant)
    (hdiff_bg₂ : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l word,
      word ∈ R.derivatives → ∀ z,
      z ∈ ((D.family.test i).geometry.room sign j).collar →
        U₂.threshold.Ready (D.family.test i).path z.re →
        ‖((eval₀ i).background sign j l).jet word z -
          ((eval₀ i).background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
        U₂.constant * Real.exp (-U₂.joinPrecision * (D.family.test i).path.joinCost j z.re))
    (htrunc₂ : ∀ t (ht : t ∈ R.transitions),
      (U₂.transition t ht).truncation = (B.toUniformPacketBounds.transition t ht).truncation)
    (hjw₂ : L₂.joinWeight = B.joinWeight)
    (hjr₂ : L₂.joinReserve = B.joinReserve)
    (growth : ∀ L K, PacketLabelGrowth A E L K → PacketLabelGrowth D.family eval₀ L K) :
    ∃ Q' : PacketFamilyStartRestriction A E B cut anchor,
      Q'.controlled = D ∧ HEq Q'.evaluation eval₀ := by
  have hev₂ : FixedSourceLossEvent D.family eval₀ U₂ L₂ := by
    intro epsilon heps
    obtain ⟨K₀, H₀, hH₀, hKH⟩ := hev₁ epsilon heps
    refine ⟨K₀, H₀, ?_, ?_⟩
    · rw [← hcomp_thresh]
      exact hH₀
    · intro K H hK hH
      obtain ⟨hK0, hnum⟩ := hKH K H hK hH
      exact ⟨hK0, fun hU => htrans_num epsilon K H (hnum (hth_u12 ▸ hU))⟩
  have hlosses₂ : ∀ (epsilon K : ℝ) (H : RateThreshold m),
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData epsilon K H →
        NumericalSourceLossBounds D.family eval₀ U₂ L₂ epsilon K H :=
    fun epsilon K H h => htrans_num epsilon K H (hlosses₁ epsilon K H h)
  let unif : StartRestrictedUniformBounds D eval₀ B.toUniformPacketBounds :=
    ⟨U₂, hconst, hth, hjp, hfp, hsc, hsp, hcounts, hterms, htrunc₂⟩
  let bounds₂ : DifferentiatedPacketBounds D.family eval₀ :=
    ⟨U₂, L₂, hev₂, hbg_tr₂, hbg_ltr₂, hdiff_bg₂⟩
  let diff : StartRestrictedDifferentiatedBounds B unif :=
    ⟨bounds₂, rfl, hlosses₂, hjw₂, hjr₂, hbg_trunc₂⟩
  exact ⟨⟨D, eval₀, agree, unif, diff, growth⟩, rfl, HEq.rfl⟩

/-- A full start restriction can use any supplied controlled restriction
with the same member tests, retaining an evaluation with the same data.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–127. -/
theorem passiveProfile_startRestriction_replaceControlled
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (cut anchor : ι → ℝ)
    (Q : PacketFamilyStartRestriction A E B cut anchor)
    (D : ControlledPacketStartRestriction A cut anchor)
    (tests : ∀ i, (Q.controlled.family.test i) = (D.family.test i)) :
    ∃ Q' : PacketFamilyStartRestriction A E B cut anchor,
      Q'.controlled = D ∧ HEq Q'.evaluation Q.evaluation := by
  rcases Q with ⟨Q_ctrl, Q_eval, Q_agree, Q_unif, Q_diff, Q_growth⟩
  have htest : Q_ctrl.family.test = D.family.test := funext tests
  have hthresh : Q_ctrl.family.threshold = D.family.threshold :=
    Q_ctrl.threshold.trans D.threshold.symm
  rcases Q_ctrl with ⟨F₁, htests₁, hcb₁, hsj₁, hth₁, hbg₁, hge₁⟩
  rcases D with ⟨F₂, htests₂, hcb₂, hsj₂, hth₂, hbg₂, hge₂⟩
  rcases Q_unif with ⟨U₁, hconst, hth_u, hjp, hfp, hsc, hsp, hcounts, hterms, htrunc₁⟩
  rcases Q_diff with
    ⟨⟨U₁', L₁, hev₁, hbg_tr₁, hbg_ltr₁, hdiff_bg₁⟩, hunif_eq, hlosses₁, hjw₁, hjr₁, hbg_trunc₁⟩
  dsimp only at hunif_eq
  subst U₁'
  cases F₁
  cases F₂
  dsimp only at htest hthresh
  subst htest
  subst hthresh
  apply (finish_replaceControlled (U₁ := U₁) (L₁ := L₁))
  case U₂ =>
    exact
      { constant := U₁.constant
        constant_positive := U₁.constant_positive
        threshold := U₁.threshold
        threshold_expressions := U₁.threshold_expressions
        coverage := U₁.coverage
        comparisons_diverge := U₁.comparisons_diverge
        raw_growth := U₁.raw_growth
        side_growth := U₁.side_growth
        background_raw_growth := U₁.background_raw_growth
        background_raw_side := U₁.background_raw_side
        background_jets := U₁.background_jets
        safe_columns := U₁.safe_columns
        transition := fun t ht =>
          let u := U₁.transition t ht
          ⟨u.truncation, u.truncation_terms, u.evaluation, u.estimate⟩
        joinPrecision := U₁.joinPrecision
        joinPrecision_positive := U₁.joinPrecision_positive
        fringePrecision := U₁.fringePrecision
        fringePrecision_positive := U₁.fringePrecision_positive
        background_join := U₁.background_join
        background_fringe := U₁.background_fringe
        sourceCount := U₁.sourceCount
        sourcePrecision := U₁.sourcePrecision
        sourcePrecision_positive := U₁.sourcePrecision_positive
        sources := U₁.sources
        source_count := U₁.source_count
        source_precision := U₁.source_precision
        source_prefactor := U₁.source_prefactor
        source_cost_lower := U₁.source_cost_lower }
  case L₂ =>
    exact
      { normalization := L₁.normalization
        joinWeight := L₁.joinWeight
        joinWeight_nonnegative := L₁.joinWeight_nonnegative
        joinReserve := L₁.joinReserve
        joinReserve_positive := L₁.joinReserve_positive
        joinReserve_lt_one := L₁.joinReserve_lt_one
        join_precision_room := fun s j hj =>
          L₁.join_precision_room
            ⟨s.member, s.sign, s.band, s.atom, s.requested,
              s.word, s.word_requested, s.direction, s.index⟩ j hj }
  case agree => exact Q_agree
  case hconst => exact hconst
  case hth => exact hth_u
  case hjp => exact hjp
  case hfp => exact hfp
  case hsc => exact hsc
  case hsp => exact hsp
  case hcounts => exact hcounts
  case hterms => exact hterms
  case hev₁ => exact hev₁
  case hlosses₁ => exact hlosses₁
  case hcomp_thresh => rfl
  case hth_u12 => rfl
  case htrans_num =>
    intro epsilon K H h
    exact
      { cost_large := fun s => h.cost_large
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        cutoff_raw_loss := fun s => h.cutoff_raw_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        cutoff_background_raw_loss := fun s => h.cutoff_background_raw_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        cutoff_background_loss := fun s => h.cutoff_background_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        cutoff_rule_loss := fun s => h.cutoff_rule_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        cutoff_normalization_loss := fun s => h.cutoff_normalization_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        cutoff_scale_loss := fun s => h.cutoff_scale_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        join_normalization_loss := fun s => h.join_normalization_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        later_join_normalization_loss := fun s => h.later_join_normalization_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩
        join_factor_loss := fun s => h.join_factor_loss
          ⟨s.member, s.sign, s.band, s.atom, s.requested,
            s.word, s.word_requested, s.direction, s.index⟩ }
  case hbg_tr₂ =>
    intro l sign j t ht matchAt
    let u := hbg_tr₁ l sign j t ht matchAt
    exact ⟨u.truncation, u.cutoff_positive, u.truncation_terms,
      u.evaluation, u.estimate, u.zero_child⟩
  case hbg_ltr₂ =>
    intro l sign j α t ht hα hreq
    let u := hbg_ltr₁ l sign j α t ht hα hreq
    exact ⟨u.truncation, u.truncation_terms, u.evaluation, u.estimate⟩
  case hbg_trunc₂ => exact hbg_trunc₁
  case htrunc₂ => exact htrunc₁
  case hdiff_bg₂ => exact hdiff_bg₁
  case hjw₂ => exact hjw₁
  case hjr₂ => exact hjr₁
  case growth =>
    intro L K hLK
    obtain ⟨H, hH, hg⟩ := Q_growth L K hLK
    exact ⟨H, hH, ⟨hg.raw_growth, hg.side_growth,
      hg.background_raw_growth, hg.background_raw_side⟩⟩

end Hilbert16.OrdinaryPacketPackages
