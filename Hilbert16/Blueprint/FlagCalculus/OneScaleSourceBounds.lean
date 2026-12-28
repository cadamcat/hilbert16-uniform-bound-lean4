import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceDecompositions
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.BackgroundSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.InitialSourceUnitJets
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Full numerical packet bounds for a one-scale affine source -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The one-scale coordinate source has full independently differentiated
bounds on every covered original family, using the finite truncations
chosen before that family. All actual sources and remainders are zero and
normalizations retain their original logarithmic representatives.
Source: 03-separation.tex:91–205 and 04-calculus.tex:46–77,95–158. -/
private def oneScaleAffineBoundsOnWindow {n k : ℕ} {F : FlagSignature 1 k}
    (C : PacketCore Unit F n (0 : Space n)) (i₀ : Fin n)
    (coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Unit F n 0 0)
    {R : PacketRequest 1 n k (0 : Space n)} (P : InitialSourcePlan C R)
    {ι : Type} (A : ControlledPacketTests F 0 P.working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (H : RateThreshold 1)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (cover : ∀ i z, (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) :
    DifferentiatedPacketBounds A E := by
  let safe : ∀ i u, SafeColumn (E i) H 1 u := fun i u =>
    safeColumn_of_unit_jets (E i) H 1 u zero_le_one (cover i)
      (fun sign j α word _ _ hz hd =>
        initialSourceRawUnitJets P i₀ actual (E i) sign j α word hz hd)
      (fun sign j α l _ word _ _ _ hd =>
        initialSourceBackgroundUnitJets P zero (E i) sign j α l word hd)
  let B : UniformPacketBounds A E :=
    { constant := 1
      constant_positive := zero_lt_one
      threshold := H
      threshold_expressions := hH
      comparisons_diverge := by
        intro i e he
        obtain ⟨t, ht, eq⟩ := hH e he
        rw [eq]
        exact A.comparisons_diverge i t ht
      coverage := cover
      raw_growth := by
        intro i sign j α word hw z hz
        have h := (safe i z.re).growth sign j α word hw z hz.1.1 rfl hz.1.2 hz.2
        exact h.trans (le_add_of_nonneg_right
          (mul_nonneg zero_le_one ((A.test i).path.enteringExceptional_nonnegative j)))
      side_growth := by
        intro i sign j α word hw z hz hd
        exact (safe i z.re).growth sign j α word hw z
          (BandRoom.fringe_subset_belowSide _ hz.1) rfl hz.2 hd
      background_raw_growth := by
        intro i sign j α l hlabel word hw z hz hready hd
        have h := (safe i z.re).background_growth sign j α l hlabel word hw z hz rfl hready hd
        exact h.trans (le_add_of_nonneg_right
          (mul_nonneg zero_le_one ((A.test i).path.enteringExceptional_nonnegative j)))
      background_raw_side := by
        intro i sign j α l hlabel word hw z hz hready hd
        exact (safe i z.re).background_growth sign j α l hlabel word hw z
          (BandRoom.fringe_subset_belowSide _ hz) rfl hready hd
      background_jets := ⟨0, fun i sign j l word _ z hz _ =>
        (norm_eq_zero.mpr (zeroBackgroundAtlas_background_jet zero (E i) sign j l word
          (BandRoom.belowSide_subset_domain _ hz))).le⟩
      safe_columns := by
        intro i a hstart hready
        exact ⟨a, ⟨le_rfl, le_add_of_nonneg_right P.working.safeIntervalLength_positive.le⟩, safe i a⟩
      transition := fun t ht => affineSourceTransition C i₀ coverage actual P A E t ht H cover 1 zero_le_one
      joinPrecision := 1
      joinPrecision_positive := zero_lt_one
      fringePrecision := 1
      fringePrecision_positive := zero_lt_one
      background_join := by
        intro i sign j h
        have hj := j.isLt
        omega
      background_fringe := by
        intro i sign j h
        have hj := j.isLt
        omega
      sourceCount := 0
      sourcePrecision := 1
      sourcePrecision_positive := zero_lt_one
      sources := fun i sign j a ha word hw direction =>
        affineSourceDecomposition P i₀ actual zero (E i) sign j a ha word direction H (cover i)
      source_count := by intros; exact le_rfl
      source_precision := by intro i sign j a ha word hw direction q; exact Fin.elim0 q
      source_prefactor := by intro i sign j a ha word hw direction q; exact Fin.elim0 q
      source_cost_lower := by intro i sign j a ha word hw direction q; exact Fin.elim0 q }
  let D : FixedSourceLossData A E B :=
    { normalization := by
        intro i sign r hr
        simpa only [neg_neg] using Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation (E i)
          sign r.band (fun l => -r.exponent l)
      joinWeight := 0
      joinWeight_nonnegative := le_rfl
      joinReserve := 1 / 2
      joinReserve_positive := by norm_num
      joinReserve_lt_one := by norm_num
      join_precision_room := by intro s; exact Fin.elim0 s.index }
  exact
    { toUniformPacketBounds := B
      fixedSourceLossData := D
      sourceLossEvent := by
        intro epsilon hε
        refine ⟨0, H, hH, ?_⟩
        · intro K Hcut hK hH
          refine ⟨hK, ?_⟩
          intro hbaseline
          exact
            { cost_large := by intro s; exact Fin.elim0 s.index
              cutoff_raw_loss := by intro s; exact Fin.elim0 s.index
              cutoff_background_raw_loss := by intro s; exact Fin.elim0 s.index
              cutoff_background_loss := by intro s; exact Fin.elim0 s.index
              cutoff_rule_loss := by intro s; exact Fin.elim0 s.index
              cutoff_normalization_loss := by intro s; exact Fin.elim0 s.index
              cutoff_scale_loss := by intro s; exact Fin.elim0 s.index
              join_normalization_loss := by intro s; exact Fin.elim0 s.index
              later_join_normalization_loss := by intro s; exact Fin.elim0 s.index
              join_factor_loss := by intro s; exact Fin.elim0 s.index }
      background_transition := fun l sign j t ht matchAt =>
        zeroBackgroundSourceTransition P zero A E l sign j t ht matchAt H 1 zero_le_one
      background_label_transition := fun _ _ _ α _ _ hα _ =>
        absurd (Space.eq_zero_of_single_band α) hα
      differentiated_background_join := by
        intro i sign j h
        have hj := j.isLt
        omega }

/-- The selected initial anchor family carries a single coverage
threshold for all members. Use it for the affine packet bounds.
Source: 03-separation.tex:91–147,1335–1354,1380–1392 and 04-calculus.tex:46–77,95–158. -/
def oneScaleAffineSourceBounds {n k : ℕ} {F : FlagSignature 1 k}
    (C : PacketCore Unit F n (0 : Space n)) (i₀ : Fin n)
    (coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Unit F n 0 0)
    {R : PacketRequest 1 n k (0 : Space n)} (P : InitialSourcePlan C R)
    {targets : PacketTargets C P.working} {expressions : List (RateExpression 1)}
    (I : IndependentAnchorTests targets expressions) :
    DifferentiatedPacketBounds I.family I.evaluation :=
  oneScaleAffineBoundsOnWindow C i₀ coverage actual zero P I.family I.evaluation
    I.coverage.choose I.coverage.choose_spec.1 I.coverage.choose_spec.2

/-- Pointwise representatives are evaluated with no further comparisons.
Their individual coverage thresholds therefore give a common one for
all members of the selected family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
def oneScaleAffinePointwiseBounds {n k : ℕ} {F : FlagSignature 1 k}
    (C : PacketCore Unit F n (0 : Space n)) (i₀ : Fin n)
    (coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Unit F n 0 0)
    {R : PacketRequest 1 n k (0 : Space n)} (P : InitialSourcePlan C R)
    {ι : Type} (A : ControlledPacketTests F 0 P.working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (empty : ∀ i, (E i).coverageThreshold = ⟨[]⟩) :
    DifferentiatedPacketBounds A E :=
  oneScaleAffineBoundsOnWindow C i₀ coverage actual zero P A E
    ⟨[]⟩ (fun _ he => by cases he)
    (fun i _ hw => (E i).coverAtOfWindow (by rw [empty i]; exact hw))

#print axioms oneScaleAffineSourceBounds

/-- On any covered family of an initial source plan, every request refined
by the plan's working request has label growth at the constant one: its raw
and background jets lie in the unit ball.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–127. -/
theorem initialSourcePlanLabelGrowth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n (0 : Space n)) (i₀ : Fin n)
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n 0 0)
    {R : PacketRequest m n k (0 : Space n)} (P : InitialSourcePlan C R) {ι : Type}
    (A : ControlledPacketTests F (0 : Space n) P.working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (L : PacketRequest m n k (0 : Space n))
    (hL : L.Refines P.working)
    (covered : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).InWindow H z.re →
        (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) :
    PacketLabelGrowth A E L 1 := by
  obtain ⟨H, hH, cover⟩ := covered
  refine PacketLabelGrowth.of_unit_jets E L zero_le_one hL H hH cover ?_ ?_
  · intro i sign j α word _ z hz hd
    exact initialSourceRawUnitJets P i₀ actual (E i) sign j α word hz hd
  · intro i sign j α l _ word _ _ _ hd
    exact initialSourceBackgroundUnitJets P zero (E i) sign j α l word hd

/-- The coordinate source has request-level label growth at the constant one
on every controlled anchor family of every initial source plan: its requested
raw and background jets lie in the unit ball.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–127. -/
theorem initialSourceUniformLabelGrowth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n (0 : Space n)) (i₀ : Fin n)
    (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n 0 0)
    (plans : ∀ R : PacketRequest m n k (0 : Space n), InitialSourcePlan C R) :
    UniformAnchorLabelGrowth C (fun R => (plans R).toPlannedPacketRequest) (fun _ => 1) := by
  intro R T I L hL
  exact initialSourcePlanLabelGrowth C i₀ actual zero (plans R) I.family I.evaluation L
    (hL.refines.trans (plans R).refines) I.coverage

end Hilbert16.Blueprint
