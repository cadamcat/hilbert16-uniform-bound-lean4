import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyScopedGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildGrowthSpec
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Uniform own-band growth of all recursive source children -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
Apply polyInputSublistGrowth at L=R and PacketRequest.GrowthExtension.refl R.
Add the common logarithm threshold 720*A_base.commonBound+1 so the child's
own phase is at least one (one_le_belowSide_scale). Apply
polySubBandScopedEval_growth at c=1, the actual polySourceChildLabels and
R.derivatives, using source_child_prefixes on the SAME parent preparation.
Promote its coefficient with polySourceChildGrowth_spec; both the phase and
entering exceptional constant are nonnegative. Concatenate comparisons and
retain their original expression provenance.
-/
/-- Every recursive source child has the common finite child-growth
coefficient on its actual next-band room.
Source: 04-calculus.tex:280–309. -/
theorem polySourceChildren_own_growth
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
          t.sign t.band α M).terms)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        (A_base.test i).InWindow H z.re →
        PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z →
        logPlusNorm ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet word z) ≤
          polySourceChildGrowth A p R K *
            (((A_base.test i).geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale
              ⟨t.band.val + 1, hj⟩ z).re +
          polySourceChildGrowth A p R K *
            (A_base.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩ := by
  classical
  obtain ⟨H_in, hH_in, h_in⟩ :=
    polyInputSublistGrowth A p hsrc A_base E_base R K
      (PacketRequest.GrowthExtension.refl R) hG
  let H_one := polyScaleOneThreshold A_base
  let H : RateThreshold m := ⟨H_in.comparisons ++ H_one.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    change e ∈ H_in.comparisons ++ H_one.comparisons at he
    rcases List.mem_append.mp he with he | he
    · exact hH_in e he
    · exact polyScaleOneThreshold_expressions A_base e (by simpa [H_one] using he)
  · intro t ht hj q α M hq a ha i word hw z hz hr reads
    let j : Fin m := ⟨t.band.val + 1, hj⟩
    let childPrefix : Space j.val := Fin.snoc α a
    have hr_in : H_in.Ready (A_base.test i).path z.re := by
      intro e he
      exact hr.2 e (List.mem_append_left _ he)
    have hr_one : H_one.Ready (A_base.test i).path z.re := by
      intro e he
      exact hr.2 e (List.mem_append_right _ he)
    have hchildLabel :
        (t.sign, ⟨j.castSucc, childPrefix⟩) ∈
          polySourceChildLabels A.toPacketTuple q t.sign t.band α M := by
      unfold polySourceChildLabels
      apply Finset.mem_image.mpr
      refine ⟨a, ha, ?_⟩
      simp [PacketLabel.child, j, childPrefix]
    have hprefix := source_child_prefixes_on_fringe A.toPacketTuple p R t ht hj q α M hq a ha
    have nextBelow : z ∈ ((A_base.test i).geometry.room t.sign j).belowSide :=
      (fringe_subset_next_belowSide (A_base.test i).geometry hj hz).1
    have hlow : 1 ≤
        (((A_base.test i).geometry.determination t.sign j).scale j z).re := by
      exact polyScaleOneThreshold_one_le A_base i nextBelow (by simpa [H_one] using hr_one)
    have henter : 0 ≤ (A_base.test i).path.enteringExceptional j :=
      (A_base.test i).path.enteringExceptional_nonnegative j
    have hInput (e : Fin s) (_ : q.UsesInput e) (β : Space j.val)
        (used : PolyFringeOperandRequested A.toPacketTuple p R t hj β)
        (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
        logPlusNorm ((polyFringeInputEvaluation A.toPacketTuple A.evaluationMap p R Q hsrc
          (E_base i) t hj e β used).jet u z) ≤
          polyInputGrowth A p R K *
              (((A_base.test i).geometry.determination t.sign j).scale j z).re +
            polyInputGrowth A p R K * (A_base.test i).path.enteringExceptional j :=
      (h_in i e t.sign j β word hw u hu z ⟨hr.1, hr_in⟩
        (Or.inr ⟨_, used, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩)).1 nextBelow
    have hscoped := polySubFringeScopedEval_growth A.toPacketTuple A.evaluationMap p
      hsrc (E_base i) (polyInputGrowth A p R K)
      ((A_base.test i).path.enteringExceptional j) 1 (by norm_num) henter
      t hj q childPrefix hprefix
      (polySourceChildLabels A.toPacketTuple q t.sign t.band α M) hchildLabel
      word R.derivatives hw z (polyOperandFringe_mem A.toPacketTuple A.evaluationMap p R Q
        hsrc (E_base i) t.sign t.band hz reads) hlow hInput
    have hcoeff :=
      (polySourceChildGrowth_spec A p R K).2.1 t ht q α M hq
    have hscale : 0 ≤
        (((A_base.test i).geometry.determination t.sign j).scale j z).re :=
      le_trans (by norm_num) hlow
    calc
      logPlusNorm ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet word z) ≤
          polyGrowthConst A.toPacketTuple q
            (polySourceChildLabels A.toPacketTuple q t.sign t.band α M)
            R.derivatives (polyInputGrowth A p R K) 1 *
              (((A_base.test i).geometry.determination t.sign j).scale j z).re +
            polyGrowthConst A.toPacketTuple q
              (polySourceChildLabels A.toPacketTuple q t.sign t.band α M)
              R.derivatives (polyInputGrowth A p R K) 1 *
                (A_base.test i).path.enteringExceptional j := by
        simpa [polySourceChildEvaluation, j, childPrefix] using hscoped
      _ ≤ polySourceChildGrowth A p R K *
            (((A_base.test i).geometry.determination t.sign j).scale j z).re +
          polySourceChildGrowth A p R K *
            (A_base.test i).path.enteringExceptional j := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hcoeff hscale)
          (mul_le_mul_of_nonneg_right hcoeff henter)

end Hilbert16.PacketCalculus.SourceAlgebra
