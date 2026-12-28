import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SubexpressionGrowth
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Growth of the actual recursive source children

Source: 04-calculus.tex:280–309; 03-separation.tex:142–155.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

open Classical in
/-- One finite coefficient covers every recursive source child's own-band growth. -/
def frameSourceChildGrowth (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (C_in : ℝ) : ℝ :=
  ∑ t ∈ R.transitions.toFinset,
    ∑ q ∈ (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
      |polyGrowthConst A q.1 (polySourceChildLabels A q.1 t.sign t.band q.2.1 q.2.2)
        R.derivatives C_in 1|

private theorem le_sum_abs_of_mem {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (a : α) (ha : a ∈ S) : f a ≤ ∑ x ∈ S, |f x| := by
  calc
    f a ≤ |f a| := le_abs_self _
    _ ≤ ∑ x ∈ S, |f x| :=
      Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) ha

/-- The finite common coefficient is nonnegative and bounds each actual source coefficient. -/
theorem frameSourceChildGrowth_spec (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ) :
    0 ≤ frameSourceChildGrowth A p R K ∧
      (∀ t : TransitionRequest m, t ∈ R.transitions →
        ∀ (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ),
          (q, α, M) ∈ polyTransitionSources A t.sign p t.band
            t.prefixValues t.budget →
          polyGrowthConst A q
            (polySourceChildLabels A q t.sign t.band α M)
            R.derivatives K 1 ≤ frameSourceChildGrowth A p R K)  := by
  classical
  refine ⟨?_, ?_⟩
  · unfold frameSourceChildGrowth
    apply Finset.sum_nonneg
    intro t ht
    apply Finset.sum_nonneg
    intro q hq
    exact abs_nonneg _
  · intro t ht q α M hq
    unfold frameSourceChildGrowth
    let childCoeff (u : TransitionRequest m)
        (v : PacketPolynomial s × Space u.band.val × ℝ) : ℝ :=
      polyGrowthConst A v.1
        (polySourceChildLabels A v.1 u.sign u.band v.2.1 v.2.2)
        R.derivatives K 1
    let sources := polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget
    change childCoeff t (q, α, M) ≤
      ∑ u ∈ R.transitions.toFinset,
        ∑ v ∈ (polyTransitionSources A u.sign p u.band
          u.prefixValues u.budget).toFinset, |childCoeff u v|
    have ht' : t ∈ R.transitions.toFinset := List.mem_toFinset.mpr ht
    have hq' : (q, α, M) ∈ sources.toFinset := List.mem_toFinset.mpr hq
    have hqsum : childCoeff t (q, α, M) ≤
        ∑ v ∈ sources.toFinset, |childCoeff t v| :=
      le_sum_abs_of_mem sources.toFinset (childCoeff t) (q, α, M) hq'
    calc
      _ ≤ ∑ v ∈ sources.toFinset, |childCoeff t v| := hqsum
      _ ≤ ∑ u ∈ R.transitions.toFinset,
            ∑ v ∈ (polyTransitionSources A u.sign p u.band
              u.prefixValues u.budget).toFinset, |childCoeff u v| := by
          apply Finset.single_le_sum (f := fun u =>
            ∑ v ∈ (polyTransitionSources A u.sign p u.band
              u.prefixValues u.budget).toFinset, |childCoeff u v|)
          · intro u hu
            apply Finset.sum_nonneg
            intro v hv
            exact abs_nonneg _
          · exact ht'

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- Evaluate a retained recursive source child on the actual original inputs
inside their common raw domains. Source: 04-calculus.tex:95–109,245–313. -/
def frameSourceChildEvaluation (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
      t.sign t.band α M).terms) :
    LiftedEvaluation ((polyRawFamily A q).raw t.sign (PacketLabel.child t.band α a))
      (frameRawFringeDomain A X O hXO T source i t.sign t.band) (T.test i).input :=
  frameSubFringeEvaluation A X O hXO T source context bands i t hj q (Fin.snoc α a)
    (frameSourceChildFringePrefixes A p R X hsrc t ht hj q α M hq a ha)

variable (Cinput : Fin s → ℝ)
  (hG : ∀ e, PacketLabelGrowth
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))

local notation "Cin" => ∑ e : Fin s, |Cinput e|
local notation "ChildK" => frameSourceChildGrowth A p R Cin
local notation "Child" => frameSourceChildEvaluation A p R X O hsrc hXO T context source bands

include hG in
/-- Every actual recursive child has the finite common coefficient on its incoming fringe.
Source: 04-calculus.tex:46–77,95–109,245–313. -/
theorem frameSourceChildren_own_growth :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
          t.sign t.band α M).terms) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow H z.re →
        logPlusNorm ((Child i t ht hj q α M hq a ha).jet word z) ≤
          ChildK * (((T.test i).geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale
            ⟨t.band.val + 1, hj⟩ z).re +
          ChildK * (T.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩ := by
  classical
  choose Hin hHin hin using hG
  let H : RateThreshold m := ⟨((List.finRange s).flatMap fun e => (Hin e).comparisons) ++
    (polyScaleOneThreshold T).comparisons⟩
  have r_in : ∀ i v e, H.Ready (T.test i).path v → (Hin e).Ready (T.test i).path v :=
    fun _ _ e hr c hc => hr c (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hc⟩))
  have r_one : ∀ i v, H.Ready (T.test i).path v →
      (polyScaleOneThreshold T).Ready (T.test i).path v :=
    fun _ _ hr c hc => hr c (List.mem_append_right _ hc)
  have hCe : ∀ e, Cinput e ≤ Cin := fun e => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e : Fin s => |Cinput e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ e))
  have hRS : R.Refines (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) :=
    (polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))
  refine ⟨H, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, _, hc⟩ := List.mem_flatMap.mp hc
      exact hHin e c hc
    · exact polyScaleOneThreshold_expressions T c hc
  · intro t ht hj q α M hq a ha i word hw z hz nextD time
    have hr := time.2
    let j : Fin m := ⟨t.band.val + 1, hj⟩
    let childPrefix : Space j.val := Fin.snoc α a
    have hchildLabel : (t.sign, ⟨j.castSucc, childPrefix⟩) ∈
        polySourceChildLabels A q t.sign t.band α M := by
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have shifted := (fringe_subset_next_belowSide (T.test i).geometry hj hz).1
    have hlow : 1 ≤ (((T.test i).geometry.determination t.sign j).scale j z).re :=
      polyScaleOneThreshold_one_le T i shifted (r_one i z.re hr)
    have hscale : 0 ≤ (((T.test i).geometry.determination t.sign j).scale j z).re :=
      zero_le_one.trans hlow
    have henter := (T.test i).path.enteringExceptional_nonnegative j
    have hInput : ∀ e, q.UsesInput e →
        ∀ β ∈ polyRawSourcePrefixes A t.sign q j.castSucc childPrefix,
        ∀ u, u.Sublist word →
        logPlusNorm (((source e i).raw t.sign ⟨j.castSucc, β⟩).jet u z) ≤
          Cin * (((T.test i).geometry.determination t.sign j).scale j z).re +
          Cin * (T.test i).path.enteringExceptional j := by
      intro e he β hβ u hu
      have below : z ∈ (((T.test i).weaken
          (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign j).belowSide := by
        rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
        exact shifted
      let use : PacketDomainUse m := ⟨t.sign, ⟨j.castSucc, β⟩, none, t.band, .fringe⟩
      have actual : use ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).domainUses :=
        source_child_fringe_use A p R t ht q α M hq a ha β hβ
      have region : z ∈ ((T.test i).weaken
          (PacketRequest.frameOverlay_refines_right hXO)).ownerRegion t.sign t.band .fringe := by
        change z ∈ (((T.test i).weaken
          (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).fringe
        rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
        exact hz
      have hg := (hin e).raw_growth i t.sign j β u
        (hRS.2.2.1 (R.derivatives_sublist word hw u hu)) z
        ⟨⟨below, time.1, r_in i z.re e hr⟩, Or.inr
          ⟨use, actual, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), region⟩⟩
      change logPlusNorm (((source e i).raw t.sign ⟨j.castSucc, β⟩).jet u z) ≤
        Cinput e * (((T.test i).geometry.determination t.sign j).scale j z).re +
        Cinput e * (T.test i).path.enteringExceptional j at hg
      exact hg.trans (add_le_add (mul_le_mul_of_nonneg_right (hCe e) hscale)
        (mul_le_mul_of_nonneg_right (hCe e) henter))
    have hcover := frameSourceChildFringePrefixes A p R X hsrc t ht hj q α M hq a ha
    have hscoped := frameSubFringeEvaluation_growth A X O hXO T source context bands
      i t hj q childPrefix hcover (polySourceChildLabels A q t.sign t.band α M) hchildLabel
      R.derivatives word hw Cin ((T.test i).path.enteringExceptional j) 1 one_pos henter
      z nextD hlow hInput
    have hcoeff := (frameSourceChildGrowth_spec A p R Cin).2 t ht q α M hq
    exact hscoped.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff hscale)
      (mul_le_mul_of_nonneg_right hcoeff henter))

#print axioms frameSourceChildren_own_growth

end Hilbert16.FramePolynomial
