import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Recursive child growth on the owning fringe

Source: 04-calculus.tex:280–309; 03-separation.tex:142–155.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

variable (Cinput : Fin s → ℝ)
  (hG : ∀ e, PacketLabelGrowth
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))

local notation "Cin" => ∑ e : Fin s, |Cinput e|
local notation "ChildK" => frameSourceChildGrowth A p R Cin
local notation "Child" => frameSourceChildEvaluation A p R X O hsrc hXO T context source bands

include hG in
/-- A sufficient side weight bounds every recursive child by half its positive source margin. -/
theorem frameSourceChildren_fringe_growth
    (Bctx : UniformPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
          t.sign t.band α M).terms)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        logPlusNorm ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet word z) ≤
          (polySourceMargin A p R / 2) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re +
          ChildK := by
  obtain ⟨Hown, hownExpr, hown⟩ := frameSourceChildren_own_growth A p R X O hsrc hXO T context source bands Cinput hG
  have hMargin := polySourceMargin_spec A p R
  have hChild := frameSourceChildGrowth_spec A p R Cin
  let c := ChildK
  let eta := polySourceMargin A p R / 2
  have hDemand : 2 * (c + 1) / eta ≤ (X.frameOverlay O).minimumSideWeight := by
    calc
      2 * (c + 1) / eta = 4 * (c + 1) / polySourceMargin A p R := by
        dsimp [eta]
        field_simp [ne_of_gt hMargin.1]
        <;> ring
      _ ≤ (X.frameOverlay O).minimumSideWeight := hside
  obtain ⟨Hphase, hphaseExpr, hphase⟩ :=
    next_phase_growth_at_margin Bctx c hChild.1 eta
      (by dsimp [eta]; exact div_pos hMargin.1 (by norm_num)) hDemand
  let H : RateThreshold m := ⟨Hown.comparisons ++ Hphase.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hownExpr e he
    · exact hphaseExpr e he
  · intro t ht hj q α M hq a ha i word hw z hz nextD hB hH
    have hownReady : Hown.Ready (T.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inl he))
    have hphaseReady : Hphase.Ready (T.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inr he))
    have hownBound := hown t ht hj q α M hq a ha i word hw z hz nextD ⟨hB.1, hownReady⟩
    have hphaseBound := hphase i t.sign t.band hj z (by
      change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).fringe
      rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
      exact hz) hB.2 hphaseReady
      ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet word z)
      hownBound
    change logPlusNorm ((Child i t ht hj q α M hq a ha).jet word z) ≤
      eta * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re + c
      at hphaseBound
    exact hphaseBound

end Hilbert16.FramePolynomial
