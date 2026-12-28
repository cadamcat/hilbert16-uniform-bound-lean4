import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ProductBounds
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Multiplication of source remainder controls on the actual input family

Source: 04-calculus.tex:291–309.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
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

/-- Multiplication preserves uniform remainder control at every original source occurrence. -/
theorem frameSourceRemainderControl_mul
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (Cinput : Fin s → ℝ)
    (hG : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))
    (hside : 4 * (frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (f g : PacketPolynomial s)
    (Cf : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold f)
    (Cg : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold g)
    (base : RateThreshold m)
    (payCtx : ∀ i u, base.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u)
    (payF : m = 1 → PaidByNumericalTail T base Cf.threshold)
    (payG : m = 1 → PaidByNumericalTail T base Cg.threshold) :
    ∃ W : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands
      Bctx.threshold (.mul f g), m = 1 → PaidByNumericalTail T base W.threshold := by
  obtain ⟨Hn, Dn, hDn, hEn, onlyTerminal, hn⟩ :=
    frameSourceNonterminalProduct_bound A p R X O hsrc hXO T context source bands Bctx Cinput hG hside f g Cf Cg
  obtain ⟨Ht, Dt, hDt, hEt, payTerm, ht⟩ :=
    frameSourceTerminalProduct_bound A p R X O hsrc hXO T context source bands Bctx f g Cf Cg
  let H : RateThreshold m := ⟨Hn.comparisons ++ Ht.comparisons⟩
  let D : ℝ := Dn + Dt
  refine ⟨{
    threshold := H
    constant := D
    constant_nonnegative := ?_
    expressions := ?_
    nonterminal := ?_
    terminal := ?_ }, ?_⟩
  · exact add_nonneg hDn hDt
  · intro e he
    change e ∈ Hn.comparisons ++ Ht.comparisons at he
    rcases List.mem_append.mp he with he | he
    · exact hEn e he
    · exact hEt e he
  · intro t ht' hj α M hmul i word hw z hz parentD hzNext hbase hready
    have hreadyN : Hn.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_left _ he)
    have hbound := hn t ht' hj α M hmul i word hw z hz parentD hzNext hbase hreadyN
    calc
      ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht' hj
          (.mul f g) α M hmul word z‖ ≤
          Dn * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := hbound
      _ ≤ D * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [D]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDt)
          (le_of_lt (Real.exp_pos _))
  · intro t ht' hlast α M hmul i word hw z hz parentD hbase hready
    have hreadyT : Ht.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_right _ he)
    have hbound := ht t ht' hlast α M hmul i word hw z hz parentD hbase hreadyT
    calc
      ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht' hlast
          (.mul f g) α M hmul word z‖ ≤
          Dt * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := hbound
      _ ≤ D * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [D]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDn)
          (le_of_lt (Real.exp_pos _))

  · intro oneBand
    have noExtra : CommonFar T Hn := by
      intro d hd
      rw [onlyTerminal oneBand] at hd
      simp at hd
    exact (PaidByNumericalTail.of_commonFar noExtra).append
      (payTerm base (payF oneBand) (payG oneBand) payCtx)

end Hilbert16.FramePolynomial
