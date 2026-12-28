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
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.Pending.SourcePairAllowance
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourcePairMargins
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Paired actual source-child growth on the owning fringe

Source: 04-calculus.tex:46–49,280–309; 03-separation.tex:142–155.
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

local notation "ChildK" => frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|)

include hG in
/-- Both actual child growth coefficients fit strictly inside the common source margin. -/
theorem frameSourceChildPair_fringe_growth
    (Bctx : UniformPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (hf : (f, α, Mf) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (hg : (g, β, Mg) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
          t.sign t.band β Mg).terms)
        (i : ι) (u v : List (ComplexDerivativeSlot (n + k))),
        u ∈ R.derivatives → v ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        logPlusNorm
          ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet u z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet v z) ≤
          polySourcePairAllowance (ChildK)
              (polySourceMargin A p R) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re +
            2 * ChildK := by
  let G := ChildK
  let δ := polySourceMargin A p R
  let η := polySourcePairAllowance G δ
  have hGnonneg : 0 ≤ G := (frameSourceChildGrowth_spec A p R _).1
  have hδ : 0 < δ := (polySourceMargin_spec A p R).1
  have hallow := polySourcePairAllowance_spec G δ hGnonneg hδ
  have hsideMargin : 2 * (2 * G + 1) / η ≤ (X.frameOverlay O).minimumSideWeight :=
    hallow.2.2.trans_le hside
  obtain ⟨Hown, hOwnExpr, hown⟩ :=
    frameSourceChildren_own_growth A p R X O hsrc hXO T context source bands Cinput hG
  obtain ⟨Hm, hMarginExpr, hmargin⟩ :=
    next_phase_growth_at_margin Bctx (2 * G) (by positivity) η hallow.1 hsideMargin
  let H : RateThreshold m := ⟨Hown.comparisons ++ Hm.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hOwnExpr e he
    · exact hMarginExpr e he
  · intro t ht hj f α Mf hf a ha g β Mg hg c hc i u v hu hv z hz nextD hb hr
    have hrOwn : Hown.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hrMargin : Hm.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have hfBound := hown t ht hj f α Mf hf a ha i u hu z hz nextD ⟨hb.1,hrOwn⟩
    have hgBound := hown t ht hj g β Mg hg c hc i v hv z hz nextD ⟨hb.1,hrOwn⟩
    have hproduct : logPlusNorm
        ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
          t ht hj f α Mf hf a ha).jet u z *
        (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
          t ht hj g β Mg hg c hc).jet v z) ≤
        (2 * G) * (((T.test i).geometry.determination t.sign
          ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
        (2 * G) * (T.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩ := by
      calc
        _ ≤ logPlusNorm ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
              t ht hj f α Mf hf a ha).jet u z) +
            logPlusNorm ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
              t ht hj g β Mg hg c hc).jet v z) := logPlusNorm_mul_le _ _
        _ ≤ (G * (((T.test i).geometry.determination t.sign
                ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
              G * (T.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩) +
            (G * (((T.test i).geometry.determination t.sign
                ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
              G * (T.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩) :=
          add_le_add hfBound hgBound
        _ = _ := by ring
    have hafter := hmargin i t.sign t.band hj z (by
      change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).fringe
      rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
      exact hz) hb.2 hrMargin _ hproduct
    exact hafter

end Hilbert16.FramePolynomial
