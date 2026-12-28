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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ChildPairFringe
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.Pending.SourcePairAllowance
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourcePairMargins
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Separation.CollarDefects
/-!
# Combined weights of actual omitted source-child pairs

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
/-- A unit-gap child pair decays at the target budget with its combined weight. -/
theorem frameSourceChildPair_weighted_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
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
        (M : ℝ) (_hgap : M + 1 ≤ a + c) (i : ι)
        (u v w : List (ComplexDerivativeSlot (n + k))),
        u ∈ R.derivatives → v ∈ R.derivatives → w ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖transitionWeightJet (context i) t.sign t.band (a + c) u z *
            ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet v z *
              (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet w z)‖ ≤
          (transitionWeightJetFactor F t.band u (a + c) B (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (2 * ChildK)) *
              Real.exp (-M *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hfringe, hfringeExpressions, hfringe⟩ :=
    frameSourceChildPair_fringe_growth A p R X O hsrc hXO T context source bands Cinput hG Bctx.toUniformPacketBounds hside
  let δ := polySourceMargin A p R
  have hδ_pos : 0 < δ := (polySourceMargin_spec A p R).1
  have hδ_le : δ ≤ 1 := (polySourceMargin_spec A p R).2.1
  have hgrowth_nonneg : 0 ≤ ChildK :=
    (frameSourceChildGrowth_spec A p R _).1
  let ρ := polySourcePairAllowance (ChildK) δ
  have hρ := polySourcePairAllowance_spec
    (ChildK) δ hgrowth_nonneg hδ_pos
  let κ := (δ - ρ) / 2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    linarith [hρ.2.1]
  obtain ⟨Bweight, hBweight, hweight⟩ :=
    transitionWeightJet_family_small_loss Bctx κ hκ_pos
  let Hweight := transitionWeightLossThreshold (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) κ
  let H : RateThreshold m := ⟨Hfringe.comparisons ++ Hweight.comparisons⟩
  have hRX : R.Refines X :=
    ((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  have hprepDerivatives : R.derivatives ⊆ (X.frameOverlay O).derivatives := hRX.2.2.1
  refine ⟨H, Bweight, hBweight, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp (by simpa [H] using he) with he | he
    · exact hfringeExpressions e he
    · exact transitionWeightLossThreshold_expressions (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) κ e he
  · intro t ht hj f α Mf hf a ha g β Mg hg c hc M hgap i u v w hu hv hw z hz nextD hbaseReady hReady
    let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hReadyFringe : Hfringe.Ready (T.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hReadyWeight : Hweight.Ready (T.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, Hweight, he])
    have hS : 0 ≤ S := by
      dsimp [S]
      exact ((T.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hpairLog := hfringe t ht hj f α Mf hf a ha g β Mg hg c hc i v w hv hw z hz nextD
      hbaseReady hReadyFringe
    have hpairNorm := Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hpairLog
    have hweightRoom := BandRoom.fringe_subset_belowSide _ hz
    have huQ : u ∈ (X.frameOverlay O).derivatives := hprepDerivatives hu
    have hwt := hweight i t.sign t.band (a + c) u huQ z (by
        change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).belowSide
        rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
        exact hweightRoom)
      hbaseReady.2 hReadyWeight
    have hfactorNonneg := transitionWeightJetFactor_nonneg F t.band u (a + c) Bweight
      (((m : ℝ) + 1) * Real.exp 1)
    have hweightUpperNonneg : 0 ≤
        transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-((a + c) - κ) * S) :=
      mul_nonneg hfactorNonneg (Real.exp_nonneg _)
    have hloss_le_one : κ + ρ ≤ 1 := by
      dsimp [κ]
      linarith [hρ.2.1, hδ_le]
    have hrate : M ≤ a + c - (κ + ρ) := by linarith
    have hnet : -((a + c) - κ) * S + (ρ * S + 2 * ChildK) ≤
        2 * ChildK + -M * S := by
      have hscaled := mul_le_mul_of_nonneg_right hrate hS
      nlinarith
    rw [norm_mul]
    calc
      _ ≤ (transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-((a + c) - κ) * S)) *
          ‖(frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet v z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet w z‖ :=
        mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
      _ ≤ (transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-((a + c) - κ) * S)) *
          Real.exp (ρ * S + 2 * ChildK) :=
        mul_le_mul_of_nonneg_left hpairNorm hweightUpperNonneg
      _ = transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-((a + c) - κ) * S + (ρ * S + 2 * ChildK)) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (2 * ChildK + -M * S) := by
        apply mul_le_mul_of_nonneg_left _ hfactorNonneg
        exact Real.exp_le_exp.mpr hnet
      _ = (transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (2 * ChildK)) * Real.exp (-M * S) := by
        rw [Real.exp_add, mul_assoc]


end Hilbert16.FramePolynomial
