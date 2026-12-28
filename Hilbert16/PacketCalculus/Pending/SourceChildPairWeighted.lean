import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildGrowthSpec
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.Pending.SourceChildPairFringeGrowth
import Hilbert16.PacketCalculus.Pending.SourcePairAllowance
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourcePairMargins
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Separation.CollarDefects
/-! # Weighted omitted pairs of actual nonterminal source children -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:299–309.
Take the pair-fringe threshold. Set delta=polySourceMargin, eta to the pair
allowance and kappa=(delta-eta)/2>0. Apply the weight small-loss estimate at
kappa to the COMBINED exponent a+c. Convert the pair's logPlusNorm bound
to norm<=exp(eta*S+2G). Multiplication gives loss eta+kappa<delta<=1,
so M+1<=a+c yields the requested exp(-M*S). Concatenate the thresholds;
keep the explicit weight prefactor for later finite aggregation. Each of
the three words is requested separately; no factor distinctness is assumed.
-/
/-- Every omitted pair with a unit exponent gap decays at the target
budget, with the actual combined weight prefactor.
Source: 04-calculus.tex:299–309. -/
theorem polySourceChildPair_weighted_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (hf : (f, α, Mf) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (hg : (g, β, Mg) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band β Mg).terms)
        (M : ℝ) (_hgap : M + 1 ≤ a + c) (i : ι)
        (u v w : List (ComplexDerivativeSlot (n + k))),
        u ∈ R.derivatives → v ∈ R.derivatives → w ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖transitionWeightJet (E_base i) t.sign t.band (a + c) u z *
            ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet v z *
              (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet w z)‖ ≤
          (transitionWeightJetFactor F t.band u (a + c) B (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (2 * polySourceChildGrowth A p R K)) *
              Real.exp (-M *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hfringe, hfringeExpressions, hfringe⟩ :=
    polySourceChildPair_fringe_growth A p hsrc A_base E_base B_base K hG hside
  let δ := polySourceMargin A.toPacketTuple p R
  have hδ_pos : 0 < δ := (polySourceMargin_spec A.toPacketTuple p R).1
  have hδ_le : δ ≤ 1 := (polySourceMargin_spec A.toPacketTuple p R).2.1
  have hgrowth_nonneg : 0 ≤ polySourceChildGrowth A p R K :=
    (polySourceChildGrowth_spec A p R K).1
  let ρ := polySourcePairAllowance (polySourceChildGrowth A p R K) δ
  have hρ := polySourcePairAllowance_spec
    (polySourceChildGrowth A p R K) δ hgrowth_nonneg hδ_pos
  let κ := (δ - ρ) / 2
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    linarith [hρ.2.1]
  obtain ⟨Bweight, hBweight, hweight⟩ :=
    transitionWeightJet_family_small_loss B_base κ hκ_pos
  let Hweight := transitionWeightLossThreshold A_base κ
  let H : RateThreshold m := ⟨Hfringe.comparisons ++ Hweight.comparisons⟩
  have hprepDerivatives : R.derivatives ⊆ Q.derivatives :=
    (((polyOrdinaryEvaluationMap
      { A.toPacketTuple with evaluationMap := A.evaluationMap } p).refines R).2.2.1).trans
      hsrc.2.2.1
  refine ⟨H, Bweight, hBweight, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp (by simpa [H] using he) with he | he
    · exact hfringeExpressions e he
    · exact transitionWeightLossThreshold_expressions A_base κ e he
  · intro t ht hj f α Mf hf a ha g β Mg hg c hc M hgap i u v w hu hv hw z hz hbaseReady hReady
    let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hReadyFringe : Hfringe.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hReadyWeight : Hweight.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, Hweight, he])
    have hS : 0 ≤ S := by
      dsimp [S]
      exact ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hpairLog := hfringe t ht hj f α Mf hf a ha g β Mg hg c hc i v w hv hw z hz
      hbaseReady hReadyFringe
    have hpairNorm := Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hpairLog
    have hweightRoom := BandRoom.fringe_subset_belowSide _ hz
    have huQ : u ∈ Q.derivatives := hprepDerivatives hu
    have hwt := hweight i t.sign t.band (a + c) u huQ z hweightRoom
      hbaseReady.1.2 hReadyWeight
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
    have hnet : -((a + c) - κ) * S + (ρ * S + 2 * polySourceChildGrowth A p R K) ≤
        2 * polySourceChildGrowth A p R K + -M * S := by
      have hscaled := mul_le_mul_of_nonneg_right hrate hS
      nlinarith
    rw [norm_mul]
    calc
      _ ≤ (transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-((a + c) - κ) * S)) *
          ‖(polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet v z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet w z‖ :=
        mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
      _ ≤ (transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-((a + c) - κ) * S)) *
          Real.exp (ρ * S + 2 * polySourceChildGrowth A p R K) :=
        mul_le_mul_of_nonneg_left hpairNorm hweightUpperNonneg
      _ = transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-((a + c) - κ) * S + (ρ * S + 2 * polySourceChildGrowth A p R K)) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (2 * polySourceChildGrowth A p R K + -M * S) := by
        apply mul_le_mul_of_nonneg_left _ hfactorNonneg
        exact Real.exp_le_exp.mpr hnet
      _ = (transitionWeightJetFactor F t.band u (a + c) Bweight
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (2 * polySourceChildGrowth A p R K)) * Real.exp (-M * S) := by
        rw [Real.exp_add, mul_assoc]

end Hilbert16.PacketCalculus.SourceAlgebra
