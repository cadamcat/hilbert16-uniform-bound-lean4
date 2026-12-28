import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinSideWeight
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.InitialUses
/-! # The reserve for final transitions and their Cauchy losses -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem finalJetReserve_order_bound (d q nw : ℕ) :
    (nw : ℝ) + q * ((d : ℝ) + 1) ≤
      ((d : ℝ) + 2) * (1 + q) * (1 + nw) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hnw : (0 : ℝ) ≤ nw := Nat.cast_nonneg _
  let B : ℝ := 1 + nw
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnwB : (nw : ℝ) ≤ B := by
    dsimp [B]
    linarith
  have hdim : (d : ℝ) + 1 ≤ ((d : ℝ) + 2) * B := by
    dsimp [B]
    nlinarith [mul_nonneg hd hnw]
  have hfirst : (nw : ℝ) ≤ ((d : ℝ) + 2) * B :=
    hnwB.trans (le_mul_of_one_le_left hB (by linarith))
  have hsecond := mul_le_mul_of_nonneg_left hdim hq
  calc
    (nw : ℝ) + q * ((d : ℝ) + 1) ≤
        ((d : ℝ) + 2) * B + q * (((d : ℝ) + 2) * B) :=
      add_le_add hfirst hsecond
    _ = ((d : ℝ) + 2) * (1 + q) * (1 + nw) := by
      dsimp [B]
      ring

private theorem finalJetReserve_numerical (d q nw : ℕ) (mass inv side : ℝ)
    (hmass : 0 ≤ mass) (hinv : 0 ≤ inv)
    (hside : (4 * ((d : ℝ) + 2) * (1 + q)) *
      (4 * (1 + nw) * (1 + mass) * (1 + inv)) ≤ side) :
    16 * ((nw : ℝ) + q * ((d : ℝ) + 1)) * mass ≤ side := by
  have hord := finalJetReserve_order_bound d q nw
  have hpay : mass ≤ (1 + mass) * (1 + inv) := by
    nlinarith [mul_nonneg hmass hinv]
  have hbase : 0 ≤ 16 * ((d : ℝ) + 2) * (1 + q) * (1 + nw) := by
    positivity
  calc
    16 * ((nw : ℝ) + q * ((d : ℝ) + 1)) * mass ≤
        16 * (((d : ℝ) + 2) * (1 + q) * (1 + nw)) * mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hord (by norm_num)) hmass
    _ = (16 * ((d : ℝ) + 2) * (1 + q) * (1 + nw)) * mass := by ring
    _ ≤ (16 * ((d : ℝ) + 2) * (1 + q) * (1 + nw)) *
        ((1 + mass) * (1 + inv)) := mul_le_mul_of_nonneg_left hpay hbase
    _ = (4 * ((d : ℝ) + 2) * (1 + q)) *
        (4 * (1 + nw) * (1 + mass) * (1 + inv)) := by ring
    _ ≤ side := hside

private theorem finalJetReserve_side (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {t : TransitionRequest m}
    (ht : t ∈ (X.plan array R').working.transitions) :
    (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength (X.plan array R').working : ℝ))) *
      X.finalDegreeWeight t ≤ (X.plan array R').working.minimumSideWeight := by
  classical
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have htW : t ∈ W.transitions := ht
  have hfold : X.finalDegreeWeight t ≤
      W.transitions.foldr (fun u s => max (X.finalDegreeWeight u) s) 0 := by
    have hlist : ∀ (l : List (TransitionRequest m)), t ∈ l →
        X.finalDegreeWeight t ≤ l.foldr (fun u s => max (X.finalDegreeWeight u) s) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons u l ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | h
          · exact le_max_left _ _
          · exact (ih h).trans (le_max_right _ _)
    exact hlist W.transitions htW
  have hfactor : 0 ≤ 4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ)) := by
    positivity
  have hfinal :
      (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ))) *
        X.finalDegreeWeight t ≤ X.finalDegreeSideWeight W :=
    mul_le_mul_of_nonneg_left hfold hfactor
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hside :
      (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ))) *
        X.finalDegreeWeight t ≤ X.sideWeight W := by
    unfold MixedWeightedChart.sideWeight
    refine hfinal.trans (le_add_of_nonneg_left ?_)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [maxTransitionBudget_nonneg W])
        (by positivity)) (by linarith [maxPrefixMass_nonneg W])) (by positivity))
        (by linarith [X.extraWeight_nonneg]))
      (X.binDegreeSideWeight_nonneg W)
  exact hside.trans (X.plan_sideWeight array R')

/- Proof sketch. Copy the two private arithmetic lemmas in LaterTransition/JetReserve,
using np=0. Unfold finalDegreeWeight in final_jet_sideWeight with the actual nonnegative-charge
and final-band guards. Its Nw is exactly matchDegree + transitionDegree + 1. The same
nonnegative mass and inverse-current-exponent sums pay the combined value and jet loss.
Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134,1138–1225`. -/
/-- The final-band reserve pays its explicit value degree and fixed-order Cauchy exponent.
Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134,1138–1225`. -/
theorem MixedWeightedChart.final_transition_jet_reserve (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {t : TransitionRequest m}
    (ht : t ∈ (X.plan array R').working.transitions) (hν : 0 ≤ X.charge t.prefixValues)
    (hb : X.binLimit ≤ t.band.val) :
    let P := X.basePres (X.charge t.prefixValues) hν
    let Nw := P.matchDegree t.band.val t.band.isLt.le t.prefixValues +
      P.transitionDegree t.band.val t.band.isLt t.prefixValues (max 0 t.budget + 1) + 1
    16 * ((Nw : ℝ) + (maxDerivativeLength (X.plan array R').working : ℝ) * ((m : ℝ) + 1)) *
      (∑ s, ∑ l, |P.exponent s l|) ≤ (X.plan array R').working.minimumSideWeight := by
  classical
  have hmass : 0 ≤ ∑ s, ∑ l, |(X.basePres _ hν).exponent s l| :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hinv : 0 ≤ ∑ s, if (X.basePres _ hν).Current t.band.val s then
      |(X.basePres _ hν).exponent s t.band|⁻¹ else 0 :=
    Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  have hreserve := finalJetReserve_side X array R' ht
  unfold MixedWeightedChart.finalDegreeWeight at hreserve
  rw [dif_pos ⟨hν, hb⟩] at hreserve
  simp only [] at hreserve
  exact finalJetReserve_numerical m (maxDerivativeLength (X.plan array R').working)
    ((X.basePres _ hν).matchDegree t.band.val t.band.isLt.le t.prefixValues +
      (X.basePres _ hν).transitionDegree t.band.val t.band.isLt t.prefixValues
        (max 0 t.budget + 1) + 1)
    (∑ s, ∑ l, |(X.basePres _ hν).exponent s l|)
    (∑ s, if (X.basePres _ hν).Current t.band.val s then
      |(X.basePres _ hν).exponent s t.band|⁻¹ else 0)
    _ hmass hinv hreserve

end Hilbert16.MixedLayers
