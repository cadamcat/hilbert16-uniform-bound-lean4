import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalChildJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Weighted ordinary terminal child sums and their sublist jets -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A terminal atlas sum is smooth on the current room and the paid ordinary
room, independently of the choice of the current representatives. -/
theorem terminalAtlasChildSeries_smooth
    (C : PacketCore Tag F n b) {sign : Bool} {j : Fin m} (hm : j.val + 1 = m)
    (s : CurrentRoom C sign j) (Q : PacketRequest m n k b)
    (l : Fin m) (α : Space j.val) (children : Finset ℝ)
    (hdom : ∀ a ∈ children, Q.ordinary.larger ⊆
      ((C.backgroundAtlas l).coefficient sign (castLeaf (PacketLabel.child j α a) hm)).domain) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => TaylorSeries.value (terminalChildValuation C sign hm y)
      (s.scaleValue j y) (atlasChildSeries l α children))
      (s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  have heq : (fun y => TaylorSeries.value (terminalChildValuation C sign hm y)
      (s.scaleValue j y) (atlasChildSeries l α children)) =
      fun y => (children.toList.map fun a => TaylorSeries.weight (s.scaleValue j y) a *
        (terminalChildValuation C sign hm y).factor (l, Fin.snoc α a)).sum := by
    funext y
    simp [TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def,
      factorTerm_value_local]
  rw [heq]
  apply list_sum_contDiffOn_local
  intro a ha
  apply ((scaledExponential_smooth s (-(a : ℂ)) j).mono inter_subset_left).mul
  exact (ordinaryCoefficient_pullback_smooth
    ((C.backgroundAtlas l).coefficient sign (castLeaf (PacketLabel.child j α a) hm)) Q
      (hdom a (Finset.mem_toList.mp ha))).mono inter_subset_right

/-- Uniform ordinary coefficient bounds retain the atlas exponent lower bound;
only the stated loss from differentiating the weight is spent. -/
theorem terminalAtlasChildSeries_subJetBound
    (C : PacketCore Tag F n b) {sign : Bool} {j : Fin m} (hm : j.val + 1 = m)
    (s : CurrentRoom C sign j) (Q : PacketRequest m n k b)
    (l : Fin m) (α : Space j.val) (children : Finset ℝ)
    (hdom : ∀ a ∈ children, Q.ordinary.larger ⊆
      ((C.backgroundAtlas l).coefficient sign (castLeaf (PacketLabel.child j α a) hm)).domain)
    {x : ComplexSpace (n + k)} (hxs : x ∈ s.domain)
    (hxO : ordinaryProjection x ∈ Q.ordinary.larger)
    {word : List (ComplexDerivativeSlot (n + k))} {Dw Dc eta lower u : ℝ}
    (hDw : 0 ≤ Dw) (hDc : 0 ≤ Dc) (hu : 0 ≤ u)
    (hlower : ∀ a ∈ children, lower ≤ a)
    (hweight : ∀ a ∈ children, SubJetBound
      (fun y => TaylorSeries.weight (s.scaleValue j y) a) x word
        (Dw * Real.exp (-(a - eta) * u)))
    (hcoeff : ∀ a ∈ children, SubJetBound
      (fun y => (terminalChildValuation C sign hm y).factor (l, Fin.snoc α a)) x word Dc) :
    SubJetBound (fun y => TaylorSeries.value (terminalChildValuation C sign hm y)
      (s.scaleValue j y) (atlasChildSeries l α children)) x word
      ((children.card : ℝ) * (2 : ℝ) ^ word.length * Dw * Dc *
        Real.exp (-(lower - eta) * u)) := by
  let U := s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := s.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxU : x ∈ U := ⟨hxs, hxO⟩
  let W := fun a y => TaylorSeries.weight (s.scaleValue j y) a
  let G := fun a y => (terminalChildValuation C sign hm y).factor (l, Fin.snoc α a)
  have hW : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (W a) U := fun a =>
    (scaledExponential_smooth s (-(a : ℂ)) j).mono inter_subset_left
  have hG : ∀ a ∈ children, ContDiffOn ℝ (⊤ : ℕ∞) (G a) U := fun a ha =>
    (ordinaryCoefficient_pullback_smooth
      ((C.backgroundAtlas l).coefficient sign (castLeaf (PacketLabel.child j α a) hm)) Q
        (hdom a ha)).mono inter_subset_right
  let K := (2 : ℝ) ^ word.length * Dw * Dc * Real.exp (-(lower - eta) * u)
  have hterm : ∀ a ∈ children.toList,
      SubJetBound (fun y => W a y * G a y) x word K := by
    intro a ha
    have ha' := Finset.mem_toList.mp ha
    have hh := subJetBound_mul hU (hW a) (hG a ha') hxU (hweight a ha') (hcoeff a ha')
    refine hh.mono ?_
    calc
      _ = (2 : ℝ) ^ word.length * Dw * Dc * Real.exp (-(a - eta) * u) := by ring
      _ ≤ K := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [hlower a ha']
  have hsum := subJetBound_list_sum_const (K := K) hU
    (fun a ha => (hW a).mul (hG a (Finset.mem_toList.mp ha))) hxU (by dsimp [K]; positivity) hterm
  have heq : (fun y => TaylorSeries.value (terminalChildValuation C sign hm y)
      (s.scaleValue j y) (atlasChildSeries l α children)) =
      fun y => (children.toList.map fun a => W a y * G a y).sum := by
    funext y
    simp [TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def,
      factorTerm_value_local, W, G]
  rw [heq]
  refine hsum.mono (le_of_eq ?_)
  simp only [Finset.length_toList, K]
  ring

end Hilbert16.ExponentialMonomial
