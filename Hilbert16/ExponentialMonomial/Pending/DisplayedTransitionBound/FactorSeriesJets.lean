import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentFactorMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SelectedBackgroundChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Weighted finite factor series in a common child room -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The bound for a child series keeps its atlas support lower bound and
adds only the specified weight and coefficient losses. -/
theorem atlasChildSeries_subJetBound_of_bounds
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (s : CurrentRoom C sign j)
    {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (l : Fin m) (α : Space j.val) (children : Finset ℝ)
    (hfac : ∀ a ∈ children, (l, Fin.snoc α a) ∈ termFactors terms)
    {x : ComplexSpace (n + k)} (hxs : x ∈ s.domain) (hxS : x ∈ S.domain)
    {word : List (ComplexDerivativeSlot (n + k))} {D K etaW etaC lower u : ℝ}
    (hD : 0 ≤ D) (hu : 0 ≤ u) (hlower : ∀ a ∈ children, lower ≤ a)
    (hweight : ∀ a ∈ children,
      SubJetBound (fun y => TaylorSeries.weight (s.scaleValue j y) a) x word
        (D * Real.exp (-(a - etaW) * u)))
    (hcoeff : ∀ a ∈ children,
      SubJetBound (fun y => (S.valuation y).factor (l, Fin.snoc α a)) x word
        (Real.exp (etaC * u + K))) :
    SubJetBound (fun y => TaylorSeries.value (S.valuation y) (s.scaleValue j y)
        (atlasChildSeries l α children)) x word
      ((children.card : ℝ) * (2 : ℝ) ^ word.length * D * Real.exp K *
        Real.exp (-(lower - etaW - etaC) * u)) := by
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hxU : x ∈ U := ⟨hxs, hxS⟩
  let W := fun a y => TaylorSeries.weight (s.scaleValue j y) a
  let G := fun a y => (S.valuation y).factor (l, Fin.snoc α a)
  have hW : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (W a) U := fun a =>
    (scaledExponential_smooth s (-(a : ℂ)) j).mono inter_subset_left
  have hG : ∀ a ∈ children, ContDiffOn ℝ (⊤ : ℕ∞) (G a) U := by
    intro a ha
    have hfun : G a = fun y => S.factorValue y ⟨(l, Fin.snoc α a), hfac a ha⟩ := by
      funext y
      simp [G, TaylorRoom.valuation, hfac a ha]
    rw [hfun]
    exact (S.factorValue_smooth _).mono inter_subset_right
  let B := (2 : ℝ) ^ word.length * D * Real.exp K *
    Real.exp (-(lower - etaW - etaC) * u)
  have hterm : ∀ a ∈ children.toList,
      SubJetBound (fun y => W a y * G a y) x word B := by
    intro a ha
    have ha' := Finset.mem_toList.mp ha
    have hmul := subJetBound_mul hU (hW a) (hG a ha') hxU (hweight a ha') (hcoeff a ha')
    refine hmul.mono ?_
    have hexp : Real.exp (-(a - etaW) * u) * Real.exp (etaC * u + K) =
        Real.exp K * Real.exp (-(a - etaW - etaC) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = (2 : ℝ) ^ word.length * D *
          (Real.exp (-(a - etaW) * u) * Real.exp (etaC * u + K)) := by ring
      _ = (2 : ℝ) ^ word.length * D * Real.exp K *
          Real.exp (-(a - etaW - etaC) * u) := by rw [hexp]; ring
      _ ≤ B := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [hlower a ha']
  have hsum := subJetBound_list_sum_const (K := B) hU
    (fun a ha => (hW a).mul (hG a (Finset.mem_toList.mp ha))) hxU (by dsimp [B]; positivity) hterm
  have hfun : (fun y => TaylorSeries.value (S.valuation y) (s.scaleValue j y)
      (atlasChildSeries l α children)) =
      fun y => (children.toList.map fun a => W a y * G a y).sum := by
    funext y
    simp [TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def,
      factorTerm_value_local, W, G]
  rw [hfun]
  refine hsum.mono (le_of_eq ?_)
  simp only [Finset.length_toList, B]
  ring

end Hilbert16.ExponentialMonomial
