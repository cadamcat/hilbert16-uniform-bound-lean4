import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagLogBound
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The scale bound for a regular promoted width

The regular limiting unit compares the width with its strict
monomial. Saturated scale order then bounds all scales from the
first participating scale onwards by the logarithmic size of the
width. Source: `05-elimination.tex:120–175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width.Regular

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {w : StageWidth I}

private theorem first_positive_coordinate {M : ℕ} {γ : Space M}
    (positive : 0 < exponentOfCoordinates M γ) :
    ∃ i : Fin M, 0 < γ i ∧ ∀ j, j < i → γ j = 0 := by
  classical
  let support := Finset.univ.filter fun i => γ i ≠ 0
  have nonempty : support.Nonempty := by
    by_contra empty
    have vanishes : γ = 0 := by
      funext i
      by_contra ne
      exact empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    rw [vanishes,exponentOfCoordinates_zero] at positive
    exact (lt_irrefl _ positive).elim
  let i := support.min' nonempty
  have inactive (j : Fin M) (hj : j < i) : γ j = 0 := by
    by_contra ne
    exact (not_le_of_gt hj) (Finset.min'_le support j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  have active := (Finset.mem_filter.mp (support.min'_mem nonempty)).2
  refine ⟨i,lt_of_le_of_ne ?_ active.symm,inactive⟩
  by_contra! h
  have below := exponentOfCoordinates_lt_of_first_difference γ (0 : Space M) i
    (fun j hj => inactive j hj) (show γ i < (0 : Space M) i from h)
  rw [exponentOfCoordinates_zero] at below
  exact (not_lt_of_gt positive) below

/-- The actual width exponent is moderate in its own regular
width. Consequently the first participating scale and all later
ones have the logarithmic size bound at the actual anchors. -/
theorem logarithmic_scale_bound (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular I) :
    ∃ (i : Fin I.m) (K : ℝ), 0 < w.exponent i ∧ (∀ j, j < i → w.exponent j = 0) ∧
      0 < K ∧ ∀ᶠ a in atTop, ∀ j, i ≤ j →
        I.field.scale (I.anchors.point a) j ≤ K * (1 + |Real.log (w.current I (I.anchors.point a))|) := by
  obtain ⟨i,hi,first⟩ := first_positive_coordinate w.strict
  let h : I.Earlier I := Or.inl rfl
  have powers := h.width_power_bounds (v := w) calculus reg (power := 1) one_pos 1
  have small := strict_monomial_decay I.field I.anchors w.strict
  let ρ := w.current I ∘ I.anchors.point
  let u := I.field.scale ∘ I.anchors.point
  have moderate : Factors.moderate w.exponent u ρ := by
    refine ⟨2,?_⟩
    filter_upwards [powers,small.eventually (gt_mem_nhds one_pos)] with a ha hd
    have bound := ha.2
    rw [I.inputAt_self h] at bound
    simp only [Function.id_def,pow_one] at bound
    change ρ a ^ 2 ≤ Real.exp (-(∑ j, w.exponent j * u a j)) at bound
    have leOne : Real.exp (-(∑ j, w.exponent j * u a j)) ≤ 1 := by
      simpa only [RealPacketField.monomial,exponentCoordinates_ofCoordinates,u,Function.comp_apply] using hd.le
    have inv : 1 ≤ (Real.exp (-(∑ j, w.exponent j * u a j)))⁻¹ := by
      simpa only [inv_one] using inv_anti₀ (Real.exp_pos _) leOne
    exact ⟨bound,bound.trans (leOne.trans inv)⟩
  have exactScale : ∀ a j, u a j = I.anchors.flag.scale a (Fin.cast rfl j) := by
    intro a j
    change I.field.scale (I.anchors.point a) j = I.anchors.flag.scale a j
    have inside : I.anchors.point a ∈ I.field.core.realDomain := I.anchors.admissible a
    rw [RealPacketField.scale,dite_eq_left inside]
    exact (I.anchors.flag_scale a j).symm
  obtain ⟨K,hK,bound⟩ := Factors.moderate.scales I.anchors.flag rfl exactScale moderate reg.vanishes.1 i hi.ne' first
  refine ⟨i,K+1,hi,first,by linarith,?_⟩
  filter_upwards [bound] with a ha j hj
  exact (ha j hj).trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (by positivity))

#print axioms logarithmic_scale_bound

end Hilbert16.CleanRoom.Width.Regular
