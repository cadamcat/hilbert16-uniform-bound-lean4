import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.SideDeriv
import Hilbert16.FlagContours.Slice
/-! # The own phase between the retained good and old side contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours Set

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The original band phase is strictly increasing from its good contour
to its side. The retained buffer keeps the own cosine positive on that
whole segment; a small good cosine gives a uniform sine margin.
Source: 02-flags.tex:352–364,581–630,659–697. -/
theorem raisedSide_phase_on_goodSide (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (u : ℝ) (past : (G.room sign j).start < u) (small : G.error.value u ≤ 1 / 2)
    (goodCos : G.epsilon j / P.rate j u ≤ 1 / 2) :
    ∀ t ∈ Icc ((G.room sign j).good u) ((G.room sign j).side u),
      0 < Real.cos (th (G.determination sign j) sign j u t) ∧
      1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u t) := by
  let B := G.room sign j
  let L := G.determination sign j
  let a := B.good u
  let c := B.side u
  let phase := th L sign j u
  have room (t : ℝ) (ht : t ∈ Icc a c) := goodSideSegment_inside G sign j u past ht
  have cosPositive (t : ℝ) (ht : t ∈ Icc a c) : 0 < Real.cos (phase t) := by
    have buffer := G.retained_buffer sign j j (atHeight sign u t) le_rfl (room t ht)
    have base := zero_lt_one.trans (G.reference_positive sign j j u past)
    have pp : 0 < P.scale j (atHeight sign u t).re /
        (1 + P.referenceLog j (atHeight sign u t).re) ^ G.bufferPower := by
      rw [atHeight_re]
      exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    have trend : 0 < (L.scale j (atHeight sign u t)).re := pp.trans_le buffer
    rw [scale_re_eq] at trend
    exact pos_of_mul_pos_right trend (Real.exp_pos _).le
  have phaseDerivative (t : ℝ) (ht : t ∈ Icc a c) :=
    th_hasDerivAt L sign j (G.domain_inside sign j (room t ht))
  have continuous : ContinuousOn phase (Icc a c) := fun t ht =>
    (phaseDerivative t ht).continuousAt.continuousWithinAt
  have increases : StrictMonoOn phase (Icc a c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a c) continuous
    intro t ht
    rw [interior_Icc] at ht
    have included := Ioo_subset_Icc_self ht
    rw [(phaseDerivative t included).deriv]
    have angular := G.angular_speed sign j j (atHeight sign u t) le_rfl (room t included)
    rw [atHeight_re] at angular
    have h := mul_le_mul_of_nonneg_right small (G.rates_positive sign j u past).le
    linarith only [(abs_le.mp angular).1, h, G.rates_positive sign j u past]
  have goodPhase : 0 < phase a ∧ phase a < Real.pi / 2 := G.good_phase sign j u past
  have ordered : a ≤ c := by
    dsimp [a, c]
    linarith [(B.ordered u past).2.1, B.collar_positive u past, B.side_positive u past]
  have cosAtGood : Real.cos (phase a) ≤ 1 / 2 := by
    have same : Real.cos (phase a) = Real.cos (L.logarithm j (atHeight sign u a)).im := by
      cases sign <;> simp [phase, th, lg, lateralSign, Real.cos_neg]
    exact same.trans_le ((G.good_equation sign j u past).trans_le goodCos)
  intro t held
  have fromGood : phase a ≤ phase t := increases.monotoneOn (left_mem_Icc.mpr ordered) held held.1
  have beforeHalf : phase t < Real.pi / 2 := by
    by_contra! beyond
    have segment : Icc a t ⊆ Icc a c := fun x hx => ⟨hx.1, hx.2.trans held.2⟩
    obtain ⟨v, inSegment, equals⟩ := intermediate_value_Icc held.1 (continuous.mono segment)
      (show Real.pi / 2 ∈ Icc (phase a) (phase t) from ⟨goodPhase.2.le, beyond⟩)
    have h := cosPositive v (segment inSegment)
    rw [equals, Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h).elim
  have phasePositive : 0 < phase t := goodPhase.1.trans_le fromGood
  have cosBound : Real.cos (phase t) ≤ 1 / 2 := by
    have pi := Real.pi_pos
    exact (Real.strictAntiOn_cos.antitoneOn ⟨goodPhase.1.le, by linarith [goodPhase.2]⟩
      ⟨phasePositive.le, by linarith⟩ fromGood).trans cosAtGood
  have sinPositive := Real.sin_pos_of_pos_of_lt_pi phasePositive (by linarith [Real.pi_pos])
  refine ⟨cosPositive t held, ?_⟩
  by_contra! smallSin
  have sinSq := mul_self_lt_mul_self sinPositive.le smallSin
  have cosSq := mul_self_le_mul_self (cosPositive t held).le cosBound
  nlinarith only [Real.sin_sq_add_cos_sq (phase t), sinSq, cosSq]

#print axioms raisedSide_phase_on_goodSide

end Hilbert16.CleanRoom.JointGrowth
