import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtGoodContour
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The angular space between a retained good contour and its raised side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A zero of the raised barrier stays a fixed quadratic angular
distance beyond the retained good contour. The lower barrier bound at
the good contour and the lower derivative bound hold on the same path.
Source: 02-flags.tex:581–630,659–697. -/
theorem side_clearance_of_margin (G : AngularGeometry P) (sign : Bool) (j : Fin m) (u side margin : ℝ)
    (barrier : ℝ → ℝ) (past : (G.room sign j).start < u) (beyond : (G.room sign j).good u ≤ side)
    (good : margin * P.joinCost j u ≤ barrier ((G.room sign j).good u)) (zero : barrier side = 0)
    (derivative : ∀ t ∈ Icc ((G.room sign j).good u) side,
      ∃ d, HasDerivAt barrier d t ∧ -(3 * Real.exp (P.referenceLog j u + 1) * P.rate j u) ≤ d) :
    margin / ((3 * Real.exp 1) * (P.rate j u) ^ 2) ≤ side - (G.room sign j).good u := by
  let a := (G.room sign j).good u
  let f := P.referenceLog j u
  let rate := P.rate j u
  let speed := 3 * Real.exp (f + 1) * rate
  let shifted (t : ℝ) := barrier t + speed * t
  have localDeriv (t : ℝ) (held : t ∈ Icc a side) : ∃ d, 0 ≤ d ∧ HasDerivAt shifted d t := by
    obtain ⟨d, deriv, floor⟩ := derivative t held
    have linear : HasDerivAt (fun v => speed * v) speed t := by
      simpa only [id, mul_one] using (hasDerivAt_id t).const_mul speed
    exact ⟨d + speed, by linarith, deriv.add linear⟩
  have monotone : MonotoneOn shifted (Icc a side) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a side)
    · intro t held
      obtain ⟨_, _, deriv⟩ := localDeriv t held
      exact deriv.continuousAt.continuousWithinAt
    · intro t held
      obtain ⟨_, _, deriv⟩ := localDeriv t (interior_subset held)
      exact deriv.differentiableAt.differentiableWithinAt
    · intro t held
      obtain ⟨_, nonnegative, deriv⟩ := localDeriv t (interior_subset held)
      rwa [deriv.deriv]
  have step := monotone (left_mem_Icc.mpr beyond) (right_mem_Icc.mpr beyond) beyond
  change barrier a + speed * a ≤ barrier side + speed * side at step
  have zero' : barrier side = 0 := zero
  have good' : margin * (Real.exp f / rate) ≤ barrier a := good
  have distance : margin * (Real.exp f / rate) ≤ speed * (side - a) := by
    linarith only [step, good', zero']
  have ratePos : 0 < rate := G.rates_positive sign j u past
  have paid := mul_le_mul_of_nonneg_right distance ratePos.le
  have factor : Real.exp f * (margin) ≤ Real.exp f *
      (3 * Real.exp 1 * rate ^ 2 * (side - a)) := by
    calc
      _ = (margin * (Real.exp f / rate)) * rate := by
        rw [mul_assoc, div_mul_cancel₀ _ ratePos.ne', mul_comm]
      _ ≤ _ := paid
      _ = _ := by dsimp [speed]; rw [Real.exp_add]; ring
  have lower := le_of_mul_le_mul_left factor (Real.exp_pos f)
  change margin / ((3 * Real.exp 1) * rate ^ 2) ≤ side - a
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [lower]

/-- The original one-quarter margin at the good contour. -/
theorem raisedSide_clearance (G : AngularGeometry P) (sign : Bool) (j : Fin m) (u w side : ℝ)
    (past : (G.room sign j).start < u) (beyond : (G.room sign j).good u ≤ side)
    (good : G.epsilon j / 4 * P.joinCost j u ≤
      ((G.determination sign j).barrier j w G.sidePower (atHeight sign u ((G.room sign j).good u))).re)
    (zero : ((G.determination sign j).barrier j w G.sidePower (atHeight sign u side)).re = 0)
    (derivative : ∀ t ∈ Icc ((G.room sign j).good u) side,
      ∃ d, HasDerivAt (fun v => ((G.determination sign j).barrier j w G.sidePower (atHeight sign u v)).re) d t ∧
        -(3 * Real.exp (P.referenceLog j u + 1) * P.rate j u) ≤ d) :
    G.epsilon j / ((12 * Real.exp 1) * (P.rate j u) ^ 2) ≤ side - (G.room sign j).good u := by
  have h := side_clearance_of_margin G sign j u side (G.epsilon j / 4)
    (fun t => ((G.determination sign j).barrier j w G.sidePower (atHeight sign u t)).re)
    past beyond good zero derivative
  rw [div_div, show (4 : ℝ) * ((3 * Real.exp 1) * (P.rate j u) ^ 2) =
    (12 * Real.exp 1) * (P.rate j u) ^ 2 by ring] at h
  exact h

#print axioms side_clearance_of_margin
#print axioms raisedSide_clearance

end Hilbert16.CleanRoom.JointGrowth
