import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.Separation.InnerMaximum
/-! # The preceding-transition upgrade with its precision displayed

The bounded-slope raw suppression of the preceding-fringe targets at the displayed fringe rate, and the
preceding-transition upgrade at every admissible preceding node, dependent or free with its continuation rule, whose
precision is displayed (`upgradeRate`): the smaller of the stopped rectangle rate and the bounded fringe rate at the
slope `(1 + S) e`, `S` the stopped slope cutoff. It reads the source precision, a common lower bound of the angles, the
central precision and slope threshold, and the two rates of the bounded-slope suppression.
Source: `03-separation.tex:909–1058,1396–1407`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The precision of the preceding-transition upgrade, from the source precision `σ`, a lower bound `elow` of the angles,
the central precision `ν` and slope threshold `s`, and the central and fringe rates of the bounded-slope suppression. -/
noncomputable def upgradeRate (m : ℕ) (σ elow ν s : ℝ) (central : ℝ → ℝ → ℝ) (fringe : ℝ → ℝ) : ℝ :=
  min (stoppedRate σ elow ν (central (stoppedSlope m ν s) (stoppedSlope m ν s)))
    (fringe ((1 + stoppedSlope m ν s) * Real.exp 1))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem commonStart_nonneg_upgrade {P : FreePath F} (geometry : AngularGeometry P) :
    0 ≤ geometry.commonStart := by
  by_contra hneg
  push Not at hneg
  set u := geometry.commonStart / 2 with hu
  have hu1 : geometry.commonStart < u := by simp only [hu]; linarith
  have hu0 : u < 0 := by simp only [hu]; linarith
  have h1 := geometry.reference_positive true P.smallestNode P.smallestNode u
    (by rw [geometry.common_start]; exact hu1)
  rw [P.smallest_log u (lt_of_le_of_lt geometry.path_start hu1)] at h1
  have hexp : Real.exp u < 1 := (Real.exp_lt_exp.mpr hu0).trans_eq Real.exp_zero
  linarith

end Hilbert16.CleanRoom
