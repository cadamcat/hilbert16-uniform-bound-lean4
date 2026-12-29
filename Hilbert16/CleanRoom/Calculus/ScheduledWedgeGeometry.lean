import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
/-! # The two-sided good-contour domain at the first band

On each closed half of the domain the logarithm has enough
angular margin for one positive tilt. The same tilt works for
the two signs on the whole half-strip of a fixed path.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481`,
`04-calculus.tex:540–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j : Fin m} {z : ℂ}

theorem firstBelowGood (first : j.val = 0) (past : G.commonStart < z.re)
    (height : 0 ≤ signedHeight s z) (below : signedHeight s z ≤ (G.room s j).good z.re) :
    z ∈ (G.room s j).belowSide := by
  have started : (G.room s j).start < z.re := by rwa [G.common_start]
  have low := (G.root_ray j first s z.re started).2.1
  simp only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] at low
  obtain ⟨_, mid, top⟩ := (G.room s j).ordered z.re started
  have collar := (G.room s j).collar_positive z.re started
  have width := (G.room s j).side_positive z.re started
  exact ⟨⟨started, low.trans_le height, by linarith⟩, by linarith⟩

theorem firstInsideWedge (hz : z ∈ (G.room s j).belowSide)
    (inside : z ∉ (G.room s j).fringe) (height : 0 ≤ signedHeight s z) :
    z ∈ innerGoodDomain G j := by
  have past := G.commonStart_lt_of_mem_room hz.1
  refine ⟨past, fun t => ?_⟩
  have good := ((G.room t j).collar_small z.re (by rwa [G.common_start])).1
  by_cases same : t = s
  · subst t
    have low : signedHeight s z ≤ (G.room s j).good z.re - (G.room s j).collarWidth z.re :=
      le_of_not_gt fun h => inside ⟨hz.1, h, hz.2⟩
    exact low.trans_lt (sub_lt_self _ ((G.room s j).collar_positive _ hz.1.1))
  have eq : signedHeight t z = -signedHeight s z := by
    cases t <;> cases s <;> simp_all only [signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul, neg_neg, not_true_eq_false]
  linarith

end Hilbert16.CleanRoom.Route
