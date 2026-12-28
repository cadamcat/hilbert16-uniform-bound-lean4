import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.FactorDrift
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.BoxKernels.ShortFactorRoom
/-!
# Origin drift into the doubled factor ball

A region point starts in the tight factor ball. Moving the profile to the
origin and the chart state to a nearby root stays in the doubled ball on
which the factor field is defined, provided each coordinate moves at most
the frame room. This is the drift half of the origin transverse setup.
Source: 09-subdivision.tex:69–76,384–401 and 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A nearby origin pair lies in the doubled slice. -/
theorem origin_doubled_mem_of_near
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (z₀ : ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδroom : δ ≤ F.room)
    (hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ δ)
    (hz : |z₀ - (P.coordinate x).2| ≤ δ) :
    ((0 : Space N.profiles.count), z₀) ∈ powerFactorSlice N
      (fun j => x (Fin.castAdd 2 j)) := by
  have hroom : δ ≤ N.factor.radius := hδroom.trans hF.2.2
  have hinit : complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2) ∈ ball N.factor.center N.factor.radius :=
    N.room x hx
  have hcoord : ∀ j, |N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (0 : Space N.profiles.count) z₀ j -
      N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2 j| ≤ δ := by
    have hX' : ∀ k, |(0 : Space N.profiles.count) k -
        N.profiles.value (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1 1 k| ≤ δ := by
      intro k
      simpa [Pi.zero_apply, zero_sub, abs_neg] using hX k
    intro j
    exact factor_argument_drift_le N.factor (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (0 : Space N.profiles.count) (P.coordinate x).2 z₀ δ hδ0 hX' hz j
  have hle : dist (complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (0 : Space N.profiles.count) z₀)) N.factor.center < 2 * N.factor.radius := by
    set p : Space a := fun j => x (Fin.castAdd 2 j) with hp
    set X : Space N.profiles.count :=
      N.profiles.value p (P.coordinate x).1 1 with hXdef
    set z : ℝ := (P.coordinate x).2 with hzdef
    have hinit' : complexify (N.factor.arguments p X z) ∈
        ball N.factor.center N.factor.radius := hinit
    have hcoord' : ∀ j, |N.factor.arguments p (0 : Space N.profiles.count) z₀ j -
        N.factor.arguments p X z j| ≤ δ := hcoord
    have hmove : dist (N.factor.arguments p (0 : Space N.profiles.count) z₀)
        (N.factor.arguments p X z) ≤ δ := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg hδ0).2 fun j => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact hcoord' j
    have hinit_lt : dist (complexify (N.factor.arguments p X z))
        N.factor.center < N.factor.radius := (mem_ball).1 hinit'
    calc dist (complexify (N.factor.arguments p (0 : Space N.profiles.count) z₀))
          N.factor.center
        ≤ dist (complexify (N.factor.arguments p (0 : Space N.profiles.count) z₀))
            (complexify (N.factor.arguments p X z)) +
          dist (complexify (N.factor.arguments p X z)) N.factor.center :=
          dist_triangle _ _ _
      _ = dist (N.factor.arguments p (0 : Space N.profiles.count) z₀)
            (N.factor.arguments p X z) +
          dist (complexify (N.factor.arguments p X z)) N.factor.center := by
          rw [dist_complexify]
      _ < δ + N.factor.radius := add_lt_add_of_le_of_lt hmove hinit_lt
      _ ≤ 2 * N.factor.radius := by linarith [hroom]
  simpa [powerFactorSlice, mem_ball] using hle

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.origin_doubled_mem_of_near
