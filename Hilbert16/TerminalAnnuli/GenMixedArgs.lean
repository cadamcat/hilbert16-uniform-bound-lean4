import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Arguments of trimmed mixed letters over generalized atlases

Where the straightened slope has a fixed sign, a trimmed mixed letter runs a
forward mixed passage of fixed clock-ratio length `Δ_W` (clock length
`Δ_W / |p̂|`) from the left endpoint, the matching backward passage from the
right endpoint, and the library mixed kernel on the clock interval between
them. Its admitted base also asks the forward passage from the backward end
to be admitted.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
  (ΔW κ : ℝ)

/-- The clock length of a trim of clock-ratio length `Δ_W`. -/
def gTrim (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  ΔW / (κ * gPhat G i T L aq y)

/-- The forward mixed trim arguments from the left endpoint. -/
def gMFwdArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y) (gΥL i y)
    (gΘL i y + gTrim G i T L aq ΔW κ y)

/-- The backward mixed trim arguments from the right endpoint. -/
def gMBwdArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    MixedPoint D.reverse.spec :=
  argsFrom D.reverse (gord y) (-gPhat G i T L aq y) (gchi y) (-gΘR j y) (gΥR j y)
    (-gΘR j y + gTrim G i T L aq ΔW κ y)

/-- The state after the left trim. -/
def gmv1 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  fwdPass D M1 (gTrim G i T L aq ΔW κ y) (gord y) (gPhat G i T L aq y) (gchi y)
    (gΘL i y) (gΥL i y)

/-- The state before the right trim. -/
def gmv2 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  bwdPass D M2 (gTrim G i T L aq ΔW κ y) (gord y) (gPhat G i T L aq y) (gchi y)
    (gΘR j y) (gΥR j y)

/-- The forward check from the backward end to the right endpoint. -/
def gMCheckArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘR j y - gTrim G i T L aq ΔW κ y)
    (gmv2 G i j T L aq D M2 ΔW κ y) (gΘR j y)

/-- The library kernel arguments on the trimmed interval. -/
def gMCompArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y + gTrim G i T L aq ΔW κ y)
    (gmv1 G i T L aq D M1 ΔW κ y) (gΘR j y - gTrim G i T L aq ΔW κ y)

/-- The output displacement of a trimmed mixed letter. -/
def gMOutput (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gmv2 G i j T L aq D M2 ΔW κ y - gmv1 G i T L aq D M1 ΔW κ y -
    gPhat G i T L aq y * ((gΘR j y - gTrim G i T L aq ΔW κ y) -
      (gΘL i y + gTrim G i T L aq ΔW κ y))

/-- Analytic slope with the prescribed sign. -/
def gMSlopeBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gUBase G i j T L aq ∩ {y | 0 < κ * gPhat G i T L aq y}

/-- The set where both trims are admitted. -/
def gMPassSet : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gMSlopeBase G i j T L aq κ ∩ (gMFwdArgs G i T L aq D ΔW κ ⁻¹' M1.domain ∩
    gMBwdArgs G i j T L aq D ΔW κ ⁻¹' M2.domain)

section Analytic

variable {G i j T L aq D M1 M2 ΔW κ}

theorem gMSlopeBase_open : IsOpen (gMSlopeBase G i j T L aq κ) := by
  have hc : ContinuousOn (fun y => κ * gPhat G i T L aq y) (gUBase G i j T L aq) :=
    fun y hy => (analyticAt_const.mul (gPhat_analytic G i j T L aq hy.1.1 (gPsiBall_sub T hy.1.2) hy.2)
      ).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (gUBase_open G i j T L aq) isOpen_Ioi

theorem gTrim_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMSlopeBase G i j T L aq κ) : AnalyticAt ℝ (gTrim G i T L aq ΔW κ) y :=
  analyticAt_const.div (analyticAt_const.mul
    (gPhat_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2)) (ne_of_gt hy.2)

theorem gPhat_an {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMSlopeBase G i j T L aq κ) : AnalyticAt ℝ (gPhat G i T L aq) y :=
  gPhat_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2

theorem gMFwdArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMSlopeBase G i j T L aq κ) :
    AnalyticAt ℝ (gMFwdArgs G i T L aq D ΔW κ) y :=
  argsFrom_analytic D (gord_analytic y) (gPhat_an hy) (gchi_analytic y)
    (gΘL_analytic i j hy.1.1.1) (gΥL_analytic i j hy.1.1.1)
    ((gΘL_analytic i j hy.1.1.1).add (gTrim_analytic hy))

theorem gMBwdArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMSlopeBase G i j T L aq κ) :
    AnalyticAt ℝ (gMBwdArgs G i j T L aq D ΔW κ) y :=
  argsFrom_analytic D.reverse (gord_analytic y) (gPhat_an hy).neg (gchi_analytic y)
    (gΘR_analytic i j hy.1.1.1).neg (gΥR_analytic i j hy.1.1.1)
    ((gΘR_analytic i j hy.1.1.1).neg.add (gTrim_analytic hy))

theorem gmv1_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMPassSet G i j T L aq D M1 M2 ΔW κ) :
    AnalyticAt ℝ (gmv1 G i T L aq D M1 ΔW κ) y := by
  have h := (M1.transfer_analytic _ hy.2.1).comp
    (gMFwdArgs_analytic (D := D) (ΔW := ΔW) hy.1)
  exact ((gΥL_analytic i j hy.1.1.1.1).add ((gPhat_an hy.1).mul (gTrim_analytic hy.1))).add h

theorem gmv2_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMPassSet G i j T L aq D M1 M2 ΔW κ) :
    AnalyticAt ℝ (gmv2 G i j T L aq D M2 ΔW κ) y := by
  have h := (M2.transfer_analytic _ hy.2.2).comp
    (gMBwdArgs_analytic (D := D) (ΔW := ΔW) hy.1)
  exact ((gΥR_analytic i j hy.1.1.1.1).add ((gPhat_an hy.1).neg.mul
    (gTrim_analytic hy.1))).add h

theorem gMPassSet_open : IsOpen (gMPassSet G i j T L aq D M1 M2 ΔW κ) := by
  have hc1 : ContinuousOn (gMFwdArgs G i T L aq D ΔW κ) (gMSlopeBase G i j T L aq κ) :=
    fun y hy => (gMFwdArgs_analytic hy).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (gMBwdArgs G i j T L aq D ΔW κ) (gMSlopeBase G i j T L aq κ) :=
    fun y hy => (gMBwdArgs_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage gMSlopeBase_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have h2 := hc2.isOpen_inter_preimage gMSlopeBase_open
    (undampedMixedDomain_open D.reverse.spec M2.amp M2.inRad M2.pSlack M2.maxSlope)
  have : gMPassSet G i j T L aq D M1 M2 ΔW κ =
      (gMSlopeBase G i j T L aq κ ∩ gMFwdArgs G i T L aq D ΔW κ ⁻¹' M1.domain) ∩
        (gMSlopeBase G i j T L aq κ ∩ gMBwdArgs G i j T L aq D ΔW κ ⁻¹' M2.domain) := by
    ext y; simp only [gMPassSet, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

theorem gMCompArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMPassSet G i j T L aq D M1 M2 ΔW κ) :
    AnalyticAt ℝ (gMCompArgs G i j T L aq D M1 ΔW κ) y :=
  argsFrom_analytic D (gord_analytic y) (gPhat_an hy.1) (gchi_analytic y)
    ((gΘL_analytic i j hy.1.1.1.1).add (gTrim_analytic hy.1)) (gmv1_analytic hy)
    ((gΘR_analytic i j hy.1.1.1.1).sub (gTrim_analytic hy.1))

theorem gMCheckArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMPassSet G i j T L aq D M1 M2 ΔW κ) :
    AnalyticAt ℝ (gMCheckArgs G i j T L aq D M2 ΔW κ) y :=
  argsFrom_analytic D (gord_analytic y) (gPhat_an hy.1) (gchi_analytic y)
    ((gΘR_analytic i j hy.1.1.1.1).sub (gTrim_analytic hy.1)) (gmv2_analytic hy)
    (gΘR_analytic i j hy.1.1.1.1)

theorem gMOutput_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMPassSet G i j T L aq D M1 M2 ΔW κ) :
    AnalyticAt ℝ (gMOutput G i j T L aq D M1 M2 ΔW κ) y :=
  ((gmv2_analytic hy).sub (gmv1_analytic hy)).sub ((gPhat_an hy.1).mul
    (((gΘR_analytic i j hy.1.1.1.1).sub (gTrim_analytic hy.1)).sub
      ((gΘL_analytic i j hy.1.1.1.1).add (gTrim_analytic hy.1))))

end Analytic

/-- The admitted base of a trimmed mixed letter: both trims, the library
kernel and the check are admitted, and the trim clock length is below `Tmax`. -/
def gMBase (M : MixedRoom D.spec) (Tmax : ℝ) :
    Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gMPassSet G i j T L aq D M1 M2 ΔW κ ∩ (gMCompArgs G i j T L aq D M1 ΔW κ ⁻¹' M.domain ∩
    (gMCheckArgs G i j T L aq D M2 ΔW κ ⁻¹' M1.domain ∩
      {y | gTrim G i T L aq ΔW κ y < Tmax}))

theorem gMBase_open (M : MixedRoom D.spec) (Tmax : ℝ) :
    IsOpen (gMBase G i j T L aq D M1 M2 ΔW κ M Tmax) := by
  have hc : ContinuousOn (gMCompArgs G i j T L aq D M1 ΔW κ)
      (gMPassSet G i j T L aq D M1 M2 ΔW κ) := fun y hy =>
    (gMCompArgs_analytic hy).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (gMCheckArgs G i j T L aq D M2 ΔW κ)
      (gMPassSet G i j T L aq D M1 M2 ΔW κ) := fun y hy =>
    (gMCheckArgs_analytic hy).continuousAt.continuousWithinAt
  have hc'' : ContinuousOn (gTrim G i T L aq ΔW κ)
      (gMPassSet G i j T L aq D M1 M2 ΔW κ) := fun y hy =>
    (gTrim_analytic hy.1).continuousAt.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage gMPassSet_open
    (undampedMixedDomain_open D.spec M.amp M.inRad M.pSlack M.maxSlope)
  have h2 := hc'.isOpen_inter_preimage gMPassSet_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have h3 := hc''.isOpen_inter_preimage gMPassSet_open (isOpen_Iio (a := Tmax))
  have : gMBase G i j T L aq D M1 M2 ΔW κ M Tmax =
      ((gMPassSet G i j T L aq D M1 M2 ΔW κ ∩ gMCompArgs G i j T L aq D M1 ΔW κ ⁻¹' M.domain) ∩
        (gMPassSet G i j T L aq D M1 M2 ΔW κ ∩
          gMCheckArgs G i j T L aq D M2 ΔW κ ⁻¹' M1.domain)) ∩
        (gMPassSet G i j T L aq D M1 M2 ΔW κ ∩ gTrim G i T L aq ΔW κ ⁻¹' Iio Tmax) := by
    ext y; simp only [gMBase, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Iio]; tauto
  rw [this]
  exact (h1.inter h2).inter h3

#print axioms gMPassSet_open
#print axioms gMBase_open

end Hilbert16.TerminalAnnuli
