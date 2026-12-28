import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Arguments of trimmed one-rate letters

Over a generalized atlas, a trimmed one-rate letter computes the straightened
slope from the left endpoint, runs a bounded forward one-rate passage from
the left endpoint and a bounded backward one-rate passage (computed by the
clock-reversed data) from the right endpoint, and the library kernel on the
clock interval between them. Its admitted base also asks the forward passage
from the backward end to be admitted.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (L1 : LogLayerData nL nR S0.card r k) (M1 : LayerRoom L1.spec)
  (L2 : LogLayerData nR nL S0.card r k) (M2 : LayerRoom L2.spec) (Δ : ℝ)

/-- The forward trim arguments from the left endpoint. -/
def gFwdArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint L1.spec :=
  layerArgsFrom L1 aq (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y) (gΥL i y)
    (gΘL i y + Δ)

/-- The backward trim arguments from the right endpoint. -/
def gBwdArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint L2.spec :=
  layerArgsFrom L2 (fun j => -aq j) (gord y) (-gPhat G i T L aq y) (gchi y) (-gΘR j y)
    (gΥR j y) (-gΘR j y + Δ)

/-- The state after the left trim. -/
def gcv1 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  layerFwd L1 M1 aq Δ (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y) (gΥL i y)

/-- The state before the right trim. -/
def gcv2 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  layerBwd L2 M2 aq Δ (gord y) (gPhat G i T L aq y) (gchi y) (gΘR j y) (gΥR j y)

/-- The forward check from the backward end to the right endpoint. -/
def gCheckArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint L1.spec :=
  layerArgsFrom L1 aq (gord y) (gPhat G i T L aq y) (gchi y) (gΘR j y - Δ)
    (gcv2 G i j T L aq L2 M2 Δ y) (gΘR j y)

/-- The library kernel arguments on the trimmed interval. -/
def gCompArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint L.spec :=
  layerArgsFrom L aq (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y + Δ)
    (gcv1 G i T L aq L1 M1 Δ y) (gΘR j y - Δ)

/-- The output displacement of a trimmed letter. -/
def gCompOutput (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gcv2 G i j T L aq L2 M2 Δ y - gcv1 G i T L aq L1 M1 Δ y -
    gPhat G i T L aq y * ((gΘR j y - Δ) - (gΘL i y + Δ))

/-- The set where the slope is analytic and both trims are admitted. -/
def gPassSet : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gUBase G i j T L aq ∩ (gFwdArgs G i T L aq L1 Δ ⁻¹' M1.domain ∩
    gBwdArgs G i j T L aq L2 Δ ⁻¹' M2.domain)

section Analytic

variable {G i j T L aq L1 M1 L2 M2 Δ}

theorem gPhat_analytic' {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gPhat G i T L aq) y :=
  gPhat_analytic G i j T L aq hy.1.1 (gPsiBall_sub T hy.1.2) hy.2

theorem gFwdArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gFwdArgs G i T L aq L1 Δ) y :=
  layerArgsFrom_analytic L1 aq (gord_analytic y) (gPhat_analytic' hy) (gchi_analytic y)
    (gΘL_analytic i j hy.1.1) (gΥL_analytic i j hy.1.1)
    ((gΘL_analytic i j hy.1.1).add analyticAt_const)

theorem gBwdArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gBwdArgs G i j T L aq L2 Δ) y :=
  layerArgsFrom_analytic L2 (fun j => -aq j) (gord_analytic y) (gPhat_analytic' hy).neg
    (gchi_analytic y) (gΘR_analytic i j hy.1.1).neg (gΥR_analytic i j hy.1.1)
    ((gΘR_analytic i j hy.1.1).neg.add analyticAt_const)

theorem gcv1_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gPassSet G i j T L aq L1 M1 L2 M2 Δ) :
    AnalyticAt ℝ (gcv1 G i T L aq L1 M1 Δ) y := by
  have h := (M1.transfer_analytic _ hy.2.1).comp (gFwdArgs_analytic (L1 := L1) (Δ := Δ) hy.1)
  exact ((gΥL_analytic i j hy.1.1.1).add ((gPhat_analytic' hy.1).mul analyticAt_const)).add h

theorem gcv2_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gPassSet G i j T L aq L1 M1 L2 M2 Δ) :
    AnalyticAt ℝ (gcv2 G i j T L aq L2 M2 Δ) y := by
  have h := (M2.transfer_analytic _ hy.2.2).comp (gBwdArgs_analytic (L2 := L2) (Δ := Δ) hy.1)
  exact ((gΥR_analytic i j hy.1.1.1).add ((gPhat_analytic' hy.1).neg.mul analyticAt_const)).add h

theorem gPassSet_open : IsOpen (gPassSet G i j T L aq L1 M1 L2 M2 Δ) := by
  have hc1 : ContinuousOn (gFwdArgs G i T L aq L1 Δ) (gUBase G i j T L aq) := fun y hy =>
    (gFwdArgs_analytic hy).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (gBwdArgs G i j T L aq L2 Δ) (gUBase G i j T L aq) := fun y hy =>
    (gBwdArgs_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage (gUBase_open G i j T L aq) M1.domain_open
  have h2 := hc2.isOpen_inter_preimage (gUBase_open G i j T L aq) M2.domain_open
  have : gPassSet G i j T L aq L1 M1 L2 M2 Δ =
      (gUBase G i j T L aq ∩ gFwdArgs G i T L aq L1 Δ ⁻¹' M1.domain) ∩
        (gUBase G i j T L aq ∩ gBwdArgs G i j T L aq L2 Δ ⁻¹' M2.domain) := by
    ext y; simp only [gPassSet, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

theorem gCompArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gPassSet G i j T L aq L1 M1 L2 M2 Δ) :
    AnalyticAt ℝ (gCompArgs G i j T L aq L1 M1 Δ) y :=
  layerArgsFrom_analytic L aq (gord_analytic y) (gPhat_analytic' hy.1) (gchi_analytic y)
    ((gΘL_analytic i j hy.1.1.1).add analyticAt_const) (gcv1_analytic hy)
    ((gΘR_analytic i j hy.1.1.1).sub analyticAt_const)

theorem gCheckArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gPassSet G i j T L aq L1 M1 L2 M2 Δ) :
    AnalyticAt ℝ (gCheckArgs G i j T L aq L1 L2 M2 Δ) y :=
  layerArgsFrom_analytic L1 aq (gord_analytic y) (gPhat_analytic' hy.1) (gchi_analytic y)
    ((gΘR_analytic i j hy.1.1.1).sub analyticAt_const) (gcv2_analytic hy)
    (gΘR_analytic i j hy.1.1.1)

theorem gCompOutput_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gPassSet G i j T L aq L1 M1 L2 M2 Δ) :
    AnalyticAt ℝ (gCompOutput G i j T L aq L1 M1 L2 M2 Δ) y :=
  ((gcv2_analytic hy).sub (gcv1_analytic hy)).sub ((gPhat_analytic' hy.1).mul
    (((gΘR_analytic i j hy.1.1.1).sub analyticAt_const).sub
      ((gΘL_analytic i j hy.1.1.1).add analyticAt_const)))

end Analytic

/-- The admitted base of a trimmed one-rate letter. -/
def gCompBase (M : LayerRoom L.spec) : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gPassSet G i j T L aq L1 M1 L2 M2 Δ ∩ (gCompArgs G i j T L aq L1 M1 Δ ⁻¹' M.domain ∩
    gCheckArgs G i j T L aq L1 L2 M2 Δ ⁻¹' M1.domain)

theorem gCompBase_open (M : LayerRoom L.spec) :
    IsOpen (gCompBase G i j T L aq L1 M1 L2 M2 Δ M) := by
  have hc : ContinuousOn (gCompArgs G i j T L aq L1 M1 Δ)
      (gPassSet G i j T L aq L1 M1 L2 M2 Δ) := fun y hy =>
    (gCompArgs_analytic hy).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (gCheckArgs G i j T L aq L1 L2 M2 Δ)
      (gPassSet G i j T L aq L1 M1 L2 M2 Δ) := fun y hy =>
    (gCheckArgs_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage gPassSet_open M.domain_open
  have h2 := hc'.isOpen_inter_preimage gPassSet_open M1.domain_open
  have : gCompBase G i j T L aq L1 M1 L2 M2 Δ M =
      (gPassSet G i j T L aq L1 M1 L2 M2 Δ ∩ gCompArgs G i j T L aq L1 M1 Δ ⁻¹' M.domain) ∩
        (gPassSet G i j T L aq L1 M1 L2 M2 Δ ∩
          gCheckArgs G i j T L aq L1 L2 M2 Δ ⁻¹' M1.domain) := by
    ext y; simp only [gCompBase, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

#print axioms gPassSet_open
#print axioms gCompBase_open

end Hilbert16.TerminalAnnuli
