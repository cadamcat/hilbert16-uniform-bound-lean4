import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RelativeExpJet
/-! # The ratio of an independent jet to its monomial

All differentiations are taken on the old chart before the
transverse equation is imposed. Evaluate the ratio at a later
hit using the scales of this very chart.
Source: `05-elimination.tex:120–131,156–173,264–281,295–317`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {w : ℕ → ℝ} {γ : Space I.m}

theorem log_monomial_analytic (P : RealPacketField T F n b) (γ : Space m) :
    AnalyticOnNhd ℝ (Real.log ∘ monomialValue P γ) P.core.realDomain := by
  intro x hx
  have sm : AnalyticAt ℝ (fun y => -(∑ j, γ j * P.core.realScaleFunction y j)) x := by
    refine AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_)
    exact ((ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ).analyticAt _).comp
      (P.core.realScale_analytic x hx)
  apply sm.congr
  filter_upwards [P.core.realDomain_open.mem_nhds hx] with y hy
  simp only [Function.comp_apply, monomialValue, Real.log_exp,
    RealPacketField.scale_eq_real _ _ hy]

end Hilbert16.CleanRoom
