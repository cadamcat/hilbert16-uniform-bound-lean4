import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitLogJets
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.RelativeExpJet
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
/-! # The ratio of an independent jet to its monomial

All differentiations are taken on the old chart before the
transverse equation is imposed. Evaluate the ratio at a later
hit using the scales of this very chart.
Source: `05-elimination.tex:120–131,156–173,264–281,295–317`. -/

set_option autoImplicit false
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

theorem Endpoint.Earlier.relative_monomial_jet (h : I.Earlier E)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    (moderate : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point) w)
    (word : List (Fin (I.n + I.k))) (nonempty : 1 ≤ word.length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ᶠ i in atTop,
      let y := I.inputAt E h (E.anchors.point i)
      |ambientJet word (monomialValue I.field γ) y / monomialValue I.field γ y| ≤
        K * (1 + |Real.log (w i)|) ^ N := by
  have bound := (h.ordinaryBall_log one_pos jets lim pos moderate nonempty).1
  obtain ⟨K, hK, N, estimate⟩ := LogJetBound.relative_jet word bound I.field.core.realDomain_open
    (log_monomial_analytic I.field γ) (h.ordinaryBall_inside lim 1)
  have read : Real.exp ∘ (Real.log ∘ monomialValue I.field γ) = monomialValue I.field γ := by
    funext y
    simp only [Function.comp_apply, monomialValue, Real.log_exp]
  rw [read] at estimate
  refine ⟨K, hK, N, ?_⟩
  filter_upwards [estimate, pos] with i hi hp
  have cmp := hi _ ⟨mem_ball_self (mul_pos one_pos (pow_pos hp _)), frozenSlice_anchor _ _ _⟩
  simp only [Function.comp_apply, monomialValue, Real.log_exp] at cmp
  exact cmp

#print axioms log_monomial_analytic
#print axioms Endpoint.Earlier.relative_monomial_jet

end Hilbert16.CleanRoom
