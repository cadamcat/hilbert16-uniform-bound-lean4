import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitLogJets
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayStore
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
/-! # Relative variation of a moderate monomial at the lifted inputs

Moving the ordinary inputs by a bounded multiple of the reference
width changes the logarithm by a vanishing amount. The exponential
ratio therefore tends to one, with either sign of the exponent.
Source: `05-elimination.tex:120–131,156–173,283–306,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {w : ℕ → ℝ} (h : I.Earlier E)

theorem ordinaryBall_log_small {c : ℝ} (hc : 0 < c)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {γ : Space I.m} (moderate : Factors.moderate γ
      (fun a => I.field.scale (I.inputAt E h (E.anchors.point a))) w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ h.ordinaryBall w c i,
      |Real.log (monomialValue I.field γ x) -
        Real.log (monomialValue I.field γ (I.inputAt E h (E.anchors.point i)))| ≤ ε := by
  let z := I.inputAt E h ∘ E.anchors.point
  have balls : ∀ᶠ i in atTop, Convex ℝ (h.ordinaryBall w c i) ∧ z i ∈ h.ordinaryBall w c i ∧
      h.ordinaryBall w c i ⊆ ball (z i) (c * w i ^ 1) := by
    filter_upwards [pos] with i hi
    exact ⟨(convex_ball _ _).inter (frozenSlice_convex id z i),
      ⟨mem_ball_self (mul_pos hc (pow_pos hi _)), frozenSlice_anchor _ _ _⟩, inter_subset_left⟩
  obtain ⟨bound, diff⟩ := h.ordinaryBall_log hc jets lim pos moderate le_rfl
  exact bound.variation pos lim le_rfl le_rfl balls diff hε

theorem monomial_ratio
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {γ : Space I.m} (moderate : Factors.moderate γ
      (fun a => I.field.scale (I.inputAt E h (E.anchors.point a))) w)
    {s : ℕ → ℕ} (ht : Tendsto s atTop atTop)
    {x : ℕ → Space (I.n + I.k)} {c : ℝ} (hc : 0 < c)
    (close : ∀ᶠ i in atTop, x i ∈ h.ordinaryBall w c (s i)) :
    Tendsto (fun i => monomialValue I.field γ (I.inputAt E h (E.anchors.point (s i))) /
      monomialValue I.field γ (x i)) atTop (𝓝 1) := by
  let f := monomialValue I.field γ
  let z := I.inputAt E h ∘ E.anchors.point
  have zero : Tendsto (fun i => Real.log (f (z (s i))) - Real.log (f (x i))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ht.eventually (h.ordinaryBall_log_small hc jets lim pos moderate (half_pos hε)),
      close] with i hi hx
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    exact (hi _ hx).trans_lt (half_lt_self hε)
  have tend := zero.rexp
  rw [Real.exp_zero] at tend
  refine tend.congr fun i => ?_
  simp only [f, z, Function.comp_apply, monomialValue, Real.log_exp, Real.exp_sub]

#print axioms ordinaryBall_log_small
#print axioms monomial_ratio

end Hilbert16.CleanRoom.Endpoint.Earlier
