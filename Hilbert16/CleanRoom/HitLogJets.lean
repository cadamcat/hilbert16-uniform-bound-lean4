import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagLogBound
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.StartComparison
/-! # Logarithmic derivatives on an ordinary ball at the hit

Start the triangular induction at the first scale of a moderate
monomial. Every scale at or below it has a logarithmic bound at
the center. The background derivative bounds propagate these
estimates over the whole ordinary ball at the same free inputs.
Source: `05-elimination.tex:120–131,156–173,283–302,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {w : ℕ → ℝ} (h : I.Earlier E)

theorem ordinaryBall_scales {c : ℝ} (hc : 0 < c)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {γ : Space I.m} (moderate : Factors.moderate γ
      (fun a => I.field.scale (I.inputAt E h (E.anchors.point a))) w)
    {order : ℕ} (one : 1 ≤ order) (l : Fin I.m) (nz : γ l ≠ 0) :
    LogJetBound (h.ordinaryBall w c) w order (fun y => I.field.core.realScaleFunction y l) := by
  classical
  let z := I.inputAt E h ∘ E.anchors.point
  let S := h.ordinaryBall w c
  have balls : ∀ᶠ i in atTop, Convex ℝ (S i) ∧ z i ∈ S i ∧ S i ⊆ ball (z i) (c * w i ^ 1) := by
    filter_upwards [pos] with i hi
    exact ⟨(convex_ball _ _).inter (frozenSlice_convex id z i),
      ⟨mem_ball_self (mul_pos hc (pow_pos hi _)), frozenSlice_anchor _ _ _⟩, inter_subset_left⟩
  let support := Finset.univ.filter (fun j => γ j ≠ 0)
  have hl : l ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nz⟩
  have ne : support.Nonempty := ⟨l, hl⟩
  let j := support.min' ne
  have hj : γ j ≠ 0 := (Finset.mem_filter.mp (support.min'_mem ne)).2
  have first : ∀ a, a < j → γ a = 0 := by
    intro a ha
    by_contra active
    exact ha.not_ge (support.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩))
  obtain ⟨hm, read⟩ := h.current
  have values : ∀ i j, I.field.scale (z i) j = E.anchors.flag.scale i (Fin.cast hm.symm j) := by
    intro i j
    have eq := read _ (E.anchors.admissible i) (Fin.cast hm.symm j)
    rw [Fin.cast_cast, Fin.cast_eq_self, RealPacketField.scale_eq_real E.field _
      (E.anchors.admissible i)] at eq
    exact eq.trans ((E.field.core.realScale_identity _ (E.anchors.admissible i) _).trans
      (E.anchors.flag_scale i _).symm)
  obtain ⟨B, hB, val⟩ := Factors.moderate.scales E.anchors.flag hm.symm values moderate pos j hj first
  have val' : ∀ᶠ i in atTop, ∀ a, j ≤ a →
      I.field.core.realScaleFunction (z i) a ≤ B * (1 + |Real.log (w i)|) := by
    filter_upwards [val] with i hv a ha
    rw [← RealPacketField.scale_eq_real I.field (z i) (h.inside _ (E.anchors.admissible i))]
    exact hv a ha
  exact LogJetBound.scales I.field.core j (h.ordinaryBall_inside lim c) pos lim le_rfl one
    balls hB val' (h.ordinaryBall_jets jets lim c _) l (support.min'_le _ hl)

theorem ordinaryBall_log {c : ℝ} (hc : 0 < c)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {γ : Space I.m} (moderate : Factors.moderate γ
      (fun a => I.field.scale (I.inputAt E h (E.anchors.point a))) w)
    {order : ℕ} (one : 1 ≤ order) :
    LogJetBound (h.ordinaryBall w c) w order (Real.log ∘ monomialValue I.field γ) ∧
    ∀ᶠ i in atTop, ∀ x ∈ h.ordinaryBall w c i,
      DifferentiableAt ℝ (Real.log ∘ monomialValue I.field γ) x := by
  let u := fun j y => I.field.core.realScaleFunction y j
  let g := fun x => ∑ j, (-γ j) * u j x
  have dom := h.ordinaryBall_inside lim c
  have sm : ContDiffOn ℝ ⊤ g I.field.core.realDomain :=
    ContDiffOn.sum fun j _ => contDiffOn_const.mul (LogJetBound.scale_smooth _ _)
  have eq : ∀ᶠ i in atTop, ∀ x ∈ h.ordinaryBall w c i, Real.log ∘ monomialValue I.field γ =ᶠ[𝓝 x] g := by
    filter_upwards [dom] with i hi x hx
    filter_upwards [I.field.core.realDomain_open.mem_nhds (hi hx)] with y hy
    simp only [Function.comp_apply, monomialValue, Real.log_exp, g, u,
      RealPacketField.scale_eq_real _ _ hy, neg_mul, Finset.sum_neg_distrib]
  constructor
  · refine LogJetBound.congr (f := g) ?_ eq
    refine LogJetBound.linear (fun j => -γ j) u ?_ ?_
    · filter_upwards [dom] with i hi x hx j
      exact ((LogJetBound.scale_smooth _ _).contDiffAt
        (I.field.core.realDomain_open.mem_nhds (hi hx))).of_le (by simp)
    · exact fun j nz => h.ordinaryBall_scales hc jets lim pos moderate one j (neg_ne_zero.mp nz)
  · filter_upwards [dom, eq] with i hi he x hx
    exact ((sm.contDiffAt (I.field.core.realDomain_open.mem_nhds (hi hx))).differentiableAt
      (by simp)).congr_of_eventuallyEq (he x hx)

#print axioms ordinaryBall_scales
#print axioms ordinaryBall_log

end Hilbert16.CleanRoom.Endpoint.Earlier
