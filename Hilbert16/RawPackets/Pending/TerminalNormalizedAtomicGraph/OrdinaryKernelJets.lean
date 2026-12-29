import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
/-! # Ordinary analytic operations for extended independent kernel jets -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- On an open extension room, the independent old jets are represented by
bounded analytic operations centered at the same limiting arguments. The
jet identity is established on the independent old domain, before any
argument graph is substituted.
Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,780–836. -/
theorem terminal_extended_kernel_jet_operation {a : ℕ} (K : ScalarKernel a)
    (limit : Space a) (U : Set (Space a)) (extension : Space a → ℝ)
    (open_room : IsOpen U) (contains : limit ∈ U)
    (analytic : AnalyticOnNhd ℝ extension U)
    (identity : EqOn extension K.transfer (U ∩ K.domain))
    (word : List (Fin a)) :
    ∃ op : BoundedAnalyticOperation a,
      op.center = limit ∧
      ∀ x ∈ Metric.ball op.center op.radius ∩ K.domain,
        op.value x = independentJet word K.transfer x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp open_room limit contains
  have hjet := Hilbert16.Graphs.independentJet_analyticOnNhd open_room word extension analytic
  let op : BoundedAnalyticOperation a := {
    center := limit
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := independentJet word extension
    analytic := hjet.mono fun x hx => hball (by
      apply Metric.mem_ball.mpr
      have hx' := Metric.mem_ball.mp hx
      change dist x limit < 2 * (r / 4) at hx'
      linarith) }
  refine ⟨op, rfl, ?_⟩
  intro x hx
  have hxU : x ∈ U := hball (by
    apply Metric.mem_ball.mpr
    have hx' := Metric.mem_ball.mp hx.1
    change dist x limit < r / 4 at hx'
    linarith)
  have heq : extension =ᶠ[𝓝 x] K.transfer := by
    filter_upwards [(open_room.inter K.domain_open).mem_nhds ⟨hxU, hx.2⟩] with y hy
    exact identity hy
  exact Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word extension K.transfer x heq

end Hilbert16.RawPackets
