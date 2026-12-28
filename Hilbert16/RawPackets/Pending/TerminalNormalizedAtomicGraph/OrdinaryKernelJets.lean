import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
/-! # Ordinary analytic operations for extended independent kernel jets -/

set_option autoImplicit false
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

/-- A bounded kernel corner supplies ordinary analytic operations for every
retained new call and every requested derivative word, on its actual
independent arguments. The arguments converge strictly inside the selected
operation's ball and eventually lie in that same fixed ball.
Source: 10-terminal.tex:948–1029; 11-counting.tex:724–778,780–836. -/
theorem boundedKernelCorner_ordinary_jet_operations {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {R : KernelJetRewriting K words}
    {sequence : ℕ → Space (a + R.extra)} (C : BoundedKernelCorner R sequence) :
    ∀ j (word : List (Fin (R.call j).argumentCount)),
      ∃ op : BoundedAnalyticOperation (R.call j).argumentCount,
        op.center = (R.call j).arguments C.limit ∧
        (∀ x ∈ Metric.ball op.center op.radius ∩ (R.call j).primitive.kernel.domain,
          op.value x = independentJet word (R.call j).primitive.kernel.transfer x) ∧
        Tendsto (fun q => (R.call j).arguments (sequence q)) atTop (𝓝 op.center) ∧
        ∀ᶠ q in atTop, (R.call j).arguments (sequence q) ∈
          Metric.ball op.center op.radius := by
  intro j word
  obtain ⟨U, extension, hopen, hcontains, hanalytic, hid⟩ := C.primitive_extension j
  obtain ⟨op, hcenter, hidentity⟩ := terminal_extended_kernel_jet_operation
    (R.call j).primitive.kernel ((R.call j).arguments C.limit) U extension
      hopen hcontains hanalytic hid word
  have hcont : Continuous (R.call j).arguments :=
    continuous_pi fun i => continuous_apply ((R.call j).slot i)
  have hlim : Tendsto (fun q => (R.call j).arguments (sequence q)) atTop (𝓝 op.center) := by
    rw [hcenter]
    exact (hcont.tendsto C.limit).comp C.converges
  exact ⟨op, hcenter, hidentity, hlim,
    hlim.eventually (Metric.ball_mem_nhds _ op.radius_positive)⟩

end Hilbert16.RawPackets
