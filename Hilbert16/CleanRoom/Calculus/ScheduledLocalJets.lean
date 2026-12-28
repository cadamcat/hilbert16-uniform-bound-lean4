import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.TerminalJets
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RateDefects
/-! # Local jets of the packet and the terminal coefficient

The ordinary coefficient is holomorphic on the projected room.
All its ambient jets have uniform bounds on the compact ordinary
box, including when the free coordinates increase without bound.
Only the raw jet contributes to the path defect of the difference.
Source: `04-calculus.tex:95–109,356–402,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {s : Bool} {j : Fin m} {z : ℂ}

def terminalJet (C : PacketCore Tag F n b) (T : PacketTest F n b R)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  complexIndependentJet w (ordinaryCoefficientExtension (C.coefficient true 0).value) (T.input z)

theorem terminalJet_bound (C : PacketCore Tag F n b)
    (room : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (w : List (ComplexDerivativeSlot (n + k))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : PacketTest F n b R) s j z,
      z ∈ (T.geometry.room s j).domain → ‖terminalJet C T w z‖ ≤ B := by
  obtain ⟨g, smooth, same⟩ := ScaleLoss.ordinary_jets (C.coefficient true 0).domain_open
    (C.coefficient true 0).analytic w
  obtain ⟨B, bound⟩ := R.ordinary.larger_compact_closure.exists_bound_of_continuousOn
    (smooth.continuousOn.mono room)
  refine ⟨max 0 B, le_max_left _ _, fun T s j z hz => ?_⟩
  have inside : Series.ordinaryPart n k (T.input z) ∈ closure R.ordinary.larger := by
    change (fun i => T.input z (Fin.castAdd k i)) ∈ closure R.ordinary.larger
    simp only [PacketTest.input, Fin.append_left]
    exact subset_closure (T.room_ordinary_range hz).2
  exact (congrArg norm (same (T.input z) (room inside))).le.trans
    ((bound _ inside).trans (le_max_right _ _))

theorem terminalJet_analytic (room : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (hz : z ∈ (T.geometry.room s j).domain) (w : List (ComplexDerivativeSlot (n + k))) :
    AnalyticAt ℂ (terminalJet C T w) z := by
  let π := Series.ordinaryPart n k
  let U := π ⁻¹' (C.coefficient true 0).domain
  have openU : IsOpen U := (C.coefficient true 0).domain_open.preimage π.continuous
  have analytic : AnalyticOnNhd ℂ (ordinaryCoefficientExtension (k := k) (C.coefficient true 0).value) U :=
    fun x hx => ((C.coefficient true 0).analytic (π x) hx).comp (π.analyticAt x)
  have inside : T.input z ∈ U := by
    change (fun i => T.input z (Fin.castAdd k i)) ∈ (C.coefficient true 0).domain
    simp only [PacketTest.input, Fin.append_left]
    exact room (subset_closure (T.room_ordinary_range hz).2)
  exact (analyticOnNhd_complexIndependentJet openU analytic w _ inside).comp
    (PacketTest.input_analyticAt T (T.room_ordinary_range hz).1 (T.geometry.path_domain s j hz))

theorem rawJet_smooth (E : PacketEvaluation C T) (hz : z ∈ (T.geometry.room s j).domain)
    (read : z ∈ E.domain s ⟨j.castSucc, 0⟩) (w : List (ComplexDerivativeSlot (n + k))) :
    ContDiffAt ℝ 1 ((E.raw s ⟨j.castSucc, 0⟩).jet w) z := by
  let F := C.raw s ⟨j.castSucc, 0⟩
  obtain ⟨U, r, openU, mem, _, same⟩ := (E.raw s ⟨j.castSucc, 0⟩).locally_represented z read
  have jets := (smooth_jet_contDiffOn _ _ (F.domain_open r) (F.smooth r) w).contDiffAt
    ((F.domain_open r).mem_nhds (same z ⟨mem, read⟩).1)
  have input := PacketTest.input_analyticAt T (T.room_ordinary_range hz).1 (T.geometry.path_domain s j hz)
  refine ((jets.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp z
    (input.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [openU.mem_nhds mem, (E.domain_open s _).mem_nhds read] with y hU hy
  exact (same y ⟨hU, hy⟩).2 w

def jetError (E : PacketEvaluation C T) (s : Bool) (j : Fin m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (E.raw s ⟨j.castSucc, 0⟩).jet w z - terminalJet C T w z

theorem jetError_regular (E : PacketEvaluation C T)
    (room : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (hz : z ∈ (T.geometry.room s j).domain) (read : z ∈ E.domain s ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    ContDiffAt ℝ 1 (jetError E s j w) z ∧
      pathDefect (jetError E s j w) z = pathDefect ((E.raw s ⟨j.castSucc, 0⟩).jet w) z := by
  have raw := rawJet_smooth E hz read w
  have term := terminalJet_analytic room hz w
  refine ⟨raw.sub (term.contDiffAt.restrict_scalars ℝ), ?_⟩
  have df := raw.differentiableAt (by simp)
  have dg := term.differentiableAt.restrictScalars ℝ
  have zero := pathDefect_eq_zero_of_differentiableAt term.differentiableAt
  unfold jetError
  simp only [pathDefect, fderiv_fun_sub df dg, ContinuousLinearMap.sub_apply] at zero ⊢
  linear_combination -zero

#print axioms terminalJet_bound
#print axioms jetError_regular

end Hilbert16.CleanRoom.Route
