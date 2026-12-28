import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# Holomorphic terminal coordinates and the actual retained rate

The free logarithm and its exponential remain holomorphic across the full
closure of a far-starting good slab. Every original coupled determination,
including an interpolation at an earlier seam, has exactly that rate.
Source: 02-flags.tex:33–49,581–634; 03-separation.tex:450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem terminalGoodSlab_freeLog_regular (geometry : AngularGeometry P) (p : Fin m)
    (lf : Fin k) {left : ℝ} (hleft : geometry.commonStart < left) :
    DiffContOnCl ℂ (fun z => P.freeLog z lf) (terminalGoodSlab geometry p left) ∧
      DiffContOnCl ℂ (fun z => Complex.exp (P.freeLog z lf))
        (terminalGoodSlab geometry p left) := by
  have hL : ∀ z ∈ closure (terminalGoodSlab geometry p left),
      DifferentiableAt ℂ (fun w => P.freeLog w lf) z := by
    intro z hz
    have hpath := (terminalGoodSlab_closure_coverage geometry p hleft hz).2.2.2.1
    exact (analyticAt_pi_iff.mp (P.freeLog_analytic z hpath) lf).differentiableAt
  have hlog : DiffContOnCl ℂ (fun z => P.freeLog z lf) (terminalGoodSlab geometry p left) :=
    ⟨fun z hz => (hL z (subset_closure hz)).differentiableWithinAt,
      fun z hz => (hL z hz).continuousAt.continuousWithinAt⟩
  exact ⟨hlog, Complex.differentiable_exp.comp_diffContOnCl hlog⟩

theorem terminal_referenceLog_strictMonoOn (geometry : AngularGeometry P) (p : Fin m) :
    StrictMonoOn (P.referenceLog p) (Ioi geometry.commonStart) := by
  have hd (u : ℝ) : HasDerivAt (P.referenceLog p) (P.rate p u) u :=
    ((P.referenceLog_smooth p).differentiable (by simp)).differentiableAt.hasDerivAt
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hd u).deriv]
  exact geometry.rates_positive true p u (by rw [geometry.common_start]; exact hu)

theorem terminal_enteringExceptional_nonneg (P : FreePath F) (p : Fin m) :
    0 ≤ P.enteringExceptional p := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ x hx])
  · exact le_rfl

theorem terminal_collar_subset_fringe {sign : Bool} (B : BandRoom sign) :
    B.collar ⊆ B.fringe := by
  intro z hz
  refine ⟨hz.1, ?_, ?_⟩
  · linarith [(abs_lt.mp hz.2).1]
  · have horder := B.ordered z.re hz.1.1
    have hwidth := B.side_positive z.re hz.1.1
    linarith [(abs_lt.mp hz.2).2, horder.2.1]

theorem terminal_rate_eq_freeLog {Tag : Type} {n : ℕ} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool}
    {p : Fin m} {ell : Space m} {H : RateThreshold m}
    (packet : CoupledPacket E sign p ell H) (lf : Fin k)
    (hlf : F.freeNode lf = p) {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p) :
    packet.rate p z = Complex.exp (T.path.freeLog z lf) := by
  rcases packet.cover z hz with ⟨j, hj, hclosed⟩ | ⟨j, hj, hcollar⟩
  · have heq := (packet.closed_rate_local j hj p z le_rfl hclosed hz).eq_of_nhds
    rw [heq, terminal_scale_eq_free T.geometry hlf sign j hclosed.1]
  · have hnext : j.val + 1 < m := by omega
    have hnextRoom := T.geometry.fringe_overlap sign j hnext
      (terminal_collar_subset_fringe _ hcollar)
    rw [packet.rate_interpolation j hj p z le_rfl hcollar hz,
      terminal_scale_eq_free T.geometry hlf sign j hcollar.1,
      terminal_scale_eq_free T.geometry hlf sign ⟨j.val + 1, hnext⟩ hnextRoom]
    ring

end Hilbert16.PackageProofs.TerminalIsolation
