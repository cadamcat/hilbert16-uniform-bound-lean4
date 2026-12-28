import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceValues
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.RootTargets.RootPacket
/-!
# Real regularity of the actual coupled band pieces

The actual raw zeroth jet is locally a smooth representative composed
with the packet input. Each band scale is smooth as well. The exact
scalar piece formula then gives real continuous differentiability on
the whole original band, for any actual formula evaluation.
Source: 03-separation.tex:114–120,270–294; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- An actual raw zeroth jet is real continuously differentiable wherever
its input and its retained representative are defined. -/
theorem leaf_raw_zeroth_contDiffAt (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (j : Fin m) (z : ℂ)
    (hroom : z ∈ (T.geometry.room sign j).domain) (hraw : z ∈ E.domain sign α) :
    ContDiffAt ℝ 1 ((E.raw sign α).jet []) z := by
  obtain ⟨W, r, hW, hzW, _, hlocal⟩ := (E.raw sign α).locally_represented z hraw
  have hin := (hlocal z ⟨hzW, hraw⟩).1
  have hinput : ContDiffAt ℝ 1 T.input z :=
    ((Hilbert16.RootTargets.packetInput_analytic
      (T.room_ordinary_range hroom).1
      (T.geometry.path_domain sign j hroom)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hrep : ContDiffAt ℝ 1 ((C.raw sign α).value r) (T.input z) :=
    (((C.raw sign α).smooth r).of_le (by simp)).contDiffAt
      (((C.raw sign α).domain_open r).mem_nhds hin)
  refine (hrep.comp z hinput).congr_of_eventuallyEq ?_
  filter_upwards [(hW.inter (E.domain_open sign α)).mem_nhds ⟨hzW, hraw⟩] with w hw
  simpa only [complexIndependentJet, Function.comp_apply] using (hlocal w hw).2 []

private theorem band_scale_contDiffAt (sign : Bool) (j l : Fin m)
    (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    ContDiffAt ℝ 1 ((T.geometry.determination sign j).scale l) z := by
  have hinside := T.geometry.domain_inside sign j hz
  have hlog : ContDiffAt ℝ 1 ((T.geometry.determination sign j).logarithm l) z :=
    (((T.geometry.determination sign j).logarithm_smooth l).of_le (by simp)).contDiffAt
      ((T.geometry.determination sign j).domain_open.mem_nhds hinside)
  exact (Complex.contDiff_exp.contDiffAt).comp z hlog

/-- The raw prefix and logarithms are smooth on their common open
domain. Source: 03-separation.tex:115–147,270–294. -/
theorem leaf_coupled_piece_contDiffOn (E : PacketEvaluation C T) (sign : Bool)
    (j p : Fin m) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ContDiffOn ℝ 1 (V.jet []) ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :=
  Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn E sign j p ell V

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
