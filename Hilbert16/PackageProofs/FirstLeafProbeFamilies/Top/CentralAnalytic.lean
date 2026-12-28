import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceRegularity
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RootTargets.RootPacket
import Hilbert16.Separation.RateDefects
/-!
# Holomorphy of the actual central coupled piece

The central backgrounds are the original holomorphic root functions.
Free logarithms are holomorphic, and triangular recursion gives the same
property for every remaining central logarithm. Together with the actual
raw root, these functions make the central coupled piece holomorphic.
Source: 03-separation.tex:114–120,270–294; 04-calculus.tex:141–158,315–336.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual central band backgrounds are holomorphic at every point
of the original first-band room. -/
theorem probe_central_background_analyticAt (E : PacketEvaluation C T)
    (sign : Bool) (z : ℂ) (hz : z ∈ (T.geometry.room sign C.firstBand).domain) (i : Fin m) :
    AnalyticAt ℂ (fun w => (T.geometry.determination sign C.firstBand).background w i) z := by
  obtain ⟨W, r, hW, hzW, _, hlocal⟩ := (E.background sign C.firstBand i).locally_represented z hz
  have hrep : AnalyticAt ℂ ((C.background sign C.firstBand i).value r ∘ T.input) z :=
    (Hilbert16.PacketCalculus.first_background_analytic C sign i r
      (T.input z) (hlocal z ⟨hzW, hz⟩).1).comp
        (Hilbert16.RootTargets.packetInput_analytic
          (T.room_ordinary_range hz).1
          (T.geometry.path_domain sign C.firstBand hz))
  have hopen := hW.inter
    (Hilbert16.Separation.bandRoom_domain_isOpen (T.geometry.room sign C.firstBand))
  have hagree : (fun w => (T.geometry.determination sign C.firstBand).background w i) =ᶠ[𝓝 z]
      ((C.background sign C.firstBand i).value r ∘ T.input) := by
    filter_upwards [hopen.mem_nhds ⟨hzW, hz⟩] with w hw
    rw [← E.background_identity sign C.firstBand i w hw.2]
    simpa only [complexIndependentJet, Function.comp_apply] using (hlocal w hw).2 []
  exact hrep.congr hagree.symm

/-- All central logarithms are holomorphic, by recursion through their
strictly later triangular dependencies. -/
theorem probe_central_logarithm_analyticAt (E : PacketEvaluation C T)
    (sign : Bool) (z : ℂ) (hz : z ∈ (T.geometry.room sign C.firstBand).domain) (l : Fin m) :
    AnalyticAt ℂ ((T.geometry.determination sign C.firstBand).logarithm l) z := by
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      AnalyticAt ℂ ((T.geometry.determination sign C.firstBand).logarithm i) z := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨j, rfl⟩ := hi
        apply (analyticAt_pi_iff.mp
          (T.path.freeLog_analytic z (T.geometry.path_domain sign C.firstBand hz)) j).congr
        filter_upwards [(Hilbert16.Separation.bandRoom_domain_isOpen
          (T.geometry.room sign C.firstBand)).mem_nhds hz] with w hw
        exact ((T.geometry.determination sign C.firstBand).free_identity w
          (T.geometry.domain_inside sign C.firstBand hw) j).symm
      · have hsum : AnalyticAt ℂ (fun w =>
            ∑ j ∈ Finset.univ.filter (i < ·), (F.coefficient i j : ℂ) *
              Complex.exp ((T.geometry.determination sign C.firstBand).logarithm j w)) z := by
          apply Finset.analyticAt_fun_sum
          intro j hj
          have hij : i < j := (Finset.mem_filter.mp hj).2
          have hjlt : m - j.val < r := by have := j.isLt; omega
          exact analyticAt_const.mul (ih _ hjlt j rfl).cexp'
        have hfull := hsum.add (probe_central_background_analyticAt E sign z hz i)
        apply hfull.congr ?_
        filter_upwards [(Hilbert16.Separation.bandRoom_domain_isOpen
          (T.geometry.room sign C.firstBand)).mem_nhds hz] with w hw
        rw [(T.geometry.determination sign C.firstBand).dependency_identity w
          (T.geometry.domain_inside sign C.firstBand hw) i hi]
        rw [Hilbert16.PacketCalculus.triangular_sum]
        rfl
  exact aux (m - l.val) l rfl

/-- The actual raw root jet is holomorphic throughout its central room. -/
theorem probe_central_raw_analyticAt (E : PacketEvaluation C T)
    (sign : Bool) (z : ℂ) (hz : z ∈ (T.geometry.room sign C.firstBand).domain)
    (hraw : z ∈ E.domain sign (PacketLabel.root m)) :
    AnalyticAt ℂ ((E.raw sign (PacketLabel.root m)).jet []) z := by
  obtain ⟨W, r, hW, hzW, _, hlocal⟩ := (E.raw sign (PacketLabel.root m)).locally_represented z hraw
  have hrep : AnalyticAt ℂ ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) z :=
    (Hilbert16.PacketCalculus.raw_root_analytic C.toPacketAtlas sign r
      (T.input z) (hlocal z ⟨hzW, hraw⟩).1).comp
        (Hilbert16.RootTargets.packetInput_analytic
          (T.room_ordinary_range hz).1
          (T.geometry.path_domain sign C.firstBand hz))
  apply hrep.congr
  filter_upwards [(hW.inter (E.domain_open sign (PacketLabel.root m))).mem_nhds
    ⟨hzW, hraw⟩] with w hw
  simpa only [complexIndependentJet, Function.comp_apply] using ((hlocal w hw).2 []).symm

/-- The first piece is holomorphic where the first raw is represented.
Source: 03-separation.tex:114–120,270–294. -/
theorem probe_coupled_central_analytic (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign C.firstBand p ell)
      ((T.geometry.room sign C.firstBand).domain ∩
        E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)) :
    AnalyticOnNhd ℂ (V.jet []) ((T.geometry.room sign C.firstBand).domain ∩
        E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩) :=
  Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_root_analytic E sign p ell V

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
