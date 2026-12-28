import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
import Hilbert16.Separation.RateDefects
/-!
# Holomorphy of the actual central piece

The first-band raw function and its backgrounds are holomorphic. The
triangular logarithm identities give holomorphic logarithms, and the actual
empty formula jet is their normalized holomorphic product.
Source: 03-separation.tex:114–120,270–294; 04-calculus.tex:141–158,315–336.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Central-band determination logarithms are holomorphic on the room: the
central backgrounds are actual holomorphic roots, free logarithms are
holomorphic, and the triangular flag equations involve only strictly later
indices. Source: 03-separation.tex:117–120; 04-calculus.tex:141–158,315–336. -/
theorem central_logarithm_analyticAt (E : PacketEvaluation C T) (sign : Bool)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain) (l : Fin m) :
    AnalyticAt ℂ ((T.geometry.determination sign C.firstBand).logarithm l) z := by
  have hbackground : ∀ i : Fin m, AnalyticAt ℂ
      (fun w => (T.geometry.determination sign C.firstBand).background w i) z := by
    intro i
    obtain ⟨W, r, hW, hzW, -, hlocal⟩ :=
      (E.background sign C.firstBand i).locally_represented z hz
    have hrep : AnalyticAt ℂ
        ((C.background sign C.firstBand i).value r ∘ T.input) z := by
      apply (Hilbert16.PacketCalculus.first_background_analytic C sign i r
        (T.input z) (hlocal z ⟨hzW, hz⟩).1).comp
      exact Hilbert16.RootTargets.packetInput_analytic
        (T.room_ordinary_range hz).1
        (T.geometry.path_domain sign C.firstBand hz)
    have hopen : IsOpen (W ∩ (T.geometry.room sign C.firstBand).domain) :=
      hW.inter (Hilbert16.Separation.bandRoom_domain_isOpen (T.geometry.room sign C.firstBand))
    have hagree : (fun w => (T.geometry.determination sign C.firstBand).background w i) =ᶠ[𝓝 z]
        ((C.background sign C.firstBand i).value r ∘ T.input) := by
      filter_upwards [hopen.mem_nhds ⟨hzW, hz⟩] with w hw
      rw [← E.background_identity sign C.firstBand i w hw.2]
      simpa only [complexIndependentJet, Function.comp_apply] using
        (hlocal w hw).2 []
    exact hrep.congr hagree.symm
  have hlogs : ∀ i : Fin m, AnalyticAt ℂ
      ((T.geometry.determination sign C.firstBand).logarithm i) z := by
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
          filter_upwards [(Hilbert16.Separation.bandRoom_domain_isOpen (T.geometry.room sign C.firstBand)).mem_nhds hz] with w hw
          exact ((T.geometry.determination sign C.firstBand).free_identity w
            (T.geometry.domain_inside sign C.firstBand hw) j).symm
        · have hsum : AnalyticAt ℂ (fun w =>
              ∑ j ∈ Finset.univ.filter (i < ·),
                (F.coefficient i j : ℂ) *
                  Complex.exp ((T.geometry.determination sign C.firstBand).logarithm j w)) z := by
            apply Finset.analyticAt_fun_sum
            intro j hj
            have hij : i < j := (Finset.mem_filter.mp hj).2
            have hjlt : m - j.val < r := by have := j.isLt; omega
            exact analyticAt_const.mul (ih _ hjlt j rfl).cexp'
          have hsumBG := hsum.add (hbackground i)
          apply hsumBG.congr ?_
          filter_upwards [(Hilbert16.Separation.bandRoom_domain_isOpen (T.geometry.room sign C.firstBand)).mem_nhds hz] with w hw
          rw [(T.geometry.determination sign C.firstBand).dependency_identity w
            (T.geometry.domain_inside sign C.firstBand hw) i hi]
          rw [Hilbert16.PacketCalculus.triangular_sum]
          rfl
    intro i
    exact aux (m - i.val) i rfl
  exact hlogs l

/-- The undifferentiated raw root jet is holomorphic at every point of the
central room covered by its evaluation domain. -/
theorem central_rawRoot_jet_analyticAt (E : PacketEvaluation C T) (sign : Bool)
    (hraw : (T.geometry.room sign C.firstBand).domain ⊆
      E.domain sign (PacketLabel.root m))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain) :
    AnalyticAt ℂ ((E.raw sign (PacketLabel.root m)).jet []) z := by
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    (E.raw sign (PacketLabel.root m)).locally_represented z (hraw hz)
  have hin : T.input z ∈ (C.raw sign (PacketLabel.root m)).domain r :=
    (hloc z ⟨hzW, hraw hz⟩).1
  have hrep : AnalyticAt ℂ ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) z :=
    ((Hilbert16.PacketCalculus.raw_root_analytic C.toPacketAtlas sign r (T.input z) hin).comp
      (Hilbert16.RootTargets.packetInput_analytic
        (T.room_ordinary_range hz).1
        (T.geometry.path_domain sign C.firstBand hz)))
  have hagree : (E.raw sign (PacketLabel.root m)).jet [] =ᶠ[𝓝 z]
      ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) := by
    filter_upwards [(hW.inter (Hilbert16.Separation.bandRoom_domain_isOpen (T.geometry.room sign C.firstBand))).mem_nhds ⟨hzW, hz⟩] with w hw
    exact (hloc w ⟨hw.1, hraw hw.2⟩).2 []
  exact hrep.congr hagree.symm

/-- The undifferentiated raw root jet is holomorphic at every point of the central room where its
evaluation represents it. Source: 03-separation.tex:114–120,270–294. -/
theorem central_rawRoot_jet_analyticAt_of_mem (E : PacketEvaluation C T) (sign : Bool)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain)
    (hzD : z ∈ E.domain sign (PacketLabel.root m)) :
    AnalyticAt ℂ ((E.raw sign (PacketLabel.root m)).jet []) z := by
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    (E.raw sign (PacketLabel.root m)).locally_represented z hzD
  have hin : T.input z ∈ (C.raw sign (PacketLabel.root m)).domain r :=
    (hloc z ⟨hzW, hzD⟩).1
  have hrep : AnalyticAt ℂ ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) z :=
    ((Hilbert16.PacketCalculus.raw_root_analytic C.toPacketAtlas sign r (T.input z) hin).comp
      (Hilbert16.RootTargets.packetInput_analytic
        (T.room_ordinary_range hz).1
        (T.geometry.path_domain sign C.firstBand hz)))
  have hagree : (E.raw sign (PacketLabel.root m)).jet [] =ᶠ[𝓝 z]
      ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) := by
    filter_upwards [(hW.inter (E.domain_open sign (PacketLabel.root m))).mem_nhds ⟨hzW, hzD⟩]
      with w hw
    exact (hloc w hw).2 []
  exact hrep.congr hagree.symm


theorem coupledPiece_root_analytic (E : PacketEvaluation C T) (sign : Bool) (p : Fin m)
    (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign C.firstBand p ell)
      ((T.geometry.room sign C.firstBand).domain ∩
        E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)) :
    AnalyticOnNhd ℂ (V.jet [])
      ((T.geometry.room sign C.firstBand).domain ∩
        E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩) := by
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m :=
    Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell
  have hDopen : IsOpen ((T.geometry.room sign C.firstBand).domain ∩
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩) :=
    (Hilbert16.Separation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
  have hrawdomLabel : (T.geometry.room sign C.firstBand).domain ∩
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ ⊆
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ :=
    fun _ hw => hw.2
  have hrawdom : (T.geometry.room sign C.firstBand).domain ∩
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ ⊆
      E.domain sign (PacketLabel.root m) := by
    rw [← hlabel]
    exact hrawdomLabel
  have hpoint : ∀ w ∈ (T.geometry.room sign C.firstBand).domain ∩
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩,
      V.jet [] w = (E.raw sign (PacketLabel.root m)).jet [] w *
        Complex.exp (∑ i, Complex.ofReal
          (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
          Complex.exp ((T.geometry.determination sign C.firstBand).logarithm i w)) := by
    intro w hw
    obtain ⟨W, v, -, hzin, hrep, -, hjet⟩ := V.local_formula w hw
    have hrawval : v (PacketAtom.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
        (T.input w) =
        (E.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).jet [] w := by
      obtain ⟨rraw, htagr, hWraw, heqr⟩ :=
        hrep (PacketAtom.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
          (by rw [Hilbert16.RootTargets.coupledFormula_atoms]; simp)
      simp only [PacketAtom.function, PacketAtom.evaluation] at htagr hWraw heqr
      obtain ⟨W', r', hW'open, hwW', htag', hloc'⟩ :=
        LiftedEvaluation.locally_represented
          (E.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩) w
          (hrawdomLabel hw)
      have hvin : T.input w ∈
          (C.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).domain rraw :=
        hWraw hzin
      have hin' : T.input w ∈
          (C.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).domain r' :=
        (hloc' w ⟨hwW', hrawdomLabel hw⟩).1
      have hov := (C.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).overlap
        rraw r' (htagr.trans htag'.symm) ⟨hvin, hin'⟩
      exact (heqr hzin).trans
        (hov.trans ((hloc' w ⟨hwW', hrawdomLabel hw⟩).2 []).symm)
    have hlogval : ∀ i : Fin m,
        v (PacketAtom.logarithm sign C.firstBand i) (T.input w) =
          (T.geometry.determination sign C.firstBand).logarithm i w := by
      intro i
      obtain ⟨rlog, htagl, hWlog, heql⟩ :=
        hrep (PacketAtom.logarithm sign C.firstBand i)
          (by
            rw [Hilbert16.RootTargets.coupledFormula_atoms, List.mem_cons]
            refine Or.inr ?_
            rw [List.mem_flatten]
            exact ⟨[PacketAtom.logarithm sign C.firstBand i], by
              simp [List.mem_ofFn], by simp⟩)
      simp only [PacketAtom.function, PacketAtom.evaluation] at htagl hWlog heql
      obtain ⟨W'', r'', hW''open, hwW'', htag'', hloc''⟩ :=
        (E.logarithm sign C.firstBand i).locally_represented w hw.1
      have hvin : T.input w ∈ (C.logarithm sign C.firstBand i).domain rlog := hWlog hzin
      have hin'' : T.input w ∈ (C.logarithm sign C.firstBand i).domain r'' :=
        (hloc'' w ⟨hwW'', hw.1⟩).1
      have hov := (C.logarithm sign C.firstBand i).overlap rlog r''
        (htagl.trans htag''.symm) ⟨hvin, hin''⟩
      rw [← E.logarithm_identity sign C.firstBand i w hw.1]
      exact (heql hzin).trans
        (hov.trans ((hloc'' w ⟨hwW'', hw.1⟩).2 []).symm)
    have h0 : V.jet [] w = (coupledFormula sign C.firstBand p ell).eval v (T.input w) := by
      simpa only [complexIndependentJet] using hjet []
    rw [h0]
    unfold coupledFormula
    simp only [PacketFormula.eval, Hilbert16.PacketCalculus.normalization_eval]
    rw [hrawval, hlabel]
    simp only [hlogval]
  intro z hz
  have hsumAn : AnalyticAt ℂ (fun w => ∑ i,
      Complex.ofReal (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination sign C.firstBand).logarithm i w)) z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul ((central_logarithm_analyticAt E sign hz.1 i).cexp')
  refine ((central_rawRoot_jet_analyticAt_of_mem E sign hz.1 (hrawdom hz)).mul
    hsumAn.cexp').congr ?_
  filter_upwards [hDopen.mem_nhds hz] with w hw
  exact (hpoint w hw).symm

end Hilbert16.PackageProofs.TerminalIsolation
