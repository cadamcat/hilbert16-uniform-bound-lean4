import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootPacket
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.FirstBandLogAnalytic
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.TerminalBarrier
/-!
At the first band the actual retained rates are holomorphic on the coupled
domain, so their path defects vanish and the area Cauchy correction is zero.
Source: 03-separation.tex:117–120, 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/- Proof sketch. Unfold `fullCoupledRateCorrection`; it suffices that
`zeroExtendedPathDefect V (fullCoupledRate G i r) = 0` as a function, since then
the integrand of `areaCauchyTransform` is `0`. On the first-band room, the
backgrounds are analytic by `PacketCalculus.first_background_analytic`; the
free identities and triangular dependency identities then give analytic scales
by downward induction. On a coupled neighborhood the retained rate agrees with
that scale, so its path defect vanishes. -/
/-- The Cauchy correction of a first-band retained rate is zero.
Source: 03-separation.tex:117–120, 321–433. -/
theorem fullCoupledRateCorrection_eq_zero_of_firstBand {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) (i : ι) (ub : ℝ)
    (r : Fin m) (hr : p ≤ r) (z : ℂ) :
    fullCoupledRateCorrection G i ub r z = 0 := by
  have hpC : p = C.firstBand := Fin.ext (hp.trans C.firstBand_zero.symm)
  have hbackground (sign : Bool) {w : ℂ}
      (hw : w ∈ ((A.test i).geometry.room sign p).domain) (l : Fin m) :
      AnalyticAt ℂ (fun v => ((A.test i).geometry.determination sign p).background v l) w := by
    have hwC : w ∈ ((A.test i).geometry.room sign C.firstBand).domain := by
      simpa only [hpC] using hw
    obtain ⟨W, rep, hW, hwW, _, hlocal⟩ :=
      ((E i).background sign C.firstBand l).locally_represented w hwC
    have hopen : IsOpen (W ∩ ((A.test i).geometry.room sign C.firstBand).domain) :=
      hW.inter (bandRoom_domain_isOpen _)
    have hagreeC : (fun v => ((A.test i).geometry.determination sign C.firstBand).background v l) =ᶠ[𝓝 w]
        (fun v => (C.background sign C.firstBand l).value rep ((A.test i).input v)) := by
      filter_upwards [hopen.mem_nhds ⟨hwW, hwC⟩] with v hv
      rw [← (E i).background_identity sign C.firstBand l v hv.2]
      exact (hlocal v hv).2 []
    have hin : (A.test i).input w ∈ (C.background sign C.firstBand l).domain rep :=
      (hlocal w ⟨hwW, hwC⟩).1
    have hrootC := Hilbert16.PacketCalculus.first_background_analytic C sign l rep
      ((A.test i).input w) hin
    have hinput := Hilbert16.RootTargets.packetInput_analytic
      ((A.test i).room_ordinary_range hwC).1
      ((A.test i).geometry.path_domain sign C.firstBand hwC)
    have hroot := hrootC.comp hinput
    have hbackgroundC : AnalyticAt ℂ
        (fun v => ((A.test i).geometry.determination sign C.firstBand).background v l) w :=
      hroot.congr hagreeC.symm
    simpa only [← hpC] using hbackgroundC
  have hscaleAnalytic (sign : Bool) {w : ℂ}
      (hw : w ∈ ((A.test i).geometry.room sign p).domain) (l : Fin m) :
      AnalyticAt ℂ (((A.test i).geometry.determination sign p).scale l) w := by
    let D := (A.test i).geometry.determination sign p
    have hwD : w ∈ D.domain := (A.test i).geometry.domain_inside sign p hw
    have hpath : w ∈ (A.test i).path.domain := (A.test i).geometry.path_domain sign p hw
    have haux : ∀ q : ℕ, ∀ j : Fin m, m - j.val = q →
        AnalyticAt ℂ (D.scale j) w := by
      intro q
      induction q using Nat.strong_induction_on with
      | h q ih =>
        intro j hj
        by_cases hfree : j ∈ Set.range F.freeNode
        · obtain ⟨s, hs⟩ := hfree
          subst j
          have hlocal : D.scale (F.freeNode s) =ᶠ[𝓝 w]
              (fun v => Complex.exp ((A.test i).path.freeLog v s)) := by
            filter_upwards [D.domain_open.mem_nhds hwD] with v hv
            simp only [BandDetermination.scale, D.free_identity v hv s]
          have hfreeAnalytic : AnalyticAt ℂ
              (fun v => Complex.exp ((A.test i).path.freeLog v s)) w :=
            ((analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic w hpath) s).cexp)
          exact hfreeAnalytic.congr hlocal.symm
        · have hsum : AnalyticAt ℂ (fun v =>
              ∑ l ∈ Finset.univ.filter (j < ·),
                (F.coefficient j l : ℂ) * D.scale l v) w := by
            apply Finset.analyticAt_fun_sum
            intro l hl
            have hjl : j < l := (Finset.mem_filter.mp hl).2
            have hlt : m - l.val < q := by
              have := l.isLt
              omega
            exact analyticAt_const.mul (ih _ hlt l rfl)
          have hsumExp : AnalyticAt ℂ (fun v => Complex.exp
              ((∑ l ∈ Finset.univ.filter (j < ·),
                (F.coefficient j l : ℂ) * D.scale l v) + D.background v j)) w :=
            (hsum.add (hbackground sign hw j)).cexp
          have hlocal : D.scale j =ᶠ[𝓝 w] (fun v => Complex.exp
              ((∑ l ∈ Finset.univ.filter (j < ·),
                (F.coefficient j l : ℂ) * D.scale l v) + D.background v j)) := by
            filter_upwards [D.domain_open.mem_nhds hwD] with v hv
            calc
              D.scale j v = Complex.exp (D.logarithm j v) := rfl
              _ = Complex.exp ((∑ l, (F.coefficient j l : ℂ) *
                    Complex.exp (D.logarithm l v)) + D.background v j) := by
                rw [D.dependency_identity v hv j hfree]
              _ = Complex.exp ((∑ l ∈ Finset.univ.filter (j < ·),
                    (F.coefficient j l : ℂ) * D.scale l v) + D.background v j) := by
                rw [Hilbert16.PacketCalculus.triangular_sum j
                  (fun l => Complex.exp (D.logarithm l v))]
                rfl
          exact hsumExp.congr hlocal.symm
    exact haux (m - l.val) l rfl
  let V := fullCoupledDomain (A.test i).geometry p ∩ {w : ℂ | ub < w.re}
  have hV : IsOpen V := by
    exact (fullCoupledDomain_isOpen Q i).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hInterior (sign : Bool) {w : ℂ}
      (hw : w ∈ coupledDomain (A.test i).geometry sign p) :
      w ∈ coupledInterior (A.test i).geometry sign p p := by
    have hside := hw
    rw [Hilbert16.RootTargets.coupledDomain_eq_below_side
      (A.test i).geometry sign hp] at hside
    rw [Hilbert16.RootTargets.coupledInterior_root_eq_domain
      (A.test i).geometry sign hp]
    exact hside.1
  have hrate : DifferentiableOn ℂ (fullCoupledRate G i r) V := by
    intro w hw
    rcases hw.1 with ⟨sign, hsign⟩
    have hroom : w ∈ ((A.test i).geometry.room sign p).domain := by
      have hside := hsign
      rw [Hilbert16.RootTargets.coupledDomain_eq_below_side
        (A.test i).geometry sign hp] at hside
      exact hside.1
    have han : AnalyticAt ℂ
        (fun v => Complex.exp (((A.test i).geometry.determination sign p).logarithm r v)) w :=
      by
        change AnalyticAt ℂ (((A.test i).geometry.determination sign p).scale r) w
        exact hscaleAnalytic sign hroom r
    have hlocal : fullCoupledRate G i r =ᶠ[𝓝 w]
        (fun v => Complex.exp (((A.test i).geometry.determination sign p).logarithm r v)) := by
      filter_upwards [(Q.domains_open i sign).mem_nhds hsign] with v hv
      calc
        fullCoupledRate G i r v = (G.packet i sign).rate r v :=
          fullCoupledRate_eqOn Q i sign r hr hv
        _ = ((A.test i).geometry.determination sign p).scale r v :=
          (G.packet i sign).rate_piece p le_rfl r v hr (hInterior sign hv) hv
        _ = Complex.exp (((A.test i).geometry.determination sign p).logarithm r v) := rfl
    exact (han.differentiableAt.congr_of_eventuallyEq hlocal).differentiableWithinAt
  have hzero : zeroExtendedPathDefect V (fullCoupledRate G i r) = 0 := by
    funext w
    by_cases hw : w ∈ V
    · rw [zeroExtendedPathDefect, indicator_of_mem hw]
      exact pathDefect_eq_zero_of_differentiableAt
        ((hrate w hw).differentiableAt (hV.mem_nhds hw))
    · simp only [zeroExtendedPathDefect, indicator_of_notMem hw, Pi.zero_apply]
  simp [fullCoupledRateCorrection, V, hzero, areaCauchyTransform]

end Hilbert16.Separation
