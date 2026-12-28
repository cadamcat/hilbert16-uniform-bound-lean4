import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The horizontal phase of the solved determinations from the growth of the old logarithm

Near a point where the solved logarithm of a band is the pulled logarithm read along the input of a test, its first
derivative is that of one representative along the input. When the representative grows at the input, the derivative is
at most the growth times a bound of the derivative of the input in the directions which are not early. The ordinary
directions of the input have the derivative of the ordinary test, and the free directions of the later nodes have the
horizontal jets of the free path, which the geometry of the test bounds by an exponential of the reference logarithms.
Source: `02-flags.tex:352–364,401–407`; `04-calculus.tex:110–127,407–447,944–963`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.FlagContours (atHeight_re signedHeight_atHeight atHeight_signedHeight)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Near a point where the solved logarithm of a band is the pulled logarithm along the input of a test, and the pulled
logarithm grows at the input, its horizontal derivative is at most the growth times a bound of the derivative of the
input in the directions which are not early. Source: `04-calculus.tex:110–127,407–447,944–963`. -/
theorem solvedLog_fderiv_le {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {sign : Bool} {j : Fin m}
    {τ : PathLift Tag k} {z : ℂ} {Kg D f : ℝ} (Kg0 : 0 ≤ Kg) (D0 : 0 ≤ D)
    (near : ∀ᶠ w in 𝓝 z, liftedTagValue (solvedLogarithms G sign j j) τ (T.input w) =
      (solvedDetermination G T sign j).logarithm j w)
    (inDomain : T.input z ∈ liftedTagDomain (solvedLogarithms G sign j j) τ)
    (grow : ∀ r : RepresentativeAt (solvedLogarithms G sign j j) τ (T.input z),
      GrowthAt F ((solvedLogarithms G sign j j).value r.representative) (T.input z) j Kg f)
    (hT : DifferentiableAt ℝ T.input z)
    (late : ∀ c : Fin (n + k), (∀ l, c = Fin.natAdd n l → j ≤ F.freeNode l) → ‖fderiv ℝ T.input z 1 c‖ ≤ D) :
    ‖fderiv ℝ (fun w => (solvedDetermination G T sign j).logarithm j w) z 1‖ ≤ Kg * Real.exp (Kg * f) * D := by
  obtain ⟨r, hr, hx⟩ := inDomain
  let R : RepresentativeAt (solvedLogarithms G sign j j) τ (T.input z) := ⟨r, hx, hr⟩
  have along := (grow R).along Kg0 hT D0 1 late
  have represented : ∀ᶠ w in 𝓝 z, liftedTagValue (solvedLogarithms G sign j j) τ (T.input w) =
      (solvedLogarithms G sign j j).value r (T.input w) :=
    Filter.Tendsto.eventually hT.continuousAt (liftedTagValue_eventually (solvedLogarithms G sign j j) hr hx)
  have same : (fun w => (solvedDetermination G T sign j).logarithm j w) =ᶠ[𝓝 z]
      fun w => (solvedLogarithms G sign j j).value r (T.input w) := by
    filter_upwards [near, represented] with w h₁ h₂
    rw [← h₁, h₂]
  rw [same.fderiv_eq]
  exact along

/-- The derivative of a holomorphic function along the horizontal line through a point is its complex derivative. -/
theorem realJet_one_horizontal {g : ℂ → ℂ} {g' : ℂ} {z : ℂ} (hg : HasDerivAt g g' z) :
    realJet 1 (fun s : ℝ => g ((s : ℂ) + Complex.I * z.im)) z.re = g' := by
  have shifted : HasDerivAt (fun w => g (w + Complex.I * z.im)) g' (z.re : ℂ) := by
    have e : (z.re : ℂ) + Complex.I * z.im = z := vertical_line_eq z
    exact HasDerivAt.comp_add_const (z.re : ℂ) (Complex.I * z.im) (by rw [e]; exact hg)
  have real : HasDerivAt (fun s : ℝ => g ((s : ℂ) + Complex.I * z.im)) g' z.re := shifted.comp_ofReal
  simp only [realJet, Function.iterate_one]
  exact real.deriv

/-- The derivative of the input of a test in a direction which is not early: the ordinary directions have the
derivative of the ordinary test, the free directions of the later nodes the horizontal jets of the free path.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57,110–127`. -/
theorem input_late_le {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ (T.geometry.room sign j).domain) (one : 1 ≤ T.geometry.jetOrder) {D₀ : ℝ}
    (ordinary : ‖deriv T.ordinary.value z‖ ≤ D₀)
    (ordered : ∀ l, j ≤ F.freeNode l → T.path.referenceLog (F.freeNode l) z.re ≤ T.path.referenceLog j z.re) :
    DifferentiableAt ℝ T.input z ∧ ∀ c : Fin (n + k), (∀ l, c = Fin.natAdd n l → j ≤ F.freeNode l) →
      ‖fderiv ℝ T.input z 1 c‖ ≤ max D₀ (Real.exp (T.geometry.constant * T.path.referenceLog j z.re)) := by
  have inOrd : z ∈ T.ordinary.domain := (T.room_ordinary_range inside).1
  have inPath : z ∈ T.path.domain := T.geometry.path_domain sign j inside
  have hO : HasDerivAt T.ordinary.value (deriv T.ordinary.value z) z :=
    (T.ordinary.holomorphic z inOrd).differentiableAt.hasDerivAt
  have hL : ∀ l, HasDerivAt (fun w => Complex.exp (T.path.freeLog w l))
      (deriv (fun w => Complex.exp (T.path.freeLog w l)) z) z := fun l =>
    ((analyticAt_cexp.comp ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z inPath)) l)).differentiableAt).hasDerivAt
  have hI : HasDerivAt T.input (Fin.append (deriv T.ordinary.value z)
      fun l => deriv (fun w => Complex.exp (T.path.freeLog w l)) z) z := by
    refine hasDerivAt_pi.mpr fun c => ?_
    refine Fin.addCases (fun a => ?_) (fun l => ?_) c
    · simp only [PacketTest.input, Fin.append_left]
      exact hasDerivAt_pi.mp hO a
    · simp only [PacketTest.input, Fin.append_right]
      exact hL l
  have realI : fderiv ℝ T.input z 1 = Fin.append (deriv T.ordinary.value z)
      fun l => deriv (fun w => Complex.exp (T.path.freeLog w l)) z := by
    rw [(hI.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  refine ⟨(hI.hasFDerivAt.restrictScalars ℝ).differentiableAt, fun c late => ?_⟩
  rw [realI]
  revert late
  refine Fin.addCases (fun a => ?_) (fun l => ?_) c
  · intro _
    simp only [Fin.append_left]
    exact (norm_le_pi_norm _ a).trans (ordinary.trans (le_max_left _ _))
  · intro late
    simp only [Fin.append_right]
    have kept : j ≤ F.freeNode l := late l rfl
    have jet := T.geometry.free_path_jets sign j l 1 z kept one inside
    rw [realJet_one_horizontal (hL l)] at jet
    refine jet.trans (le_trans ?_ (le_max_right _ _))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ordered l kept) T.geometry.constant_positive.le)

/-- At the far upward points of the usable band of a test where the solved logarithm is the pulled logarithm and the
pulled logarithm grows with one constant, the horizontal phase of the solved determination is at most an exponential
of the reference logarithm, with constants of the test. On the side of the band the phase is the limit of the phase
just below. Source: `02-flags.tex:352–364,401–407`; `04-calculus.tex:110–127,407–447,944–963`. -/
theorem solvedLog_horizontal_upward {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {sign : Bool} {j : Fin m}
    {τ : PathLift Tag k} {s Kg Dord : ℝ} (Kg0 : 0 ≤ Kg) (one : 1 ≤ T.geometry.jetOrder)
    (ordinary : ∀ w, w ∈ (T.geometry.room sign j).domain → ‖deriv T.ordinary.value w‖ ≤ Dord)
    (logs : ∀ w, s < w.re → w ∈ usablePacketBand T sign j → 0 < signedHeight sign w →
      w ∈ (solvedDetermination G T sign j).domain ∧
      T.input w ∈ liftedTagDomain (solvedLogarithms G sign j j) τ ∧
        liftedTagValue (solvedLogarithms G sign j j) τ (T.input w) = (solvedDetermination G T sign j).logarithm j w)
    (grow : ∀ w, s < w.re → w ∈ usablePacketBand T sign j → 0 < signedHeight sign w →
      ∀ r : RepresentativeAt (solvedLogarithms G sign j j) τ (T.input w),
        GrowthAt F ((solvedLogarithms G sign j j).value r.representative) (T.input w) j Kg
          (T.path.referenceLog j w.re)) :
    ∃ b' U : ℝ, ∀ z : ℂ, s < z.re → z ∈ usablePacketBand T sign j → 0 < signedHeight sign z → U < z.re →
      |fderiv ℝ (fun w => ((solvedDetermination G T sign j).logarithm j w).im) z 1| ≤
        Real.exp (b' * T.path.referenceLog j z.re) := by
  -- the later free nodes have smaller reference logarithms far out
  have orderedEv : ∀ᶠ v in atTop, ∀ l, j ≤ F.freeNode l →
      T.path.referenceLog (F.freeNode l) v ≤ T.path.referenceLog j v := by
    refine Filter.eventually_all.mpr fun l => ?_
    by_cases jl : j < F.freeNode l
    · filter_upwards [(T.geometry.gap_diverges j (F.freeNode l) jl).eventually (eventually_ge_atTop 0)] with v hv _
      linarith
    · exact Filter.Eventually.of_forall fun v kept => by
        rw [le_antisymm (not_lt.mp jl) kept]
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp orderedEv
  let D₀ : ℝ := max Dord 0
  have D₀0 : 0 ≤ D₀ := le_max_right _ _
  let c : ℝ := T.geometry.constant
  have c0 : 0 ≤ c := T.geometry.constant_positive.le
  let D := solvedDetermination G T sign j
  -- the open set of the strict upward points of the band
  let O : Set ℂ := {w | s < w.re ∧ w ∈ (T.geometry.room sign j).domain ∧ 0 < signedHeight sign w ∧
    signedHeight sign w < (T.geometry.room sign j).side w.re}
  have heightCont : Continuous fun w : ℂ => signedHeight sign w := by
    unfold signedHeight
    fun_prop
  have openO : IsOpen O := by
    refine (isOpen_lt continuous_const Complex.continuous_re).inter
      ((T.geometry.room sign j).isOpen_domain.inter ((isOpen_lt continuous_const heightCont).inter ?_))
    exact isOpen_lt heightCont ((T.geometry.room sign j).continuous_side.comp Complex.continuous_re)
  have usableO {w : ℂ} (hw : w ∈ O) : w ∈ usablePacketBand T sign j := ⟨hw.2.1, hw.2.2.2.le⟩
  -- the imaginary part of the derivative
  have imPart {z : ℂ} (inDom : z ∈ D.domain) :
      fderiv ℝ (fun w => (D.logarithm j w).im) z 1 = (fderiv ℝ (fun w => D.logarithm j w) z 1).im := by
    have hdiff : DifferentiableAt ℝ (fun w => D.logarithm j w) z :=
      ((D.logarithm_smooth j).contDiffAt (D.domain_open.mem_nhds inDom)).differentiableAt (by simp)
    have h : HasFDerivAt (fun w => (D.logarithm j w).im)
        (Complex.imCLM.comp (fderiv ℝ (fun w => D.logarithm j w) z)) z :=
      Complex.imCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
    rw [h.fderiv]
    simp
  refine ⟨2 * Kg + c + D₀ + 1, U₀, ?_⟩
  -- the bound at the strict points
  have inner : ∀ z, z ∈ O → U₀ < z.re →
      |fderiv ℝ (fun w => (D.logarithm j w).im) z 1| ≤
        Real.exp ((2 * Kg + c + D₀ + 1) * T.path.referenceLog j z.re) := by
    intro z hz far
    obtain ⟨inDom, inDomain, -⟩ := logs z hz.1 (usableO hz) hz.2.2.1
    have near : ∀ᶠ w in 𝓝 z, liftedTagValue (solvedLogarithms G sign j j) τ (T.input w) = D.logarithm j w := by
      filter_upwards [openO.mem_nhds hz] with w hw
      exact (logs w hw.1 (usableO hw) hw.2.2.1).2.2
    obtain ⟨hT, late⟩ := input_late_le T hz.2.1 one (ordinary z hz.2.1) (hU₀ z.re far.le)
    set f := T.path.referenceLog j z.re with hf
    have f1 : 1 < f := T.geometry.reference_positive sign j j z.re hz.2.1.1
    have bound := G.solvedLog_fderiv_le T (D := max D₀ (Real.exp (c * f))) Kg0
      (le_max_of_le_left D₀0) near inDomain
      (grow z hz.1 (usableO hz) hz.2.2.1) hT fun c' hc =>
        (late c' hc).trans (max_le_max (le_max_left Dord 0) le_rfl)
    rw [imPart inDom]
    refine (Complex.abs_im_le_norm _).trans (bound.trans ?_)
    have kg : Kg ≤ Real.exp (Kg * f) := by
      have := Real.add_one_le_exp (Kg * f)
      nlinarith
    have dm : max D₀ (Real.exp (c * f)) ≤ Real.exp ((c + D₀ + 1) * f) := by
      refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
      have := Real.add_one_le_exp ((c + D₀ + 1) * f)
      nlinarith
    calc Kg * Real.exp (Kg * f) * max D₀ (Real.exp (c * f))
        ≤ Real.exp (Kg * f) * Real.exp (Kg * f) * Real.exp ((c + D₀ + 1) * f) := by
          gcongr
      _ = Real.exp ((2 * Kg + c + D₀ + 1) * f) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  intro z hz usable upward far
  by_cases strict : signedHeight sign z < (T.geometry.room sign j).side z.re
  · exact inner z ⟨hz, usable.1, upward, strict⟩ far
  -- on the side of the band: the limit from below
  have inDom : z ∈ D.domain := (logs z hz usable upward).1
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (D.logarithm j w).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z ((D.logarithm_smooth j).contDiffAt (D.domain_open.mem_nhds inDom))
  have cont : ContinuousAt (fun w => fderiv ℝ (fun w => (D.logarithm j w).im) w 1) z :=
    ((smooth.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  have path : Tendsto (fun t : ℝ => atHeight sign z.re (signedHeight sign z - t)) (𝓝[>] 0) (𝓝 z) := by
    have cpath : Continuous fun t : ℝ => atHeight sign z.re (signedHeight sign z - t) := by
      unfold atHeight
      fun_prop
    have e : atHeight sign z.re (signedHeight sign z - 0) = z := by
      rw [sub_zero]
      exact atHeight_signedHeight sign z
    have t := cpath.tendsto 0
    rw [e] at t
    exact t.mono_left nhdsWithin_le_nhds
  have limit := (continuous_abs.tendsto _).comp (cont.tendsto.comp path)
  refine le_of_tendsto limit ?_
  have inRoom : ∀ᶠ t in 𝓝[>] (0 : ℝ), atHeight sign z.re (signedHeight sign z - t) ∈ (T.geometry.room sign j).domain :=
    path.eventually ((T.geometry.room sign j).isOpen_domain.mem_nhds usable.1)
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < signedHeight sign z :=
    nhdsWithin_le_nhds (Iio_mem_nhds upward)
  filter_upwards [inRoom, small, self_mem_nhdsWithin] with t hroom hsmall tpos
  have re : (atHeight sign z.re (signedHeight sign z - t)).re = z.re := atHeight_re sign z.re _
  have hgt : signedHeight sign (atHeight sign z.re (signedHeight sign z - t)) = signedHeight sign z - t :=
    signedHeight_atHeight sign z.re _
  have inO : atHeight sign z.re (signedHeight sign z - t) ∈ O := by
    refine ⟨by rw [re]; exact hz, hroom, by rw [hgt]; linarith, ?_⟩
    rw [hgt, re]
    have tp : (0 : ℝ) < t := tpos
    linarith [usable.2]
  have h := inner _ inO (by rw [re]; exact far)
  rw [re] at h
  exact h

#print axioms SheetGraph.solvedLog_horizontal_upward
#print axioms SheetGraph.solvedLog_fderiv_le
#print axioms SheetGraph.realJet_one_horizontal
#print axioms SheetGraph.input_late_le

end SheetGraph

end Hilbert16.CleanRoom
