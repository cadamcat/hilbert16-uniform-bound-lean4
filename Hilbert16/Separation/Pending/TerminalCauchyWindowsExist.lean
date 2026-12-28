import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.Pending.StripWindowTopology
import Hilbert16.Separation.Pending.TerminalAngleBound
import Hilbert16.Separation.Pending.TerminalEndDistances
import Hilbert16.Separation.Pending.TerminalFamilySlice
import Hilbert16.Separation.Pending.TerminalInnerSlice
import Hilbert16.Separation.Pending.TerminalLateralAngles
import Hilbert16.Separation.Pending.TerminalSourceEnvelope
import Hilbert16.Separation.Pending.TerminalValueClosure
import Hilbert16.Separation.RateDefects
/-!
# Assembly of the terminal Cauchy windows

The record `TerminalCauchyWindows` from the inner-wedge slice and window topology, the
glued value on the closed wedge, the common source envelope with the area Cauchy
correction of the actual C1 defect, and the angles and end distances of the last
logarithm.
Source: 03-separation.tex:1128–1147,1168–1197,1335–1374,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/- The common start of the terminal geometry lies below the family's left column. -/
private lemma terminal_family_commonStart_lt_left
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    (A.isolated q).narrowing.geometry.commonStart < A.left q := by
  have hle : (A.isolated q).narrowing.geometry.commonStart ≤ (A.isolated q).left := by
    by_contra hcon
    have hcon' : (A.isolated q).left < (A.isolated q).narrowing.geometry.commonStart :=
      not_le.mp hcon
    set l := (A.isolated q).left
    set c := (A.isolated q).narrowing.geometry.commonStart
    have hmid : l < (l + c) / 2 := by linarith
    have hmem := (A.isolated q).ray_covered true ((l + c) / 2) hmid
    have hslice := (terminal_inner_slice (A.isolated q).narrowing.geometry true p).2.1
      (((l + c) / 2 : ℝ) : ℂ)
    have hgt := (hslice.mp hmem).1
    simp only [Complex.ofReal_re] at hgt
    linarith
  exact lt_of_le_of_lt hle (A.left_after q)

/- Both last good contours are positive past the family's left column. -/
private lemma terminal_family_good_pos
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) {u : ℝ}
    (hu : A.left q < u) :
    0 < ((A.isolated q).narrowing.geometry.room true p).good u ∧
      0 < ((A.isolated q).narrowing.geometry.room false p).good u := by
  have hstart : (A.isolated q).narrowing.geometry.commonStart < u :=
    lt_trans (terminal_family_commonStart_lt_left A q) hu
  constructor
  · have hs : ((A.isolated q).narrowing.geometry.room true p).start < u := by
      simpa [(A.isolated q).narrowing.geometry.common_start true p] using hstart
    exact (((A.isolated q).narrowing.geometry.room true p).collar_small u hs).1
  · have hs : ((A.isolated q).narrowing.geometry.room false p).start < u := by
      simpa [(A.isolated q).narrowing.geometry.common_start false p] using hstart
    exact (((A.isolated q).narrowing.geometry.room false p).collar_small u hs).1

/- The two last good contours keep a gap past the family's left column. -/
private lemma terminal_family_neg_good_lt_good
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) {u : ℝ}
    (hu : A.left q < u) :
    -(((A.isolated q).narrowing.geometry.room false p).good u) <
      ((A.isolated q).narrowing.geometry.room true p).good u := by
  obtain ⟨hT, hF⟩ := terminal_family_good_pos A q hu
  linarith

/- The domain of a terminal family is the open region between its two last good
contours, past its left column. -/
private lemma terminal_family_domain_eq
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    A.domain q = {z : ℂ | A.left q < z.re ∧
      -(((A.isolated q).narrowing.geometry.room false p).good z.re) < z.im ∧
      z.im < ((A.isolated q).narrowing.geometry.room true p).good z.re} := by
  ext z
  exact terminalFamily_domain_slice A q z

/- Every domain point lies in the horizontal strip of the family. -/
private lemma terminal_family_strip
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    ∀ z ∈ A.domain q, A.left q < z.re ∧
      z.im ∈ Set.Icc (-A.stripHeight) A.stripHeight := by
  intro z hz
  obtain ⟨⟨sign, hsign⟩, hleft⟩ := hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp (A.strip q sign z hsign hleft)
  exact ⟨hleft, Set.mem_Icc.mpr ⟨hlo, hhi⟩⟩

/- The family's left column is bounded below, since its anchors escape. -/
private lemma terminal_family_left_bddBelow
    (A : ControlledTerminalFamily V p ell a last) :
    ∃ L : ℝ, ∀ q, L ≤ A.left q := by
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp
    (A.anchors_far.eventually (eventually_ge_atTop (0 : ℝ)))
  have hsne : (Finset.range (Q + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos Q)⟩
  refine ⟨min ((Finset.range (Q + 1)).inf' hsne A.left) (-A.backstep), fun q => ?_⟩
  by_cases hq : q ≤ Q
  · refine le_trans (min_le_left _ _) (Finset.inf'_le (f := A.left) ?_)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq)
  · refine le_trans (min_le_right _ _) ?_
    have hq' : Q < q := not_le.mp hq
    have hanchor : 0 ≤ A.anchor q := hQ q (le_of_lt hq')
    linarith [A.left_backstep q]

/- Openness, the frontier clause and the boundary graph points of the terminal
window, read off the two last good contours. -/
private lemma terminal_family_strip_topology
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    IsOpen (A.domain q) ∧
      (∀ z ∈ frontier (A.window q), |z.re - A.anchor q| = 1 ∨
        z.im = ((A.isolated q).narrowing.geometry.room true p).good z.re ∨
        z.im = -(((A.isolated q).narrowing.geometry.room false p).good z.re)) ∧
      (∀ u, |u - A.anchor q| ≤ 1 →
        (⟨u, ((A.isolated q).narrowing.geometry.room true p).good u⟩ : ℂ) ∈
          closure (A.window q) ∧
        (⟨u, -(((A.isolated q).narrowing.geometry.room false p).good u)⟩ : ℂ) ∈
          closure (A.window q)) := by
  have hwin : A.window q = {z : ℂ | A.left q < z.re ∧
      -(((A.isolated q).narrowing.geometry.room false p).good z.re) < z.im ∧
      z.im < ((A.isolated q).narrowing.geometry.room true p).good z.re} ∩
      {z : ℂ | |z.re - A.anchor q| < 1} := by
    rw [ControlledTerminalFamily.window, terminal_family_domain_eq A q]
  have hST := strip_window_topology
    ((A.isolated q).narrowing.geometry.room false p).continuous_good
    ((A.isolated q).narrowing.geometry.room true p).continuous_good
    (l := A.left q) (a := A.anchor q)
    (by linarith [A.window_room q])
    (fun u hu => terminal_family_neg_good_lt_good A q hu)
  refine ⟨?_, ?_, ?_⟩
  · rw [terminal_family_domain_eq A q]
    exact hST.1
  · intro z hz
    rw [hwin] at hz
    exact hST.2.2.2.1 z hz
  · intro u hu
    rw [hwin]
    exact hST.2.2.2.2.1 u hu

/- The family's source is the zero extension of the actual defect. -/
private lemma terminal_family_source_eq
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    A.source q = zeroExtendedPathDefect (A.domain q) (A.value q) := by
  simp only [ControlledTerminalFamily.source, zeroExtendedPathDefect]
  rfl

/- The value read through the area Cauchy correction, at a point. -/
private lemma terminal_family_corrected_apply
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) (z : ℂ) :
    A.corrected q z = A.value q z - (Complex.I / 2) *
      areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z := by
  simp only [ControlledTerminalFamily.corrected]
  rw [terminal_family_source_eq]

/- The value read through the area Cauchy correction, as a function. -/
private lemma terminal_family_corrected_eq
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    A.corrected q = (fun z => A.value q z - (Complex.I / 2) *
      areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z) := by
  funext z
  exact terminal_family_corrected_apply A q z

/- The corrected value is the value minus the area Cauchy correction. -/
private lemma terminal_family_corrected_sub
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) (z : ℂ) :
    A.corrected q z - A.value q z = -((Complex.I / 2) *
      areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z) := by
  rw [terminal_family_corrected_apply]
  ring

/-- Terminal Cauchy windows exist for every controlled terminal family.
Source: 03-separation.tex:1128–1147,1168–1197,1335–1374,1410–1427. -/
theorem exists_terminalCauchyWindows (A : ControlledTerminalFamily V p ell a last) :
    Nonempty (TerminalCauchyWindows A) := by
  classical
  obtain ⟨M, hMpos, hM⟩ := terminalFamily_source_envelope A
  obtain ⟨Cc, hCcpos, hcorr⟩ := exists_zeroExtendedPathDefect_correction_bound
  obtain ⟨L, hL⟩ := terminal_family_left_bddBelow A
  obtain ⟨endDistance, hend_escape, hend_left, hend_right⟩ :=
    terminalFamily_end_distances A
  -- the common constants of the correction
  have hcst_pos : 0 < 1 + 2 * A.stripHeight := by linarith [A.stripHeight_positive]
  have hcorrCst_pos : 0 < Cc * (1 + 2 * A.stripHeight) * M :=
    mul_pos (mul_pos hCcpos hcst_pos) hMpos
  have hsourceBound_pos : 0 < M * Real.exp (-L) + 1 := by
    have h1 : 0 < M * Real.exp (-L) := mul_pos hMpos (Real.exp_pos _)
    linarith
  have hcorrectedBound_pos :
      0 < A.bound + Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) + 1 := by
    have h1 : 0 < Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) :=
      mul_pos hcorrCst_pos (Real.exp_pos _)
    linarith [A.bound_positive]
  -- the correction of the actual defect, with strip and envelope data
  have hcorr_q : ∀ q : ℕ,
      Integrable (zeroExtendedPathDefect (A.domain q) (A.value q)) ∧
        DifferentiableOn ℂ (fun z => A.value q z - (Complex.I / 2) *
          areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z)
          (A.domain q) ∧
        Continuous (fun z => (Complex.I / 2) *
          areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z) ∧
        (∀ z, ‖(Complex.I / 2) *
          areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z‖ ≤
          Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-(A.left q))) ∧
        Tendsto (fun z => (Complex.I / 2) *
          areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z)
          (comap Complex.re atTop) (𝓝 0) := by
    intro q
    have h := hcorr (A.domain q) (A.value q) (-A.stripHeight) A.stripHeight
      (A.left q) M (terminal_family_strip_topology A q).1
      (terminalFamily_value_closure A q).2.1
      (by linarith [A.stripHeight_positive]) hMpos.le
      (terminal_family_strip A q) (fun z hz => hM q z hz)
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
    intro z
    have hb := h.2.2.2.1 z
    have halg : Cc * (1 + (A.stripHeight - -A.stripHeight)) * M *
          Real.exp (-(A.left q)) =
        Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-(A.left q)) := by
      ring
    rw [← halg]
    exact hb
  have hdomain_open : ∀ q, IsOpen (A.domain q) := fun q =>
    (terminal_family_strip_topology A q).1
  have hray_covered : ∀ q (u : ℝ), A.left q < u → (u : ℂ) ∈ A.domain q := by
    intro q u hu
    obtain ⟨hT, hF⟩ := terminal_family_good_pos A q hu
    simp only [terminal_family_domain_eq A q, Set.mem_ofPred_eq, Complex.ofReal_re,
      Complex.ofReal_im]
    exact ⟨hu, by linarith, by linarith⟩
  have hsmooth : ∀ q, ContDiffOn ℝ 1 (A.value q) (A.domain q) := fun q =>
    (terminalFamily_value_closure A q).2.1
  have hsource_integrable : ∀ q, Integrable (A.source q) := by
    intro q
    rw [terminal_family_source_eq]
    exact (hcorr_q q).1
  have henvelope : ∀ q, ∀ᵐ z, ‖A.source q z‖ ≤
      M * stripSourceEnvelope (-A.stripHeight) A.stripHeight (A.left q) z := by
    intro q
    filter_upwards with z
    rw [terminal_family_source_eq]
    exact norm_zeroExtendedPathDefect_le (U := A.domain q) (f := A.value q)
      (lo := -A.stripHeight) (hi := A.stripHeight) (ub := A.left q) (M := M)
      hMpos.le (terminal_family_strip A q) (fun w hw => hM q w hw) z
  have hsource_bound : ∀ q, ∀ᵐ z, ‖A.source q z‖ ≤ M * Real.exp (-L) + 1 := by
    intro q
    filter_upwards [henvelope q] with z hz
    calc ‖A.source q z‖ ≤
        M * stripSourceEnvelope (-A.stripHeight) A.stripHeight (A.left q) z := hz
      _ ≤ M * Real.exp (-(A.left q)) :=
        mul_le_mul_of_nonneg_left (stripSourceEnvelope_le _ _ _ _) hMpos.le
      _ ≤ M * Real.exp (-L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hL q))) hMpos.le
      _ ≤ M * Real.exp (-L) + 1 := le_add_of_nonneg_right zero_le_one
  have hcorrected_holomorphic : ∀ q, DifferentiableOn ℂ (A.corrected q) (A.domain q) := by
    intro q
    rw [terminal_family_corrected_eq]
    exact (hcorr_q q).2.1
  have hcorrected_continuous :
      ∀ q, ContinuousOn (A.corrected q) (closure (A.domain q)) := by
    intro q
    have hv := (terminalFamily_value_closure A q).2.2.1
    have hc : Continuous (fun z => (Complex.I / 2) *
        areaCauchyTransform (A.source q) z) := by
      rw [terminal_family_source_eq]
      exact (hcorr_q q).2.2.1
    have hfun : A.corrected q = fun z => A.value q z - (Complex.I / 2) *
        areaCauchyTransform (A.source q) z := rfl
    rw [hfun]
    exact hv.sub hc.continuousOn
  have hcorrection_bound : ∀ q z, ‖A.corrected q z - A.value q z‖ ≤
      Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-(A.left q)) := by
    intro q z
    rw [terminal_family_corrected_sub, norm_neg]
    exact (hcorr_q q).2.2.2.1 z
  have hcorrection_tail : ∀ q, Tendsto (fun z => A.corrected q z - A.value q z)
      (comap Complex.re atTop) (𝓝 0) := by
    intro q
    have hs : (fun z => A.corrected q z - A.value q z) =
        fun z => -((Complex.I / 2) *
          areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z) := by
      funext z
      rw [terminal_family_corrected_sub]
    rw [hs]
    simpa using (hcorr_q q).2.2.2.2.neg
  have hcorrected_bound : ∀ q z, z ∈ closure (A.domain q) →
      ‖A.corrected q z‖ ≤
        A.bound + Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) + 1 := by
    intro q z hz
    have hval := (terminalFamily_value_closure A q).2.2.2.1 z hz
    have hcorr_b := (hcorr_q q).2.2.2.1 z
    have hmono : Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-(A.left q)) ≤
        Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hL q))) hcorrCst_pos.le
    have hsplit : A.corrected q z = A.value q z - (Complex.I / 2) *
        areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z :=
      terminal_family_corrected_apply A q z
    calc ‖A.corrected q z‖
        = ‖A.value q z - (Complex.I / 2) *
            areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z‖ := by
          rw [hsplit]
      _ ≤ ‖A.value q z‖ + ‖(Complex.I / 2) *
            areaCauchyTransform (zeroExtendedPathDefect (A.domain q) (A.value q)) z‖ :=
        norm_sub_le _ _
      _ ≤ A.bound + Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-(A.left q)) :=
        add_le_add hval hcorr_b
      _ ≤ A.bound + Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) := by linarith
      _ ≤ A.bound + Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) + 1 :=
        le_add_of_nonneg_right zero_le_one
  have hcoordinate_holomorphic :
      ∀ q, AnalyticOnNhd ℂ (A.coordinate q) (closure (A.window q)) := by
    intro q
    refine (terminalFamily_value_closure A q).2.2.2.2.mono (closure_mono ?_)
    exact Set.inter_subset_left
  have hcoordinate_real : ∀ q (u : ℝ), A.left q < u → (A.coordinate q u).im = 0 := by
    intro q u hu
    have hstart : (A.isolated q).next.test.path.start < u :=
      lt_trans (A.isolated q).left_after_start (lt_trans (A.left_after q) hu)
    exact (A.isolated q).next.test.path.freeLog_real u hstart (A.isolated q).lastFree
  have hwindow_frontier : ∀ᶠ q in atTop, ∀ z ∈ frontier (A.window q),
      |z.re - A.anchor q| = 1 ∨ ∃ sign,
        z = atHeight sign z.re
          (((A.isolated q).narrowing.geometry.room sign p).good z.re) := by
    filter_upwards with q
    intro z hz
    rcases (terminal_family_strip_topology A q).2.1 z hz with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨true, ?_⟩
      apply Complex.ext <;> simp [atHeight, lateralSign, h]
    · refine Or.inr ⟨false, ?_⟩
      apply Complex.ext <;> simp [atHeight, lateralSign, h]
  have hlateral_covered : ∀ᶠ q in atTop, ∀ sign u, |u - A.anchor q| ≤ 1 →
      atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u) ∈
        closure (A.window q) := by
    filter_upwards with q
    intro sign u hu
    have hpair := (terminal_family_strip_topology A q).2.2 u hu
    cases sign
    · have hpt : atHeight false u
          (((A.isolated q).narrowing.geometry.room false p).good u) =
          (⟨u, -(((A.isolated q).narrowing.geometry.room false p).good u)⟩ : ℂ) := by
        apply Complex.ext <;> simp [atHeight, lateralSign]
      rw [hpt]
      exact hpair.2
    · have hpt : atHeight true u
          (((A.isolated q).narrowing.geometry.room true p).good u) =
          (⟨u, ((A.isolated q).narrowing.geometry.room true p).good u⟩ : ℂ) := by
        apply Complex.ext <;> simp [atHeight, lateralSign]
      rw [hpt]
      exact hpair.1
  exact Nonempty.intro
    { domain_open := hdomain_open
      ray_covered := hray_covered
      smooth := hsmooth
      source_integrable := hsource_integrable
      sourceBound := M * Real.exp (-L) + 1
      sourceBound_positive := hsourceBound_pos
      source_bound := hsource_bound
      envelopeAmplitude := M
      envelopeAmplitude_positive := hMpos
      envelope := henvelope
      corrected_holomorphic := hcorrected_holomorphic
      corrected_continuous := hcorrected_continuous
      correctionConstant := Cc * (1 + 2 * A.stripHeight) * M
      correctionConstant_positive := hcorrCst_pos
      correction_bound := hcorrection_bound
      correction_tail := hcorrection_tail
      correctedBound := A.bound + Cc * (1 + 2 * A.stripHeight) * M * Real.exp (-L) + 1
      correctedBound_positive := hcorrectedBound_pos
      corrected_bound := hcorrected_bound
      coordinate_holomorphic := hcoordinate_holomorphic
      coordinate_real := hcoordinate_real
      window_frontier := hwindow_frontier
      lateral_covered := hlateral_covered
      angle_bound := terminalFamily_angle_bound A
      lateral_angles := terminalFamily_lateral_angles A
      endDistance := endDistance
      ends_escape := hend_escape
      left_end := hend_left
      right_end := hend_right }

end Hilbert16.Separation
