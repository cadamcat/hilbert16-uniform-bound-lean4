import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.WindowBarrierBound
/-!
# The window estimate for a terminal family

The logarithmic maximum principle applied on each far window of a terminal family to the
corrected glued value minus a constant, in the last free logarithm, with the actual
frontier, angles and end distances of the Cauchy windows. At a point on the anchor's
vertical both end barriers are at least the end distance away.
Source: 03-separation.tex:1168–1197,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Bornology Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private lemma terminalFamily_window_isBounded
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    IsBounded (A.window q) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1 + |A.anchor q| + A.stripHeight, ?_⟩
  intro z hz
  have hz_dom : z ∈ A.domain q := hz.1
  have hz_re : |z.re - A.anchor q| < 1 := hz.2
  have hz_re_le : |z.re| ≤ 1 + |A.anchor q| := by
    have h : z.re = (z.re - A.anchor q) + A.anchor q := by ring
    rw [h]
    exact (abs_add_le (z.re - A.anchor q) (A.anchor q)).trans (add_le_add hz_re.le le_rfl)
  obtain ⟨⟨sign, hsign⟩, hleft⟩ := hz_dom
  have hz_im : |z.im| ≤ A.stripHeight := A.strip q sign z hsign hleft
  calc
    ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 + |A.anchor q| + A.stripHeight := add_le_add hz_re_le hz_im

private lemma terminalFamily_window_closure_re
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    {z : ℂ} (hz : z ∈ closure (A.window q)) :
    |z.re - A.anchor q| ≤ 1 := by
  have h_sub : A.window q ⊆ {w : ℂ | |w.re - A.anchor q| ≤ 1} := by
    intro w hw
    have hw2 : |w.re - A.anchor q| < 1 := hw.2
    exact hw2.le
  have h_closed : IsClosed {w : ℂ | |w.re - A.anchor q| ≤ 1} :=
    isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  have h_cl : closure (A.window q) ⊆ {w : ℂ | |w.re - A.anchor q| ≤ 1} :=
    closure_minimal h_sub h_closed
  exact h_cl hz

private lemma terminalFamily_diffCont_corrected_sub
    (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (c : ℂ) (q : ℕ) :
    DiffContOnCl ℂ (fun z => A.corrected q z - c) (A.window q) := by
  have h_sub : A.window q ⊆ A.domain q := inter_subset_left
  have hd : DifferentiableOn ℂ (fun z => A.corrected q z - c) (A.window q) :=
    ((B.corrected_holomorphic q).mono h_sub).sub (differentiableOn_const c)
  have hc : ContinuousOn (fun z => A.corrected q z - c) (closure (A.window q)) :=
    ((B.corrected_continuous q).mono (closure_mono h_sub)).sub (continuousOn_const)
  exact ⟨hd, hc⟩

private lemma terminalFamily_diffCont_coordinate
    (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (q : ℕ) :
    DiffContOnCl ℂ (A.coordinate q) (A.window q) := by
  have han := B.coordinate_holomorphic q
  have hd_cl : DifferentiableOn ℂ (A.coordinate q) (closure (A.window q)) :=
    fun x hx => (han x hx).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ (A.coordinate q) (A.window q) :=
    hd_cl.mono subset_closure
  have hc : ContinuousOn (A.coordinate q) (closure (A.window q)) :=
    hd_cl.continuousOn
  exact ⟨hd, hc⟩

private lemma terminalFamily_frontier_cases
    (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (c : ℂ) {δ ηp ηm : ℝ} (q : ℕ)
    (hup : ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) - c‖ ≤ ηp)
    (hdown : ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ ηm)
    (hfront_q : ∀ z ∈ frontier (A.window q),
      |z.re - A.anchor q| = 1 ∨ ∃ sign,
        z = atHeight sign z.re (((A.isolated q).narrowing.geometry.room sign p).good z.re))
    (hlat_q : ∀ sign u, |u - A.anchor q| ≤ 1 →
      |(A.coordinate q (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u))).im -
        lateralSign sign * (Real.pi / 2)| ≤ δ)
    (hleft_q : ∀ z ∈ closure (A.window q), z.re = A.anchor q - 1 →
      ∀ w ∈ closure (A.window q), w.re = A.anchor q →
        B.endDistance q ≤ (A.coordinate q w).re - (A.coordinate q z).re)
    (hright_q : ∀ z ∈ closure (A.window q), z.re = A.anchor q + 1 →
      ∀ w ∈ closure (A.window q), w.re = A.anchor q →
        B.endDistance q ≤ (A.coordinate q z).re - (A.coordinate q w).re)
    {w : ℂ} (hw : w ∈ closure (A.window q)) (hwre : w.re = A.anchor q) :
    ∀ z ∈ frontier (A.window q),
      (Real.pi / 2 - δ ≤ (A.coordinate q z).im ∧ ‖A.corrected q z - c‖ ≤ ηp) ∨
      ((A.coordinate q z).im ≤ -(Real.pi / 2 - δ) ∧ ‖A.corrected q z - c‖ ≤ ηm) ∨
      ((A.coordinate q z).re ≤ (A.coordinate q w).re - B.endDistance q ∧
        ‖A.corrected q z - c‖ ≤ B.correctedBound + ‖c‖) ∨
      ((A.coordinate q w).re + B.endDistance q ≤ (A.coordinate q z).re ∧
        ‖A.corrected q z - c‖ ≤ B.correctedBound + ‖c‖) := by
  intro z hz
  have hz_cl : z ∈ closure (A.window q) := frontier_subset_closure hz
  have hz_re_le : |z.re - A.anchor q| ≤ 1 := terminalFamily_window_closure_re A q hz_cl
  have hz_dom_cl : z ∈ closure (A.domain q) := closure_mono inter_subset_left hz_cl
  have hbound : ‖A.corrected q z - c‖ ≤ B.correctedBound + ‖c‖ := by
    have h1 : ‖A.corrected q z‖ ≤ B.correctedBound := B.corrected_bound q z hz_dom_cl
    have hsub := norm_sub_le (A.corrected q z) c
    linarith [h1, hsub]
  have hfz := hfront_q z hz
  rcases hfz with h_end | ⟨sign, hz_eq⟩
  · obtain (h1 | h1) : z.re - A.anchor q = 1 ∨ z.re - A.anchor q = -1 :=
      sq_eq_one_iff.mp (by rw [← sq_abs, h_end, one_pow])
    · have hz_re_eq : z.re = A.anchor q + 1 := by linarith [h1]
      have hdist := hright_q z hz_cl hz_re_eq w hw hwre
      have hXr : (A.coordinate q w).re + B.endDistance q ≤ (A.coordinate q z).re := by
        linarith [hdist]
      exact Or.inr (Or.inr (Or.inr ⟨hXr, hbound⟩))
    · have hz_re_eq : z.re = A.anchor q - 1 := by linarith [h1]
      have hdist := hleft_q z hz_cl hz_re_eq w hw hwre
      have hXl : (A.coordinate q z).re ≤ (A.coordinate q w).re - B.endDistance q := by
        linarith [hdist]
      exact Or.inr (Or.inr (Or.inl ⟨hXl, hbound⟩))
  · let u := z.re
    have hu : |u - A.anchor q| ≤ 1 := hz_re_le
    cases sign
    · -- sign = false
      have hz_eq' : z = atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u) := hz_eq
      have h_im_lat := hlat_q false u hu
      rw [← hz_eq'] at h_im_lat
      change |(A.coordinate q z).im - (-1) * (Real.pi / 2)| ≤ δ at h_im_lat
      have h_im_le : (A.coordinate q z).im ≤ -(Real.pi / 2 - δ) := by
        have h_abs := (abs_le.mp h_im_lat).2
        linarith [h_abs]
      have h_val : ‖A.corrected q z - c‖ ≤ ηm := by
        rw [hz_eq']
        exact hdown u hu
      exact Or.inr (Or.inl ⟨h_im_le, h_val⟩)
    · -- sign = true
      have hz_eq' : z = atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u) := hz_eq
      have h_im_lat := hlat_q true u hu
      rw [← hz_eq'] at h_im_lat
      change |(A.coordinate q z).im - 1 * (Real.pi / 2)| ≤ δ at h_im_lat
      have h_im_ge : Real.pi / 2 - δ ≤ (A.coordinate q z).im := by
        have h_abs := (abs_le.mp h_im_lat).1
        linarith [h_abs]
      have h_val : ‖A.corrected q z - c‖ ≤ ηp := by
        rw [hz_eq']
        exact hup u hu
      exact Or.inl ⟨h_im_ge, h_val⟩

/-- Eventually, at every point of the closed window on the anchor's vertical, the corrected
glued value minus `c` is bounded by the window majorant with end barriers at the end
distance. Source: 03-separation.tex:1168–1197,1410–1427. -/
theorem terminalFamily_window_bound (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (c : ℂ) {δ κ ηp ηm : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi / 4) (hκ : 0 < κ) (hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2)
    (hηp : 0 < ηp) (hηm : 0 < ηm)
    (hup : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) -
        c‖ ≤ ηp)
    (hdown : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
      ‖A.corrected q
          (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) -
        c‖ ≤ ηm) :
    ∀ᶠ q in atTop, ∀ w ∈ closure (A.window q), w.re = A.anchor q →
      ‖A.corrected q w - c‖ ≤ Real.exp (windowMajorant δ κ ηp ηm (B.correctedBound + ‖c‖)
        ((A.coordinate q w).re - B.endDistance q) ((A.coordinate q w).re + B.endDistance q)
        (A.coordinate q w)) := by
  have hM : 0 < B.correctedBound + ‖c‖ :=
    add_pos_of_pos_of_nonneg B.correctedBound_positive (norm_nonneg c)
  filter_upwards [hup, hdown, B.window_frontier, B.angle_bound δ hδ,
    B.lateral_angles δ hδ, B.left_end, B.right_end] with q hup_q hdown_q hfront_q hangle_q hlat_q hleft_q hright_q w hw hwre
  have hW : IsBounded (A.window q) := terminalFamily_window_isBounded A q
  have hf : DiffContOnCl ℂ (fun z => A.corrected q z - c) (A.window q) :=
    terminalFamily_diffCont_corrected_sub A B c q
  have hζ : DiffContOnCl ℂ (A.coordinate q) (A.window q) :=
    terminalFamily_diffCont_coordinate A B q
  have hcases := terminalFamily_frontier_cases A B c q hup_q hdown_q hfront_q hlat_q hleft_q hright_q hw hwre
  exact window_barrier_bound hW hf hζ hδ hδπ hκ hκδ hηp hηm hM (hangle_q) hcases w hw

end Hilbert16.Separation
