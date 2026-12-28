import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainRegularity
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainSlices
import Hilbert16.Separation.LateralGluing
/-!
# The normalized terminal value on the closed inner domain

The closure of the region below the last good contours stays in the open
terminal coupled domains. The lateral formulas therefore give a continuous
bounded value and an analytic last logarithm on this closure.
Source: 03-separation.tex:1118–1147,1168–1197.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}

/-- The common start lies below any left column after the isolation's left edge.
Source: 03-separation.tex:1118–1147. -/
theorem terminal_commonStart_lt_left (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) : I.narrowing.geometry.commonStart < left := by
  have hray := I.ray_covered true left hleft
  obtain ⟨j, _, hroom, _⟩ := hray.1
  simpa only [I.narrowing.geometry.common_start, Complex.ofReal_re] using hroom.1

/-- The closed inner domain stays between the two closed last good contours.
Source: 03-separation.tex:1118–1147. -/
theorem terminal_inner_closure_box (I : TerminalIsolation G a last earlier)
    (left : ℝ) :
    closure (terminalInnerDomain I left) ⊆
      {z : ℂ | left ≤ z.re ∧
        -(I.narrowing.geometry.room false p).good z.re ≤ z.im ∧
        z.im ≤ (I.narrowing.geometry.room true p).good z.re} := by
  let N := I.narrowing.geometry
  have hbox : terminalInnerDomain I left ⊆
      {z : ℂ | left ≤ z.re ∧ -(N.room false p).good z.re ≤ z.im ∧
        z.im ≤ (N.room true p).good z.re} := by
    rintro z ⟨⟨sign, hside⟩, hleft⟩
    obtain ⟨hstart, hlow, hhigh⟩ := (terminal_inner_slice N sign p).2.2 z |>.mp hside
    refine ⟨hleft.le, ?_, ?_⟩
    · cases sign with
      | false =>
        have hhi : -z.im < (N.room false p).good z.re := by
          simpa [signedHeight, lateralSign] using hhigh
        linarith
      | true =>
        have hfirst : -(N.room true ⟨0, p.pos⟩).lower z.re ≤
            (N.room false ⟨0, p.pos⟩).good z.re :=
          N.first_lower ⟨0, p.pos⟩ rfl true z.re hstart
        have hmono := (terminal_inner_slice N false p).1 ⟨0, p.pos⟩
          (by show (0 : ℕ) ≤ p.val; omega) z.re hstart
        have hlo : (N.room true ⟨0, p.pos⟩).lower z.re < z.im := by
          simpa [signedHeight, lateralSign] using hlow
        linarith
    · cases sign with
      | false =>
        have hfirst : -(N.room false ⟨0, p.pos⟩).lower z.re ≤
            (N.room true ⟨0, p.pos⟩).good z.re :=
          N.first_lower ⟨0, p.pos⟩ rfl false z.re hstart
        have hmono := (terminal_inner_slice N true p).1 ⟨0, p.pos⟩
          (by show (0 : ℕ) ≤ p.val; omega) z.re hstart
        have hlo : (N.room false ⟨0, p.pos⟩).lower z.re < -z.im := by
          simpa [signedHeight, lateralSign] using hlow
        linarith
      | true =>
        have hhi : z.im < (N.room true p).good z.re := by
          simpa [signedHeight, lateralSign] using hhigh
        exact hhi.le
  apply closure_minimal hbox
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le ((N.room false p).continuous_good.comp Complex.continuous_re).neg
      Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im
        ((N.room true p).continuous_good.comp Complex.continuous_re)))

/-- The inner closure has positive clearance from the outer terminal collars.
Source: 03-separation.tex:1118–1147. -/
theorem terminal_inner_closure_mem_coupled (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) {z : ℂ}
    (hz : z ∈ closure (terminalInnerDomain I left)) :
    I.left < z.re ∧ ∃ sign, z ∈ terminalCoupledDomain I.narrowing.geometry sign p := by
  let N := I.narrowing.geometry
  let r : Fin m := ⟨0, p.pos⟩
  obtain ⟨hL, hlo, hhi⟩ := terminal_inner_closure_box I left hz
  have hstart : N.commonStart < z.re := (terminal_commonStart_lt_left I hleft).trans_le hL
  have hcollar (sign : Bool) : 0 < (N.room sign p).collarWidth z.re :=
    (N.room sign p).collar_positive z.re (by rw [N.common_start]; exact hstart)
  have hroot (sign : Bool) : (N.room sign r).lower z.re < 0 := by
    have hray := N.root_ray r rfl sign z.re (by rw [N.common_start]; exact hstart)
    simpa only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] using hray.2.1
  refine ⟨hleft.trans_le hL, ?_⟩
  by_cases hcase : (N.room true r).lower z.re < z.im
  · refine ⟨true, (terminal_inner_slice N true p).2.1 z |>.mpr ⟨hstart, ?_, ?_⟩⟩
    · simpa [signedHeight, lateralSign] using hcase
    · have hc := hcollar true
      simp only [signedHeight, lateralSign, ↓reduceIte, one_mul]
      linarith
  · refine ⟨false, (terminal_inner_slice N false p).2.1 z |>.mpr ⟨hstart, ?_, ?_⟩⟩
    · have hlow : (N.room false r).lower z.re < -z.im := by
        have := hroot true
        have := hroot false
        have := not_lt.mp hcase
        linarith
      simpa [signedHeight, lateralSign] using hlow
    · have hc := hcollar false
      simp only [signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      linarith

/-- The actual glued value is continuous and bounded on the inner closure,
where the actual last free logarithm is analytic on a neighborhood.
Source: 03-separation.tex:1118–1147,1168–1197. -/
theorem terminal_inner_value_closure (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) :
    ContinuousOn
      (lateralGlue (fun sign => terminalCoupledDomain I.narrowing.geometry sign p) I.value)
      (closure (terminalInnerDomain I left)) ∧
    (∀ z ∈ closure (terminalInnerDomain I left),
      ‖lateralGlue (fun sign => terminalCoupledDomain I.narrowing.geometry sign p) I.value z‖ ≤
        I.constant) ∧
    AnalyticOnNhd ℂ (fun z => I.next.test.path.freeLog z I.lastFree)
      (closure (terminalInnerDomain I left)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, sign, hsign⟩ := terminal_inner_closure_mem_coupled I hleft hz
    have heq := lateralGlue_eventuallyEq I.domain_open I.overlap hsign
    have hlocal : ContDiffAt ℝ 1
        (lateralGlue (fun sign => terminalCoupledDomain I.narrowing.geometry sign p) I.value) z :=
      ((I.smooth sign).contDiffAt ((I.domain_open sign).mem_nhds hsign)).congr_of_eventuallyEq heq
    exact hlocal.continuousAt.continuousWithinAt
  · intro z hz
    obtain ⟨hleftz, sign, hsign⟩ := terminal_inner_closure_mem_coupled I hleft hz
    rw [lateralGlue_eqOn I.overlap sign hsign]
    exact I.bounded sign z hsign hleftz
  · intro z hz
    obtain ⟨_, sign, hsign⟩ := terminal_inner_closure_mem_coupled I hleft hz
    obtain ⟨j, _, hroom, _⟩ := hsign.1
    exact analyticAt_pi_iff.mp
      (I.next.test.path.freeLog_analytic z (I.narrowing.geometry.path_domain sign j hroom))
      I.lastFree

end Hilbert16.PackageProofs.TerminalCauchyWindows
