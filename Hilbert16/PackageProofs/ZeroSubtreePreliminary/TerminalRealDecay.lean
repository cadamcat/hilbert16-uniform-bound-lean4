import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RateDefects
/-!
# Preliminary real decay at terminal depth

The bounded normalized value on one later request gives every fixed real
decay order on the original selected path. Constants and starting times
are chosen after the order and the selected path.
Source: 03-separation.tex:799–806,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.ZeroSubtreePreliminary
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

/-- A zero prefix contains every ordinary coefficient obtained by changing
the next coordinate. Source: 03-separation.tex:1226–1238. -/
theorem zero_subtree_updated_coefficient
    (zero : ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩)
    (c : ℝ) (sign : Bool) :
    (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0 := by
  apply zero sign
  intro i
  rw [exponentCoordinates_ofCoordinates]
  show Function.update ell p c ⟨i.val, lt_trans i.isLt p.isLt⟩ =
    prefixCoefficients ell p i
  have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
    intro heq
    have hv := congrArg Fin.val heq
    exact (ne_of_lt i.isLt) hv
  rw [Function.update_of_ne hne]
  rfl

/-- On the real ray the free multiplier has exactly the reference scale's
real exponential norm. Source: 03-separation.tex:1226–1238. -/
theorem terminalNormalizer_norm_real {P : FreePath F} {lf : Fin k}
    (hlf : F.freeNode lf = p) (a u : ℝ) (hu : P.start < u) :
    ‖terminalNormalizer P lf a (u : ℂ)‖ = Real.exp (a * P.scale p u) := by
  let z := P.freeLog (u : ℂ) lf
  have him : z.im = 0 := P.freeLog_real u hu lf
  have href : P.referenceLog p u = z.re := by
    simpa only [hlf, z] using P.free_agreement lf u hu
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hscale : Complex.exp z = (P.scale p u : ℂ) := by
    rw [hz, ← Complex.ofReal_exp]
    simp only [FreePath.scale, href]
  change ‖Complex.exp ((a : ℂ) * Complex.exp z)‖ = _
  rw [hscale, ← Complex.ofReal_mul, Complex.norm_exp]
  simp

set_option maxHeartbeats 0 in
/-- Every fixed terminal real order holds for both signs of the original
selected prefix, with constants chosen for that prefix and order.
Source: 03-separation.tex:1226–1238. -/
theorem terminal_prefix_real_decay (G : SelectedCoupledPrefix V p ell)
    (last : p.val + 1 = m)
    (zero : ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩) (a : ℝ) :
    ∃ M start : ℝ, 0 < M ∧ ∀ sign (u : ℝ), start ≤ u →
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
        M * Real.exp (-a * G.test.path.scale p u) := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner, hdomain,
    hext, hpath, hanchor, hlifts, hjoins, hray, hboundary, hreal⟩ :=
    exists_terminal_retained_data G a last
      (fun c _ sign => zero_subtree_updated_coefficient zero c sign)
  let start := max left (max G.test.path.start G.test.geometry.commonStart) + 1
  refine ⟨constant, start, hconstant, ?_⟩
  intro sign u hu
  have hmax : max left (max G.test.path.start G.test.geometry.commonStart) < u := by
    dsimp [start] at hu
    linarith
  have huLeft : left < u := (le_max_left _ _).trans_lt hmax
  have huPath : G.test.path.start < u :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hmax
  have huCommon : G.test.geometry.commonStart < u :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hmax
  have hold := terminal_ray_mem_coupled G.test.geometry sign p huCommon
  have hbound := hdomain sign (u : ℂ) (hray sign u huLeft) huLeft
  have hpreserved := hreal sign u huLeft hold
  have hnormEq : terminalNormalizer next.test.path lf a (u : ℂ) =
      terminalNormalizer G.test.path lf a (u : ℂ) := by
    simp only [terminalNormalizer, ← hpath.1]
  rw [hpreserved, hnormEq, norm_mul, terminalNormalizer_norm_real hlf a u huPath] at hbound
  have hquotient := (le_div_iff₀ (Real.exp_pos (a * G.test.path.scale p u))).2 hbound
  calc
    _ ≤ constant / Real.exp (a * G.test.path.scale p u) := hquotient
    _ = constant * Real.exp (-a * G.test.path.scale p u) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

end Hilbert16.PackageProofs.ZeroSubtreePreliminary
