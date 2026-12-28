import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.SamePathLocal
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RealReferences
import Hilbert16.OneRateLayers.PathSupply.ChartPath
/-! # Chart paths of the selected ordinary interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- The actual full-strip interpolant stays in the chart's real ball on
the whole real axis. Its chart backgrounds there are real, and its complex
function is analytic at every such point.
Source: 02-flags.tex:338–364; 04-calculus.tex:695–713,751–786. -/
theorem chartInterpolant_real_source (P : ChartFramePacket A word E V)
    (T : PacketRequest m n k b) {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = (P.data.plan T).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ}
    (I : LowerJetInterpolant Q D c c₀ M) (u : ℝ) :
    I.test.real_reference u ∈ Metric.ball b E.radius ∧
      I.test.value u ∈ E.domain ∧ AnalyticAt ℂ I.test.value u ∧
      ∀ l, (E.background (I.test.value u) l).im = 0 := by
  have hstrip : (u : ℂ) ∈ interpolationStrip Q.width := by
    simpa only [interpolationStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero]
      using Q.width_positive
  have hdomain : (u : ℂ) ∈ I.test.domain := by rwa [I.domain]
  have hrange := I.ordinary_range u hstrip
  rw [room, interpolant_real_agreement_all I u] at hrange
  have hball := P.data.ordinary_room T (I.test.real_reference u) hrange
  rw [P.ordinaryDomain_frame] at hball
  refine ⟨hball, ?_, I.test.holomorphic u hdomain, ?_⟩
  · rw [interpolant_real_agreement_all I u]
    exact E.ball_domain _ hball
  · intro l
    rw [interpolant_real_agreement_all I u]
    change (E.background (complexify (I.test.real_reference u)) l).im = 0
    rw [E.real_agreement _ hball l]
    exact Complex.ofReal_im _

/-- Recompute the chart backgrounds and dependent logarithms of the same
selected interpolant while keeping the entire original free logarithms,
domain, start, anchor, and exceptional data.
Source: 02-flags.tex:338–364; 04-calculus.tex:141–173,695–794. -/
theorem chartInterpolant_path (P : ChartFramePacket A word E V)
    (T : PacketRequest m n k b) {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = (P.data.plan T).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ}
    (I : LowerJetInterpolant Q D c c₀ M) (old : FreePath F) :
    ∃ next : FreePath F, next.domain = old.domain ∧ next.start = old.start ∧
      next.anchor = old.anchor ∧ next.freeLog = old.freeLog ∧
      next.uncappedAnchor = old.uncappedAnchor ∧ next.smallestNode = old.smallestNode ∧
      ∀ u, old.start < u → ∀ l,
        (next.referenceBackground u l : ℂ) = E.background (I.test.value u) l := by
  apply PathSupply.exists_chartPath E old I.test.value le_rfl old.anchor_after_start
  · intro u
    have h := chartInterpolant_real_source P T room I u
    exact ⟨h.2.1, h.2.2.1⟩
  · intro u
    exact (chartInterpolant_real_source P T room I u).2.2.2

/-- Changing the reference backgrounds does not change the free part of
the independent input. Continue the old sampled atom on a neighborhood
inside the new ordinary and free domains, with its exact old tag, every
independent jet, and its ambient germ.
Source: 04-calculus.tex:93–100,663–674,695–713. -/
theorem freeLogAtom_localContinuation {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (Ev : PacketEvaluation core T)
    (next : FreePath F) (freeLog : next.freeLog = T.path.freeLog)
    (atom : PacketAtom core) {N : ℕ} (J : OrdinaryTest n b N) (z : ℂ)
    (hz : z ∈ atom.domain Ev) (hJ : z ∈ J.domain) (hold : z ∈ T.path.domain)
    (hnext : z ∈ next.domain) (hvalue : J.value z = T.ordinary.value z) :
    ∃ U : Set ℂ, ∃ E' : LiftedEvaluation atom.function U (samePathInput next J.value),
      IsOpen U ∧ z ∈ U ∧ U ⊆ J.domain ∩ next.domain ∧
      E'.lift = (atom.evaluation Ev).lift ∧
      (∀ w, E'.jet w z = (atom.evaluation Ev).jet w z) ∧
      ∀ (r : RepresentativeAt atom.function ((atom.evaluation Ev).lift) (T.input z))
        (s : RepresentativeAt atom.function E'.lift (samePathInput next J.value z)),
        atom.function.value r.representative =ᶠ[𝓝 (T.input z)]
          atom.function.value s.representative := by
  have hinput : samePathInput next J.value = samePathInput T.path J.value := by
    funext w
    simp only [samePathInput, freeLog]
  rw [hinput]
  obtain ⟨D, Ev', hD, hzD, hlift, hjets, hgerms⟩ :=
    samePathAtom_localContinuation T Ev atom J z hz hJ hold hvalue
  let U := D ∩ (J.domain ∩ next.domain)
  let E' : LiftedEvaluation atom.function U (samePathInput T.path J.value) := {
    lift := Ev'.lift
    jet := Ev'.jet
    locally_represented := by
      intro w hw
      obtain ⟨W, r, hW, hwW, htag, hlocal⟩ := Ev'.locally_represented w hw.1
      exact ⟨W, r, hW, hwW, htag, fun y hy => hlocal y ⟨hy.1, hy.2.1⟩⟩ }
  exact ⟨U, E', hD.inter (J.domain_open.inter next.domain_open), ⟨hzD, hJ, hnext⟩,
    fun _ h => h.2, hlift, hjets, hgerms⟩

end Hilbert16.InversePackets.DatumEstimates
