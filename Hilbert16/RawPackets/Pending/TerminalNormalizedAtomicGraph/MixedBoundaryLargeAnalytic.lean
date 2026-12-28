import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelInteriorSolution
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Analytic old independent arguments for the shifted middle source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

theorem arguments_layout {x : Space a} (hx : x ∈ K.domain) :
    (mixedEquiv _ _ _) (F.arguments x) =
      mixedFiniteMiddleParameters D.spec (D.arguments x) (F.shift x) (K.solution x (F.shift x)) := by
  rw [arguments,ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [mixedFiniteMiddleParameters,mixedReciprocalMiddleLength,mixedReciprocalMiddleDamping,shift]
  rw [mixedProfiles_eq_finite D.spec.left _ _ _ _ (D.arguments_positive hx).1.ne',
    mixedProfiles_eq_finite D.spec.right _ _ _ _ (D.arguments_positive hx).1.ne']

theorem shift_analytic {x : Space a} (hx : x ∈ K.domain) : AnalyticAt ℝ F.shift x := by
  have hp := D.arguments_analytic x
  exact (analyticAt_const.div (analyticAt_fst.comp hp) (D.arguments_positive hx).1.ne').add
    (analyticAt_const.div ((analyticAt_fst.comp analyticAt_snd).comp hp) (D.arguments_positive hx).2.ne')

def stateArguments (x : Space a) (z : ℝ) : MixedPoint D.spec :=
  (mixedEquiv _ _ _).symm (mixedFiniteMiddleParameters D.spec (D.arguments x) (F.shift x) z)

/-- The incoming state is analytic and independent of all retained clock
and coefficient copies. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem stateArguments_analytic {x : Space a} (hx : x ∈ K.domain)
    {f : Space a → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => F.stateArguments y (f y)) x := by
  have hp := D.arguments_analytic x
  have hL := analyticAt_fst.comp hp
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hp
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hp
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hp
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hp
  have hδ := F.shift_analytic hx
  have hprofiles (R : MixedRateList) (e : Space a → Space R.count) (he : AnalyticAt ℝ e x) :
      AnalyticAt ℝ (fun y => mixedFiniteProfiles R (D.arguments y).1 (D.arguments y).2.1
        (F.shift y) (e y)) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedFiniteProfiles_coord_analytic R j hL hW hδ
      (((ContinuousLinearMap.proj j : Space R.count →L[ℝ] ℝ).analyticAt _).comp he)
  exact ((mixedEquiv _ _ _).symm.toContinuousLinearMap.analyticAt _).comp
    ((hL.mul (analyticAt_const.sub (analyticAt_const.mul hδ))).prod
      ((hW.mul (analyticAt_const.sub (analyticAt_const.mul hδ))).prod
        ((hprofiles D.spec.left _ he).prod ((hprofiles D.spec.right _ hd).prod (hf.prod hη)))))

def cutDomain : Set (Space a) := {x | x ∈ K.domain ∧ F.shift x < 1/2}

theorem cutDomain_open : IsOpen F.cutDomain :=
  (show AnalyticOnNhd ℝ F.shift K.domain from fun _ hx => F.shift_analytic hx).continuousOn.isOpen_inter_preimage
    K.domain_open isOpen_Iio

theorem arguments_analytic : AnalyticOnNhd ℝ F.arguments F.cutDomain := by
  intro x hx
  have hpos := D.arguments_positive hx.1
  have htime : F.shift x ∈ Ioo (0 : ℝ) 1 :=
    ⟨add_pos (div_pos F.cut_positive hpos.1) (div_pos F.cut_positive hpos.2),by linarith only [hx.2]⟩
  have hz : AnalyticAt ℝ (fun y => K.solution y (F.shift y)) x :=
    (kernel_interior_solution_analytic K _ ⟨hx.1,htime⟩).comp (analyticAt_id.prod (F.shift_analytic hx.1))
  have h := F.stateArguments_analytic hx.1 hz
  apply h.congr
  filter_upwards [K.domain_open.mem_nhds hx.1] with y hy
  exact (congrArg (mixedEquiv _ _ _).symm (F.arguments_layout hy)).symm.trans
    (ContinuousLinearEquiv.symm_apply_apply _ _)

def commonDomain : Set (Space a) := F.cutDomain ∩ F.arguments ⁻¹' F.source.room.kernel.domain

theorem commonDomain_open : IsOpen F.commonDomain :=
  F.arguments_analytic.continuousOn.isOpen_inter_preimage F.cutDomain_open F.source.room.kernel.domain_open

theorem commonDomain_actual (admitted : ∀ n, sequence n ∈ K.domain) :
    ∀ᶠ n in atTop, sequence (F.index n) ∈ F.commonDomain := by
  filter_upwards [F.middle_states,F.middle_admitted admitted] with n hs hn
  exact ⟨⟨admitted _,hs.2.1⟩,hn⟩

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
