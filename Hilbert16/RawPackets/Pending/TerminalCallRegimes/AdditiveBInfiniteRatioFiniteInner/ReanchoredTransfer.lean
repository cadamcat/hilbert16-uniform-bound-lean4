import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.PhysicalSegment
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.PhysicalStateRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Exact source-backed transfers of original additive subintervals

The constructed canonical kernel receives the reanchored independent
tuple. Its solution is the original physical subtrajectory, so its output
is the original state at the final action coordinate.
Source: 06-additive.tex:62–86; 10-terminal.tex:890–945,973–1029;
11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The original physical trajectory solves the exact canonical
reanchored additive equation, with every independent source profile. -/
theorem reanchored_additive_equation {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (reanchoredPhysicalState C x s h)
      (addBFormula S (reanchoredPoint (S := S) C x s h) t (reanchoredPhysicalState C x s h t)) t := by
  have hder := reanchored_physical_derivative C hx hs hh hend ht
  have hv := action_point_positive C hx hs
  have hmem := reanchored_physical_point_mem C hx hs hh ht
  have hw : 0 < reanchoredPhysicalPoint C x s h t := hv.trans_le hmem.1
  have hprofiles := reanchored_profiles C hx hs hh _ hw
  let L := additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
  let y := reanchoredPoint (S := S) C x s h
  let p := certOuterEndpoint S.slow.count S.left.count S.right.count S.ordinaryDimension y
  change HasDerivAt (reanchoredPhysicalState C x s h)
    ((p - (L y).1) * S.field.realValue (Fin.append (Fin.append (Fin.append
      (Fin.append (slowProfiles S.slow (L y).1 (L y).2.1 ( (L y).1 + t * (p - (L y).1)) (L y).2.2.2.1)
        (additiveLeftProfiles S.left S.leftPower (L y).1 (L y).2.2.1
          ((L y).1 + t * (p - (L y).1)) (L y).2.2.2.2.1))
        (additiveRightProfiles S.right S.rightPower (L y).1 (L y).2.1 (L y).2.2.1
          ((L y).1 + t * (p - (L y).1)) (L y).2.2.2.2.2.1))
        (fun _ : Fin 1 => reanchoredPhysicalState C x s h t)) (L y).2.2.2.2.2.2.2)) t
  have hl : L y = reanchoredLayout C x s h := reanchoredPoint_layout C x s h
  have hp : p = additiveBActionPoint C x (s + h) := reanchored_canonical_endpoint C hx hs hh
  rw [hl, hp]
  rcases ho : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [reanchoredLayout, ho] at hprofiles ⊢
  simp only [ho] at hder
  change HasDerivAt (reanchoredPhysicalState C x s h)
    ((additiveBActionPoint C x (s + h) - additiveBActionPoint C x s) * S.field.realValue
      (Fin.append (Fin.append (Fin.append (Fin.append
        (slowProfiles S.slow _ _ (reanchoredPhysicalPoint C x s h t) _)
        (additiveLeftProfiles S.left S.leftPower _ _ (reanchoredPhysicalPoint C x s h t) _))
        (additiveRightProfiles S.right S.rightPower _ _ _ (reanchoredPhysicalPoint C x s h t) _))
        (fun _ : Fin 1 => reanchoredPhysicalState C x s h t)) η)) t
  rw [hprofiles.1, hprofiles.2.1, hprofiles.2.2]
  exact hder

/-- The canonical source transfer is exactly the original output state.
Its state-room hypothesis is an estimate on the original action tube. -/
theorem reanchored_source_transfer {xseq : ℕ → Space a}
    (D : InfiniteRatioCenterData C xseq) (Q : ResidualSourceKernel D.spec)
    {x : Space a} (hx : x ∈ K.domain) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : reanchoredPoint (S := S) C x s h ∈ Q.kernel.domain)
    (hstate : ∀ u ∈ Icc s (s + h), |additiveBActionState C x u - D.reference| < D.spec.stateRadius) :
    Q.kernel.transfer (reanchoredPoint (S := S) C x s h) = additiveBActionState C x (s + h) := by
  refine (Q.unique _ had (reanchoredPhysicalState C x s h) ?_ ?_ ?_).trans
    (reanchoredPhysicalState_one C x s h)
  · rw [reanchoredPhysicalState_zero]
    change additiveBActionState C x s =
      (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
        (reanchoredPoint (S := S) C x s h)).2.2.2.2.2.2.1
    rw [reanchoredPoint_layout]
    rfl
  · exact fun t ht => reanchored_additive_equation C hx hs hh hend ht
  · exact reanchored_physical_state_room C hx hs hh hstate

/-- The actual selected source and its already proved middle estimates
supply every state-tube premise of the old transfer identity. Numerical
admission of the transformed tuple remains a separate clock/profile task. -/
theorem center_source_middle_transfer {x : ℕ → Space a}
    (D : InfiniteRatioCenterData C x) (Q : ResidualSourceKernel D.spec)
    (hx : ∀ n, x n ∈ K.domain) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop,
      2 * T < additiveBActionLength C (x (D.subsequence n)) ∧
      ∀ s h : ℝ, T ≤ s → 0 ≤ h → s + h ≤ additiveBActionLength C (x (D.subsequence n)) - T →
        reanchoredPoint (S := S) C (x (D.subsequence n)) s h ∈ Q.kernel.domain →
        Q.kernel.transfer (reanchoredPoint (S := S) C (x (D.subsequence n)) s h) =
          additiveBActionState C (x (D.subsequence n)) (s + h) := by
  obtain ⟨T, hT, hroom⟩ := D.source_middle_room Q
  refine ⟨T, hT, ?_⟩
  filter_upwards [hroom] with n hn
  refine ⟨hn.1, ?_⟩
  intro s h hs hh hend had
  apply reanchored_source_transfer C D Q (hx _) (hT.le.trans hs) hh
    (by linarith only [hend, hT]) had
  intro u hu
  have hu' : u ∈ Icc T (additiveBActionLength C (x (D.subsequence n)) - T) :=
    ⟨hs.trans hu.1, hu.2.trans hend⟩
  have hstate := (hn.2.2 u hu').1
  exact hstate.trans Q.certificate.inputRadius_small

end Hilbert16.RawPackets.AdditiveBActionNormalization
