import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Real bounds on the retained native path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The real logarithms of two determinations with the same free
functions and real backgrounds agree on their common ray, by the
triangular flag rule. Source: `02-flags.tex:289–364`. -/
theorem FreePath.referenceLog_eq_of_commonRay (P Q : FreePath F) (free : P.freeLog = Q.freeLog)
    (background : P.referenceBackground = Q.referenceBackground)
    {t : ℝ} (pPast : P.start < t) (qPast : Q.start < t) (i : Fin m) :
    P.referenceLog i t = Q.referenceLog i t := by
  suffices all : ∀ distance (i : Fin m), m - i.val = distance → P.referenceLog i t = Q.referenceLog i t from
    all _ i rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro i hi
    by_cases independent : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := independent
      rw [P.free_agreement l t pPast, Q.free_agreement l t qPast, free]
    · rw [P.dependent_agreement i t pPast independent, Q.dependent_agreement i t qPast independent, background]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases later : i < j
      · have next : m - j.val < distance := by
          have := j.isLt
          have := Fin.lt_def.mp later
          omega
        rw [earlier _ next j rfl]
      · simp only [F.triangular i j (le_of_not_gt later), zero_mul]

/-- At the same real column the retained free path's independently
specified reference jets give its actual background value and speed.
Source: `02-flags.tex:352–364`; `04-calculus.tex:141–158`. -/
theorem ControlledBackground.real_value_rate_of_reference {J : ℕ}
    (B : ControlledBackground J) (P : FreePath F) (i : Fin m) {u : ℝ}
    (reference : B.reference = fun t => (P.referenceBackground t i : ℂ))
    (inside : (u : ℂ) ∈ B.domain) :
    |P.referenceBackground u i| ≤ B.constant ∧
      |deriv (fun t => P.referenceBackground t i) u| ≤ B.constant := by
  have height : ∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ B.domain := ⟨0, by simpa using inside⟩
  have value := B.real_jet_bound 0 (Nat.zero_le _) u height
  have speed := B.real_jet_bound 1 (by omega) u height
  have diff : DifferentiableAt ℝ (fun t => P.referenceBackground t i) u :=
    ((contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp)) u
  have cast : HasDerivAt (fun t => (P.referenceBackground t i : ℂ))
      ((deriv (fun t => P.referenceBackground t i) u : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u diff.hasDerivAt
  change ‖B.reference u‖ ≤ B.constant at value
  change ‖deriv B.reference u‖ ≤ B.constant at speed
  rw [reference, Complex.norm_real, Real.norm_eq_abs] at value
  rw [reference, cast.deriv, Complex.norm_real, Real.norm_eq_abs] at speed
  exact ⟨value, speed⟩

variable {Tag : Type} {n n₀ : ℕ} {b : Space n} {b₀ : Space n₀} {C : PacketCore Tag F n₀ b₀}
  {R : PacketRequest m n k b} {ι : Type}

/-- The original comparison family pays the uniform lower real bounds
for a native chart path from its retained free functions and its actual
controlled background references. Source: `02-flags.tex:352–387`;
`04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_nativeColumnFloors (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) {T : ℝ} (hT : 0 < T) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (Q : FreePath F) (B : Fin m → ControlledBackground R.taylorOrder),
          Q.start = (A.test a).path.start → Q.freeLog = (A.test a).path.freeLog →
          (∀ i, (B i).reference = fun u => (Q.referenceBackground u i : ℂ)) →
          (∀ i, (t : ℂ) ∈ (B i).domain) → (∀ i, (B i).constant ≤ M) →
          (∀ i, T ≤ Q.referenceLog i t ∧ T ≤ Q.rate i t) ∧
          ∀ i j, i < j →
            T ≤ Q.referenceLog i t - Q.referenceLog j t ∧ T ≤ Q.rate i t - Q.rate j t := by
  obtain ⟨H, common, all⟩ := controlledFamily_preparedAllFloors anchors A hM hT
  refine ⟨H, common, ?_⟩
  intro a t late ready Q B start free reference inside constant
  let old := A.test a
  let P := FreePath.withReferenceBackground old.path Q.referenceBackground Q.referenceBackground_smooth
  have started : old.path.start < t :=
    (old.geometry.path_start.trans old.geometry_backstep.le).trans_lt late
  have startedQ : Q.start < t := start.symm ▸ started
  have sameLog (i : Fin m) : Q.referenceLog i =ᶠ[𝓝 t] P.referenceLog i := by
    filter_upwards [Ioi_mem_nhds startedQ, Ioi_mem_nhds started] with u hu past
    exact FreePath.referenceLog_eq_of_commonRay Q P free rfl hu past i
  have value (i : Fin m) : Q.referenceLog i t = P.referenceLog i t := (sameLog i).eq_of_nhds
  have speed (i : Fin m) : Q.rate i t = P.rate i t := (sameLog i).deriv_eq
  have bounded (i : Fin m) :
      |Q.referenceBackground t i| ≤ M ∧ |deriv (fun u => Q.referenceBackground u i) t| ≤ M := by
    have received := ControlledBackground.real_value_rate_of_reference (B i) Q i (reference i) (inside i)
    exact ⟨received.1.trans (constant i), received.2.trans (constant i)⟩
  obtain ⟨rows, gaps⟩ := all a t late ready Q.referenceBackground Q.referenceBackground_smooth bounded
  refine ⟨fun i => ?_, fun i j ordered => ?_⟩
  · rw [value i, speed i]
    exact rows i
  · rw [value i, value j, speed i, speed j]
    exact gaps i j ordered

#print axioms FreePath.referenceLog_eq_of_commonRay
#print axioms ControlledBackground.real_value_rate_of_reference
#print axioms controlledFamily_nativeColumnFloors

end Hilbert16.CleanRoom
