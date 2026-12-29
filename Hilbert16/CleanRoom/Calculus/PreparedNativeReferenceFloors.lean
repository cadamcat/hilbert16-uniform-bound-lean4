import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
/-! # Real bounds on the retained native path -/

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

end Hilbert16.CleanRoom
