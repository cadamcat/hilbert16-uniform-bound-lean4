import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Branch readings: `realized_on_branch`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-- Replacing the state of a factor argument. -/
theorem arguments_state_update {k r : ℕ} (ω : Space k) (X : Space r) (z u : ℝ) :
    (Fin.append (Fin.append ω X) (fun _ : Fin 1 => u) : Space (k + r + 1)) =
      Function.update (Fin.append (Fin.append ω X) (fun _ : Fin 1 => z)) (Fin.last _) u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.update_self]
    exact Fin.append_right (u := Fin.append ω X) (v := fun _ : Fin 1 => u) 0
  · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    exact (Fin.append_left (Fin.append ω X) (fun _ : Fin 1 => u) j).trans
      (Fin.append_left (Fin.append ω X) (fun _ : Fin 1 => z) j).symm

/-- The realized root of a simple-root box is a zero of the complex factor at
the complexified realized argument, when the tolerance is below the factor
room (the root argument then stays in the larger room, where the factor is
real on real points). Source: 09-subdivision.tex:365–401. -/
theorem realized_complex_root (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius) {x : Space (a + 2)} (hx : x ∈ P.region) :
    ∃ ζ : ℝ, |(P.coordinate x).2 - ζ| < ε ∧
      N.factor.field.value (setStateC
        (complexify (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))) (ζ : ℂ)) = 0 := by
  obtain ⟨root, hroot, -⟩ := hsimple
  obtain ⟨hzero, -, hnear, -, -⟩ := hroot x hx
  set p : Space a := fun i => x (Fin.castAdd 2 i) with hp
  set X := N.profiles.value p (P.coordinate x).1 1 with hX
  set r := root p X with hr
  refine ⟨r, hnear, ?_⟩
  set q := boxArg N p (P.coordinate x) with hq
  have hqR : N.factor.arguments p X r = Function.update q (Fin.last _) r :=
    arguments_state_update _ _ _ _
  have hset : setStateC (complexify q) (r : ℂ) = complexify (N.factor.arguments p X r) := by
    rw [hqR]
    funext i
    by_cases hi : i = Fin.last _
    · subst hi; simp [setStateC, complexify]
    · simp [setStateC, complexify, Function.update_of_ne hi]
  rw [hset]
  have hroom := N.room x hx
  have hdist : dist (complexify (N.factor.arguments p X r)) (complexify q) < ε := by
    rw [dist_eq_norm]
    have e : complexify (N.factor.arguments p X r) - complexify q =
        complexify (N.factor.arguments p X r - q) := by
      funext l; simp [complexify]
    rw [e, Hilbert16.TerminalAnnuli.norm_complexify]
    have hεpos : 0 < ε := (abs_nonneg _).trans_lt hnear
    refine (pi_norm_lt_iff hεpos).mpr fun i => ?_
    rw [hqR]
    by_cases hi : i = Fin.last _
    · subst hi
      have hl : q (Fin.last _) = (P.coordinate x).2 := boxArg_last p (P.coordinate x)
      simp only [Pi.sub_apply, Function.update_self, hl, Real.norm_eq_abs]
      rw [abs_sub_comm]; exact hnear
    · simp [Function.update_of_ne hi, hεpos]
  have hdom : complexify (N.factor.arguments p X r) ∈ N.factor.field.domain := by
    apply N.factor.larger_room
    rw [Metric.mem_ball] at hroom ⊢
    calc dist (complexify (N.factor.arguments p X r)) N.factor.center
        ≤ dist (complexify (N.factor.arguments p X r)) (complexify q) +
          dist (complexify q) N.factor.center := dist_triangle _ _ _
      _ < ε + N.factor.radius := add_lt_add hdist hroom
      _ ≤ 2 * N.factor.radius := by linarith
  have him := N.factor.field.real_values _ hdom
  have hre : (N.factor.field.value (complexify (N.factor.arguments p X r))).re = 0 := hzero
  exact Complex.ext hre him

/-- A realized point whose state is within `3ρ₂` of `ζ₀` follows the selected
root: its own root lies in the uniqueness disc. Source: 10-terminal.tex:196–218. -/
theorem realized_on_branch (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) {x : Space (a + 2)} (hx : x ∈ P.region)
    (hω : ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω₀‖ < ρ₁)
    (hz : |(P.coordinate x).2 - ζ₀| < 3 * ρ₂) :
    |(P.coordinate x).2 - L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| < ε := by
  obtain ⟨ζ, hζz, hζ0⟩ := realized_complex_root F hsimple hεR hx
  have hεpos : 0 < ε := (abs_nonneg _).trans_lt hζz
  have hερ : ε < ρ₂ := by nlinarith
  have hbase : complexify (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) ∈
      baseBoxC (complexify ω₀) ρ₁ :=
    complexify_mem_baseBoxC (by rw [boxArg_ord]; exact hω)
      ((realized_prof_norm hx hεpos).trans (by linarith))
  have hnear : ‖(ζ : ℂ) - (ζ₀ : ℂ)‖ < 4 * ρ₂ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |ζ - ζ₀| ≤ |ζ - (P.coordinate x).2| + |(P.coordinate x).2 - ζ₀| := abs_sub_le _ _ _
      _ < ε + 3 * ρ₂ := by rw [abs_sub_comm]; exact add_lt_add hζz hz
      _ < 4 * ρ₂ := by linarith
  have heq := L.root_unique _ hbase ζ hnear hζ0
  have hr : L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) = ζ := by
    unfold rRoot; rw [← heq, Complex.ofReal_re]
  rw [hr]; exact hζz

end ZeroLinearization

end Hilbert16.BoxKernels
