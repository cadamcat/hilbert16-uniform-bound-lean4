import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
/-! # Free-node formulas independent of the selected path domain -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A particular explicit path family has global continuation formulas.
This is a property of its chosen constructor; it is not inferred from
its domain-restricted rules alone.
Source: 02-flags.tex:288–336,429–487. -/
def ExplicitFlagPaths.GlobalRules {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) : Prop :=
  ∀ q l, GlobalFreeNodeRule A (X.subsequence q) (X.path q) B (X.tuning q) l

/-- A tuning is small for the signature: at most one, and `8 m` times it is at most every positive coefficient. The
tunings of the caps of one owner, at most `m` of them, then sum to at most an eighth of the coefficient of its leading
child, so the gap of the owner and its capped node grows at most a fixed number of times faster than the logarithm of
the capped node. The explicit paths send their tunings to zero, so a tail of them has small tunings.
Source: `02-flags.tex:305–322`. -/
def FlagSignature.SmallTuning {m k : ℕ} (F : FlagSignature m k) (t : ℝ) : Prop :=
  t ≤ 1 ∧ ∀ r j, 0 < F.coefficient r j → 8 * (m : ℝ) * t ≤ F.coefficient r j

theorem FlagSignature.SmallTuning.le_one {m k : ℕ} {F : FlagSignature m k} {t : ℝ} (h : F.SmallTuning t) : t ≤ 1 :=
  h.1

/-- Tunings tending to zero are eventually small. -/
theorem FlagSignature.eventually_smallTuning {m k : ℕ} (F : FlagSignature m k) {α : Type*} {f : Filter α}
    {τ : α → ℝ} (h : Filter.Tendsto τ f (nhds 0)) : ∀ᶠ x in f, F.SmallTuning (τ x) := by
  have hm : Filter.Tendsto (fun x => 8 * (m : ℝ) * τ x) f (nhds 0) := by
    simpa only [mul_zero] using h.const_mul (8 * (m : ℝ))
  have hcoeff : ∀ᶠ x in f, ∀ r j, 0 < F.coefficient r j → 8 * (m : ℝ) * τ x ≤ F.coefficient r j := by
    refine Filter.eventually_all.mpr fun r => Filter.eventually_all.mpr fun j => ?_
    by_cases hrj : 0 < F.coefficient r j
    · exact (hm.eventually (eventually_le_nhds hrj)).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ h => absurd h hrj
  exact ((h.eventually (eventually_le_nhds one_pos)).and hcoeff).mono fun _ hx => hx

/-- Along explicit paths the tunings are eventually small at every free node. -/
theorem ExplicitFlagPaths.eventually_smallTuning {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    (X : ExplicitFlagPaths A B) : ∀ᶠ q in Filter.atTop, ∀ l, F.SmallTuning (X.tuning q l) :=
  Filter.eventually_all.mpr fun l => F.eventually_smallTuning (X.tuning_zero l)

end Hilbert16.Blueprint
