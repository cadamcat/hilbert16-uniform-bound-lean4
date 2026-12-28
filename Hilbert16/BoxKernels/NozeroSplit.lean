import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.Catalog
import Hilbert16.BoxKernels.ZeroNozero.ZCatalog
/-!
# Nozero boxes split by the time exponent

A nozero box with zero time exponent has the regular base `b f(0, z)` and the
one-rate perturbation by the endpoint layers; a nonzero time exponent makes
the coefficient `B τ^λ` itself an endpoint layer, so the normalized field
has zero base. Each case has its own tolerance; the nozero tolerance is the
smaller one.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

/-- The center hypothesis of a nozero box: the state stays within the
tolerance of a field-only center and the factor stays away from zero by the
frame margin. Source: 09-subdivision.tex:365-401; 10-terminal.tex:143-151. -/
def NozeroCenter {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (F : TerminalAnalyticFrame) (N : TerminalBoxForm P ε) : Prop :=
  ∃ center : Space a → ℝ, ∀ x ∈ P.region,
    |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
    F.regularMargin ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2|

/-- A nozero box with zero time exponent has a finite terminal catalog: short
passages by the ordinary normalized transfer `z_s = b f(X, z)`, long passages
by the regular one-rate model with base `b f(0, z)` and rate `L`.
Source: 10-terminal.tex:159-178. -/
theorem terminal_box_nozero_zero_catalog (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F → N.factor.FitsFrame F → N.clockPower ∈ F.clockPowers →
        NozeroCenter F N → N.clockPower = 0 → P.HasLiteralChartAtlas →
        Nonempty (TerminalPieceCatalog P) := by
  have hm := F.regularMargin_positive
  have hr := F.room_positive
  have hB := F.analyticBound_positive
  refine ⟨min (F.regularMargin * F.room / (128 * F.analyticBound)) (F.room / 4), by positivity, ?_⟩
  intro d a A P ε hε hle N _ hfactor _ hcenter hlam hchart
  obtain ⟨center, hcen⟩ := hcenter
  obtain ⟨L0⟩ := hchart
  have hle1 : ε ≤ F.regularMargin * F.room / (128 * F.analyticBound) :=
    hle.trans (min_le_left _ _)
  have hle2 : ε ≤ F.room / 4 := hle.trans (min_le_right _ _)
  have hbound : N.factor.field.bound ≤ F.analyticBound := hfactor.2.1
  have hroom : F.room ≤ N.factor.radius := hfactor.2.2
  have hsmall : 128 * ε * N.factor.field.bound ≤ F.regularMargin * N.factor.radius := by
    have h1 : ε * (128 * F.analyticBound) ≤ F.regularMargin * F.room := by
      rwa [le_div_iff₀ (by positivity)] at hle1
    have h2 : 128 * ε * N.factor.field.bound ≤ 128 * ε * F.analyticBound :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have h3 : F.regularMargin * F.room ≤ F.regularMargin * N.factor.radius :=
      mul_le_mul_of_nonneg_left hroom hm.le
    linarith
  exact nozero_zero_catalog_core N hm center hcen L0 hε hlam hsmall (by linarith)

/-- A nozero box with nonzero time exponent has a finite terminal catalog:
the coefficient `B τ^λ` is a further endpoint layer, long passages use the
zero-base regular one-rate model with rate `L`, short passages the ordinary
equation with the bounded prefactor `L B τ_e^λ`.
Source: 10-terminal.tex:179-194. -/
theorem terminal_box_nozero_power_catalog (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F → N.factor.FitsFrame F → N.clockPower ∈ F.clockPowers →
        NozeroCenter F N → N.clockPower ≠ 0 → P.HasLiteralChartAtlas →
        Nonempty (TerminalPieceCatalog P) := by
  have hm := F.regularMargin_positive
  have hr := F.room_positive
  have hB := F.analyticBound_positive
  refine ⟨min (F.regularMargin * F.room / (8 * F.analyticBound)) (F.room / 4), by positivity, ?_⟩
  intro d a A P ε hε hle N _ hfactor _ hcenter hlam hchart
  obtain ⟨center, hcen⟩ := hcenter
  obtain ⟨L0⟩ := hchart
  have hle1 : ε ≤ F.regularMargin * F.room / (8 * F.analyticBound) := hle.trans (min_le_left _ _)
  have hle2 : ε ≤ F.room / 4 := hle.trans (min_le_right _ _)
  have hbound : N.factor.field.bound ≤ F.analyticBound := hfactor.2.1
  have hroom : F.room ≤ N.factor.radius := hfactor.2.2
  have hsmall : 3 * ε * N.factor.field.bound / F.regularMargin < N.factor.radius / 2 := by
    rw [div_lt_iff₀ hm]
    have h1 : ε * (8 * F.analyticBound) ≤ F.regularMargin * F.room := by
      rwa [le_div_iff₀ (by positivity)] at hle1
    have hb0 : 0 < N.factor.field.bound := N.factor.field.bound_positive
    have h2 : 3 * ε * N.factor.field.bound ≤ 3 * ε * F.analyticBound :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    nlinarith
  exact nozero_power_catalog_core N hm center hcen L0 hε hlam hsmall (by linarith)

/-- The nozero box catalog from the two time-exponent cases.
Source: 10-terminal.tex:143-194. -/
theorem terminal_box_nozero_catalog_of_cases (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F →
        N.factor.FitsFrame F →
        N.clockPower ∈ F.clockPowers →
        (∃ center : Space a → ℝ, ∀ x ∈ P.region,
          |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
          F.regularMargin ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
            (P.coordinate x).2|) →
        P.HasLiteralChartAtlas →
        Nonempty (TerminalPieceCatalog P) := by
  obtain ⟨η₀, hη₀, h₀⟩ := terminal_box_nozero_zero_catalog F
  obtain ⟨η₁, hη₁, h₁⟩ := terminal_box_nozero_power_catalog F
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, ?_⟩
  intro d a A P ε hε hle N hprof hfactor hclock hcenter hchart
  rcases eq_or_ne N.clockPower 0 with hpow | hpow
  · exact h₀ d a A P ε hε (hle.trans (min_le_left _ _)) N hprof hfactor hclock hcenter hpow hchart
  · exact h₁ d a A P ε hε (hle.trans (min_le_right _ _)) N hprof hfactor hclock hcenter hpow hchart

end Hilbert16.BoxKernels
