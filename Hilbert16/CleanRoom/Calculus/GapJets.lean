import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.TaylorPoly
/-! # Vertical jets of the gap to a Taylor determination

A determination whose vertical jets follow the Taylor polynomial of a real reference of some order, compared with a
determination whose vertical background is the Taylor polynomial of a higher order of the same reference: the
vertical jets of their gap are of the size of the first omitted power of the height.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem iteratedDeriv_sub_of_contDiffAt {f g : ℝ → ℂ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) : iteratedDeriv n (f - g) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  have h := iteratedDerivWithin_sub (mem_univ x) uniqueDiffOn_univ hf.contDiffWithinAt hg.contDiffWithinAt
  simpa only [iteratedDerivWithin_univ] using h

theorem realTaylor_contDiff (N : ℕ) (f : ℝ → ℂ) (u : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (realTaylor N f u) := by
  rw [Hilbert16.FlagPaths.realTaylor_eq]
  exact ContDiff.sum fun j _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.pow j))

/-- The vertical background of a determination is smooth at the points of its domain. -/
theorem vertical_contDiffAt (S : BandDetermination P) {u v : ℝ} (inside : (u : ℂ) + Complex.I * (v : ℂ) ∈ S.domain)
    (i : Fin m) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) v := by
  have smoothAt : ContDiffAt ℝ (⊤ : ℕ∞) S.background ((u : ℂ) + Complex.I * (v : ℂ)) :=
    S.background_smooth.contDiffAt (S.domain_open.mem_nhds inside)
  have line : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact (contDiff_apply ℝ ℂ i).contDiffAt.comp v (smoothAt.comp v line.contDiffAt)

/-- The vertical jets of the gap between a determination which follows the Taylor polynomial of order `T` of a real
reference, and one whose vertical background is the Taylor polynomial of a higher order `N`. -/
theorem backgroundGap_jet_le {S D₀ : BandDetermination P} {u v : ℝ} {i : Fin m} {g : ℝ → ℂ} {T N p : ℕ}
    {bound M : ℝ} (inside : (u : ℂ) + Complex.I * (v : ℂ) ∈ S.domain)
    (vertical : ∀ w : ℝ, D₀.background ((u : ℂ) + Complex.I * (w : ℂ)) i = realTaylor N g u w)
    (order : T ≤ N) (hp : p ≤ T) (unit : |v| ≤ 1) (M0 : 0 ≤ M)
    (jets : ∀ e, T < e → e ≤ N → ‖realJet e g u‖ ≤ M)
    (close : ‖realJet p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) v -
      realJet p (realTaylor T g u) v‖ ≤ bound * |v| ^ (T + 1 - p)) :
    ‖iteratedDeriv p (backgroundGap S D₀ u i) v‖ ≤ (bound + ((N - T : ℕ) : ℝ) * M) * |v| ^ (T + 1 - p) := by
  have gapEq : backgroundGap S D₀ u i =
      (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) - realTaylor N g u := by
    funext w
    simp only [backgroundGap, Pi.sub_apply, vertical w]
  have hS : ContDiffAt ℝ p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) v :=
    (vertical_contDiffAt S inside i).of_le (by exact_mod_cast le_top)
  have hD : ContDiffAt ℝ p (realTaylor N g u) v :=
    ((realTaylor_contDiff N g u).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [gapEq, iteratedDeriv_sub_of_contDiffAt hS hD, ← Hilbert16.FlagPaths.realJet_eq_iteratedDeriv,
    ← Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
  have taylor := realJet_realTaylor_gap g u hp order unit M0 jets
  have split : realJet p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) v -
      realJet p (realTaylor N g u) v =
      (realJet p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) v - realJet p (realTaylor T g u) v) -
        (realJet p (realTaylor N g u) v - realJet p (realTaylor T g u) v) := by ring
  rw [split]
  exact (norm_sub_le _ _).trans ((add_le_add close taylor).trans_eq (by ring))

/-- With the height at most one, the jets of order at most two of the gap are of the size of the power `T - 1`. -/
theorem backgroundGap_jets_le {S D₀ : BandDetermination P} {u v : ℝ} {i : Fin m} {g : ℝ → ℂ} {T N : ℕ}
    {bound M : ℝ} (two : 2 ≤ T) (inside : (u : ℂ) + Complex.I * (v : ℂ) ∈ S.domain)
    (vertical : ∀ w : ℝ, D₀.background ((u : ℂ) + Complex.I * (w : ℂ)) i = realTaylor N g u w)
    (order : T ≤ N) (unit : |v| ≤ 1) (bound0 : 0 ≤ bound) (M0 : 0 ≤ M)
    (jets : ∀ e, T < e → e ≤ N → ‖realJet e g u‖ ≤ M)
    (close : ∀ p ≤ 2, ‖realJet p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) i) v -
      realJet p (realTaylor T g u) v‖ ≤ bound * |v| ^ (T + 1 - p)) :
    ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap S D₀ u i) v‖ ≤ (bound + ((N - T : ℕ) : ℝ) * M) * |v| ^ (T - 1) := by
  intro r hr
  have each := backgroundGap_jet_le inside vertical order (by omega : r ≤ T) unit M0 jets (close r hr)
  refine each.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_of_le_one (abs_nonneg v) unit (by omega)

end Hilbert16.CleanRoom
