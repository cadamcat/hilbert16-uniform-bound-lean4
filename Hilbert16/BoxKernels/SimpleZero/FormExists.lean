import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Branch
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.LinearizationProof
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FiniteNet
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OrdStateBounded
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OriginRoot
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RateLower
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
/-!
# Existence of the linearized clock form

A zero-exponent simple-root box whose tolerance is small against the fixed
analytic frame has the linearized clock form: the moving-root linearizer,
the diagonal splitting of the transverse coefficient, the clock `ρ`, the
profile change `Y = X exp(r H / b̄)` and the remainder field `g̃`, with
frame-uniform room. Source: 10-terminal.tex:100–121,196–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-- A zero-exponent simple-root box below a frame tolerance is covered by
finitely many root branches in linearized clock form, with common room.
Source: 10-terminal.tex:196–245. -/
theorem exists_simple_zero_form (F : TerminalAnalyticFrame) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ s : ℝ, 0 < s → ∃ η : ℝ, 0 < η ∧
      ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F → N.factor.FitsFrame F → N.clockPower ∈ F.clockPowers →
        (∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
            let p := fun j : Fin a => x (Fin.castAdd 2 j)
            let X := N.profiles.value p (P.coordinate x).1 1
            N.factor.value p X (root p X) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
            |(P.coordinate x).2 - root p X| < ε ∧
            N.factor.value p 0 (root p 0) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
            ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin) →
        N.clockPower = 0 → ∃ (n : ℕ) (Fm : Fin n → SimpleZeroForm N),
          (∀ i, (Fm i).radius = R ∧ (Fm i).rem.bound = M ∧ (Fm i).size ≤ s) ∧
          ∀ x ∈ P.region, ∃ i, x ∈ (Fm i).supp := by
  obtain ⟨ρ₁, ρ₂, M₁, C₁, hρ₁, hρ₂, hM₁, hC₁, hlin⟩ := exists_zero_linearization
    F.argumentCountBound (F.profilePowers.image Prod.fst) F.analyticBound (F.room / 2)
    (F.regularMargin / 2) F.analyticBound_positive (by linarith [F.room_positive])
    (by linarith [F.regularMargin_positive])
  obtain ⟨ηr, Cr, hηr, hCr, horig⟩ := realized_origin_root F
  obtain ⟨qm, hqm, hq⟩ := exists_rate_lower (F.profilePowers.image Prod.fst)
  set R := min (ρ₁ / 8) ρ₂ with hR
  have hRpos : 0 < R := lt_min (by linarith) hρ₂
  refine ⟨R, M₁, hRpos, hM₁, fun s hs => ?_⟩
  have hC₁pos : 0 < C₁ := by linarith
  set sz := min s (min (R / 64) (R * R * qm / (64 * M₁ * (F.profileCountBound + 1)))) with hszdef
  have hszpos : 0 < sz := lt_min hs (lt_min (by positivity) (by positivity))
  set η := min ηr (min (sz / C₁) (min (ρ₂ / (8 * C₁)) (min (ρ₁ / 4) (ρ₂ / (2 * Cr)))))
    with hηdef
  have hηpos : 0 < η := lt_min hηr (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  refine ⟨min F.room η, lt_min F.room_positive hηpos, ?_⟩
  intro d a A P ε hε hle₀ N hprof hfact hclock hsimple hlam
  have hle : ε ≤ η := hle₀.trans (min_le_right _ _)
  have hεR : ε ≤ N.factor.radius := (hle₀.trans (min_le_left _ _)).trans hfact.2.2
  have hεr : ε ≤ ηr := hle.trans (min_le_left _ _)
  have hεsz : ε ≤ sz / C₁ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hερ₂ : ε ≤ ρ₂ / (8 * C₁) :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hερ₁ : ε ≤ ρ₁ / 4 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hεCr : ε ≤ ρ₂ / (2 * Cr) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hδ : 0 < R := hRpos
  obtain ⟨n, xs, hxs, hcov⟩ := exists_finite_net P.region (ordState N) (ordState_bounded N) hδ
  have hbranch : ∀ i, ∃ Fm : SimpleZeroForm N, Fm.radius = R ∧ Fm.rem.bound = M₁ ∧
      Fm.size = sz ∧ ∀ x ∈ P.region,
        ‖N.factor.ordinary (fun l => x (Fin.castAdd 2 l)) -
          N.factor.ordinary (fun l => xs i (Fin.castAdd 2 l))‖ < ρ₁ / 2 →
        |(P.coordinate x).2 - (P.coordinate (xs i)).2| < ρ₂ → x ∈ Fm.supp := by
    intro i
    obtain ⟨ζ₀, hζclose, hpoly, hzero, hmargin⟩ :=
      horig N hε hεr hfact hsimple (xs i) (hxs i)
    have hrates : ∀ j, N.profiles.clockPower j ≠ 0 ∧
        N.profiles.clockPower j ∈ F.profilePowers.image Prod.fst := by
      intro j
      refine ⟨?_, Finset.mem_image.mpr ⟨_, hprof.2 j, rfl⟩⟩
      rcases N.profiles.nonconstant j with h | h
      · exact h
      · exact absurd (N.pure_time j) h
    obtain ⟨L⟩ := hlin N.factor.ordinaryCount N.profiles.count hfact.1 N.profiles.clockPower
      hrates N.factor.field hfact.2.1 _ ζ₀ hpoly hzero hmargin
    have hζ₀ : |ζ₀ - (P.coordinate (xs i)).2| < ρ₂ := by
      have h1 : Cr * ε ≤ ρ₂ / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Cr)).mp hεCr
        nlinarith
      linarith
    have h4 : 4 * C₁ * ε < ρ₂ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C₁)).mp hερ₂
      nlinarith
    have hszε : C₁ * ε ≤ sz := by
      have := (le_div_iff₀ hC₁pos).mp hεsz
      linarith
    have hroom : 64 * sz ≤ R := by
      have : sz ≤ R / 64 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hforce : ∀ j, 64 * sz * M₁ * (N.profiles.count + 1) ≤
        R * R * |(N.profiles.clockPower j : ℝ)| := by
      intro j
      have hsz3 : sz ≤ R * R * qm / (64 * M₁ * (F.profileCountBound + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hcnt : (N.profiles.count : ℝ) ≤ F.profileCountBound := by exact_mod_cast hprof.1
      have hqj : qm ≤ |(N.profiles.clockPower j : ℝ)| :=
        hq _ (hrates j).2 (hrates j).1
      have hden : 0 < 64 * M₁ * ((F.profileCountBound : ℝ) + 1) := by positivity
      have h1 : 64 * sz * M₁ * ((F.profileCountBound : ℝ) + 1) ≤ R * R * qm := by
        have := (le_div_iff₀ hden).mp hsz3
        linarith
      have h2 : 64 * sz * M₁ * ((N.profiles.count : ℝ) + 1) ≤
          64 * sz * M₁ * ((F.profileCountBound : ℝ) + 1) := by
        have : 0 ≤ 64 * sz * M₁ := by positivity
        nlinarith
      have h3 : R * R * qm ≤ R * R * |(N.profiles.clockPower j : ℝ)| :=
        mul_le_mul_of_nonneg_left hqj (by positivity)
      linarith
    exact branch_form_of_linearization F N hsimple hlam hεR hρ₁ hρ₂ hC₁ (hxs i) hζ₀ L hε h4
      (by linarith) hszpos hszε hroom hforce
  choose Fm hFm using hbranch
  refine ⟨n, Fm, fun i => ⟨(hFm i).1, (hFm i).2.1, (hFm i).2.2.1 ▸ min_le_left _ _⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcov x hx
  refine ⟨i, (hFm i).2.2.2 x hx ?_ ?_⟩
  · have h1 : dist (ordState N x).1 (ordState N (xs i)).1 < R :=
      lt_of_le_of_lt (le_max_left _ _) hi
    rw [dist_eq_norm] at h1
    exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (by linarith))
  · have h1 : dist (ordState N x).2 (ordState N (xs i)).2 < R :=
      lt_of_le_of_lt (le_max_right _ _) hi
    rw [Real.dist_eq] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)

end Hilbert16.BoxKernels
