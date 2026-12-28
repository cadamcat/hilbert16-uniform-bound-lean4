import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Branch
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.LinearizationProof
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FiniteNet
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OrdStateBounded
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OriginRoot
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
/-!
# Existence of the additive action form

A simple-root box with nonzero time exponent whose tolerance is small against
the fixed analytic frame has the additive action form: the moving-root
linearizer, the diagonal inversion of the transverse coefficient, the shift
`h`, the action, the invariant `γ`, the profile change `Y = X h^r` and the
remainder and coefficient fields, with frame-uniform room: the radius and the field bound are fixed by the
frame, and the size bound of the realized readings is as small as wanted once
the tolerance is small.
Source: 10-terminal.tex:100–121, 196–218, 266–316.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-- A simple-root box with nonzero time exponent below a frame tolerance has
the additive action form. Source: 10-terminal.tex:266–316. -/
theorem exists_simple_nonzero_form (F : TerminalAnalyticFrame) :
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
        N.clockPower ≠ 0 → ∃ (n : ℕ) (Fm : Fin n → SimpleNonzeroForm N),
          (∀ i, (Fm i).radius = R ∧ (Fm i).remA.bound = M ∧ (Fm i).size ≤ s) ∧
          ∀ x ∈ P.region, ∃ i, x ∈ (Fm i).supp := by
  obtain ⟨ρ₁, ρ₂, ρ₃, M₁, C₁, M₂, C₂, hρ₁, hρ₂, hρ₃, hM₁, hC₁, hM₂, hC₂, hlin⟩ :=
    exists_nonzero_linearization F.argumentCountBound (F.profilePowers.image Prod.fst)
      F.clockPowers F.analyticBound (F.room / 2) (F.regularMargin / 2) F.analyticBound_positive
      (by linarith [F.room_positive]) (by linarith [F.regularMargin_positive])
  obtain ⟨ηr, Cr, hηr, hCr, horig⟩ := realized_origin_root F
  set R := min (ρ₁ / 8) ρ₃ with hR
  have hRpos : 0 < R := lt_min (by linarith) hρ₃
  refine ⟨R, M₂, hRpos, hM₂, fun s hs => ?_⟩
  have hC₁pos : 0 < C₁ := by linarith
  have hC₂pos : 0 < C₂ := by linarith
  set Cm := max C₁ C₂ with hCm
  have hCmpos : 0 < Cm := lt_of_lt_of_le hC₁pos (le_max_left _ _)
  set sz := min s (R / 64) with hszdef
  have hszpos : 0 < sz := lt_min hs (by positivity)
  set η := min ηr (min (sz / Cm) (min (ρ₂ / (8 * C₁)) (min (ρ₁ / 4)
    (min (ρ₂ / (2 * Cr)) (ρ₃ / (2 * C₂)))))) with hηdef
  have hηpos : 0 < η := lt_min hηr (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  refine ⟨min F.room η, lt_min F.room_positive hηpos, ?_⟩
  intro d a A P ε hε hle₀ N hprof hfact hclock hsimple hlam
  have hle : ε ≤ η := hle₀.trans (min_le_right _ _)
  have hεR : ε ≤ N.factor.radius := (hle₀.trans (min_le_left _ _)).trans hfact.2.2
  have hεr : ε ≤ ηr := hle.trans (min_le_left _ _)
  have hεsz : ε ≤ sz / Cm := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hερ₂ : ε ≤ ρ₂ / (8 * C₁) :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hερ₁ : ε ≤ ρ₁ / 4 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hεCr : ε ≤ ρ₂ / (2 * Cr) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hερ₃ : ε ≤ ρ₃ / (2 * C₂) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hδ : 0 < min R ρ₂ := lt_min hRpos hρ₂
  obtain ⟨n, xs, hxs, hcov⟩ := exists_finite_net P.region (ordState N) (ordState_bounded N) hδ
  have hbranch : ∀ i, ∃ Fm : SimpleNonzeroForm N, Fm.radius = R ∧ Fm.remA.bound = M₂ ∧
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
    obtain ⟨L, ⟨Z⟩⟩ := hlin N.factor.ordinaryCount N.profiles.count hfact.1 N.profiles.clockPower
      hrates N.clockPower hclock hlam N.factor.field hfact.2.1 _ ζ₀ hpoly hzero hmargin
    have hζ₀ : |ζ₀ - (P.coordinate (xs i)).2| < ρ₂ := by
      have h1 : Cr * ε ≤ ρ₂ / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Cr)).mp hεCr
        nlinarith
      linarith
    have h4 : 4 * C₁ * ε < ρ₂ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C₁)).mp hερ₂
      nlinarith
    have h3 : C₂ * ε < ρ₃ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hερ₃
      nlinarith
    have hCmε : Cm * ε ≤ sz := by
      have := (le_div_iff₀ hCmpos).mp hεsz
      linarith
    have hszε : C₁ * ε ≤ sz :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le).trans hCmε
    have hszε₂ : C₂ * ε ≤ sz :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le).trans hCmε
    have hroom : 64 * sz ≤ R := by
      have : sz ≤ R / 64 := min_le_right _ _
      linarith
    exact nonzero_branch_form_of_linearization F N hsimple hlam hεR hρ₁ hρ₂ hρ₃ hC₁ hC₂ (hxs i) hζ₀
      L Z hε h4 (by linarith) h3 hszpos hszε hszε₂ hroom
  choose Fm hFm using hbranch
  refine ⟨n, Fm, fun i => ⟨(hFm i).1, (hFm i).2.1, (hFm i).2.2.1 ▸ min_le_left _ _⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcov x hx
  refine ⟨i, (hFm i).2.2.2 x hx ?_ ?_⟩
  · have h1 : dist (ordState N x).1 (ordState N (xs i)).1 < min R ρ₂ :=
      lt_of_le_of_lt (le_max_left _ _) hi
    rw [dist_eq_norm] at h1
    exact lt_of_lt_of_le h1 ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
  · have h1 : dist (ordState N x).2 (ordState N (xs i)).2 < min R ρ₂ :=
      lt_of_le_of_lt (le_max_right _ _) hi
    rw [Real.dist_eq] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)

end Hilbert16.BoxKernels
