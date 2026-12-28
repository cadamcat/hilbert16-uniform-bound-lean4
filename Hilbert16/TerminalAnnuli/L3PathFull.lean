import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathLinks
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3StraightBound
import Hilbert16.TerminalAnnuli.L3UBase
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.L3ZeroCommon
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The full path package of a small-slope cell

For an increasing piece of an actual path in a straightening cell, with the
amplitude of the cell sign and slope at most two thirds of the cell slope,
the letter point lies in the analytic-slope base, the letter values are the
path values, the letter slope is `κ s` with `0 < s ≤` cell slope, the
straightened profiles are below `y₀ = ε e^{2πDβmax}`, and the straightened
state stays within `s K (2 r y₀)(4/a_m)` of its drift.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The straightened profile bound of a cell. -/
def L3CellData.y0 {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N) :
    ℝ := ε * Real.exp (Z.T.βmax * (2 * π * Z.T.D))

/-- The full path package. -/
theorem l3_path_full {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (hRβ : R.βmax = Z.T.βmax)
    (hry : (N.profiles.count : ℝ) * Z.y0 < Z.T.rF) (hy0r : Z.y0 < Z.T.rF)
    (hsmallK : R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4)
    (i j : Fin C.count) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4))
    (hdomL : Fin.append (C.param V) (planeCoordinates (γ α)) ∈ C.domain i)
    (hdomR : Fin.append (C.param V) (planeCoordinates (γ β)) ∈ C.domain j)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hslope : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ R.slope) :
    Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈ gUBase Z.G i j Z.T Z.L (l3aq C N) ∧
    ∃ W : ℝ → ℝ, ∃ s : ℝ, 0 < s ∧ s ≤ R.slope ∧
      gΘL (G := Z.G) i (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
        (C.sign : ℝ) * logClockAlong P V γ α ∧
      gΥL (G := Z.G) i (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
        Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
          (W ((C.sign : ℝ) * logClockAlong P V γ α)) ∧
      gΘR (G := Z.G) j (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
        (C.sign : ℝ) * logClockAlong P V γ β ∧
      gΥR (G := Z.G) j (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
        Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
          (W ((C.sign : ℝ) * logClockAlong P V γ β)) ∧
      gPhat Z.G i Z.T Z.L (l3aq C N) (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) =
        (κ : ℝ) * s ∧
      (∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
        ∀ j, |logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
          (Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
            (W ϑ)) j| ≤ Z.y0) ∧
      (∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
        HasDerivAt (fun θ => Z.T.straightState (N.factor.ordinary (A.parameter V))
            (annulusChiD N (A.parameter V)) (W θ))
          (((κ : ℝ) * s) * Z.T.field.realValue (Fin.append (Fin.append
            (N.factor.ordinary (A.parameter V))
            (logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
              (Z.T.straightState (N.factor.ordinary (A.parameter V))
                (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ ∧
        Z.T.flatField.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
            (logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
              (Z.T.straightState (N.factor.ordinary (A.parameter V))
                (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ))) =
          Z.T.field.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
            (logTrajProfiles (l3aq C N) N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
              (Z.T.straightState (N.factor.ordinary (A.parameter V))
                (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))) ∧
      (∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
        |Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
            (W ϑ) -
          Z.T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
            (W ((C.sign : ℝ) * logClockAlong P V γ α)) -
          (κ : ℝ) * s * (ϑ - (C.sign : ℝ) * logClockAlong P V γ α)| ≤
        s * Z.T.fastK * (2 * (N.profiles.count * Z.y0)) * (2 / (R.am / 2))) := by
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  have hub := l3_ubase Z hm hc hε hs hε0 i j V hV γ hαβ hγ hreg hinc hord hord4 hdomL hdomR
  refine ⟨hub, ?_⟩
  obtain ⟨W, hΘL, hΥL, hΘR, hΥR, hphat, hfacts⟩ := l3_path_links C N hm hc hε Z.T Z.hTF Z.hβ
    Z.ha0 hs Z.ε₀ Z.hε₀ Z.hsmall i j Z.L Z.hτs Z.hLβ V hV γ hαβ hγ hreg hinc hord hub
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  have hθαI : θα ∈ Icc θα θβ := left_mem_Icc.mpr hinc.le
  have hXα := (hfacts θα hθαI).1
  have hbpos : 2 / 3 ≤ Z.T.bAt ord χ (W θα) := by
    have hcurve := Z.T.slowCurve_eq (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord χ θα (W θα)
    have hw := L3Setup.curve_mem hs ord hord _ hXα
    rw [← hcurve] at hw
    exact Z.T.bAt_ge ord χ (W θα) hw
  set b := Z.T.bAt ord χ (W θα) with hb
  set Aa := signedAmpD C N p with hAa
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h | h <;> simp [h]
  set s := (κ : ℝ) * (Aa / b) with hsdef
  have hspos : 0 < s := by
    rw [hsdef, ← mul_div_assoc]; exact div_pos hsgn (by linarith)
  have hps : Aa / b = (κ : ℝ) * s := by rw [hsdef, ← mul_assoc, hκ2, one_mul]
  have hsle : s ≤ R.slope := by
    have h1 : s = |Aa| / b := by
      have : |Aa / b| = s := by rw [hps, abs_mul, hκa, one_mul, abs_of_pos hspos]
      rw [← this, abs_div, abs_of_pos (by linarith : (0 : ℝ) < b)]
    rw [h1, div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg Aa]
  have hy : ∀ ϑ ∈ Icc θα θβ, ∀ j, |logTrajProfiles (l3aq C N) N.profiles.statePower χ ϑ
      (Z.T.straightState ord χ (W ϑ)) j| ≤ Z.y0 := fun ϑ hϑ j =>
    L3Setup.straight_traj_le hs (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord hord χ ϑ (W ϑ)
      (hfacts ϑ hϑ).1 j
  have hlaw : ∀ ϑ ∈ Icc θα θβ, HasDerivAt (fun θ => Z.T.straightState ord χ (W θ))
      (((κ : ℝ) * s) * Z.T.field.realValue (Fin.append (Fin.append ord
        (logTrajProfiles (l3aq C N) N.profiles.statePower χ ϑ
          (Z.T.straightState ord χ (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    rw [← hps]
    exact (hfacts ϑ hϑ).2.2.1
  have hy0nn : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hdisp := Z.T.straight_displacement (l3aq C N) N.profiles.statePower ord χ
    (fun θ => Z.T.straightState ord χ (W θ)) ((κ : ℝ) * s) R.am_pos hlaw
    (fun ϑ hϑ => L3Setup.straight_args_mem hs _ _ Z.hβ Z.ha0 ord hord χ ϑ (W ϑ)
      (hfacts ϑ hϑ).1) hy hry hy0r hy0nn
    (fun j hj => by
      by_cases hneg : l3aq C N j < 0
      · refine Or.inl ⟨hneg, ?_⟩
        have hmem : j ∈ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
          rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hj)]; exact hneg
        linarith [R.left_fast_rate j hmem hj s hspos.le hsle]
      · refine Or.inr ⟨hneg, ?_⟩
        have hmem : j ∉ l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ := by
          rw [l3LeftSet_mem, ite_cond_eq_false _ _ (eq_false hj)]; exact hneg
        linarith [R.right_fast_rate j hmem hj s hspos.le hsle])
    (fun j => by
      have hK := Z.T.fastK_nonneg
      have h1 : |(N.profiles.statePower j : ℝ) * ((κ : ℝ) * s)| ≤ R.βmax * R.slope := by
        rw [abs_mul, abs_mul, hκa, one_mul, abs_of_pos hspos]
        exact mul_le_mul (R.β_le j) hsle hspos.le (le_trans (abs_nonneg _) (R.β_le j))
      calc |(N.profiles.statePower j : ℝ) * ((κ : ℝ) * s)| * (Z.T.fastK * Z.y0)
          ≤ R.βmax * R.slope * (Z.T.fastK * Z.y0) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hK hy0nn)
        _ ≤ R.am / 4 := hsmallK)
  refine ⟨W, s, hspos, hsle, hΘL, hΥL, hΘR, hΥR, by rw [hphat, hps], hy,
    fun ϑ hϑ => ⟨hlaw ϑ hϑ, (hfacts ϑ hϑ).2.2.2⟩, fun ϑ hϑ => ?_⟩
  have h := hdisp ϑ hϑ
  have hK := Z.T.fastK_nonneg
  have hsum : ∀ (ϑ' : ℝ), ϑ' ∈ Icc θα θβ → ∀ (S : Finset (Fin N.profiles.count)),
      ∑ j ∈ S, |logTrajProfiles (l3aq C N) N.profiles.statePower χ ϑ'
        (Z.T.straightState ord χ (W ϑ')) j| ≤ N.profiles.count * Z.y0 := by
    intro ϑ' hϑ' S
    calc _ ≤ ∑ _j ∈ S, Z.y0 := Finset.sum_le_sum fun j _ => hy ϑ' hϑ' j
      _ = S.card * Z.y0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N.profiles.count * Z.y0 := by
          apply mul_le_mul_of_nonneg_right _ hy0nn
          have := Finset.card_le_univ S
          simp only [Fintype.card_fin] at this
          exact_mod_cast this
  have hcl := hsum θα hθαI (Finset.univ.filter fun j => j ∉ Z.S0 ∧ l3aq C N j < 0)
  have hcr := hsum θβ (right_mem_Icc.mpr hinc.le)
    (Finset.univ.filter fun j => j ∉ Z.S0 ∧ ¬ l3aq C N j < 0)
  have habs : |(κ : ℝ) * s| = s := by rw [abs_mul, hκa, one_mul, abs_of_pos hspos]
  rw [habs] at h
  refine h.trans ?_
  have hm : 0 ≤ 2 / (R.am / 2) := by have := R.am_pos; positivity
  have hsK : 0 ≤ s * Z.T.fastK := mul_nonneg hspos.le hK
  calc s * Z.T.fastK * (_ + _) * (2 / (R.am / 2)) ≤
      s * Z.T.fastK * (2 * (N.profiles.count * Z.y0)) * (2 / (R.am / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hm
        apply mul_le_mul_of_nonneg_left _ hsK
        linarith
    _ = _ := rfl

#print axioms l3_path_full

end Hilbert16.TerminalAnnuli
