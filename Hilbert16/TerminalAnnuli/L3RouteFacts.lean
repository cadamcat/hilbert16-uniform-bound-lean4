import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3GridM
import Hilbert16.TerminalAnnuli.L3GridO
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Routing facts for the small-slope cover

Bounds of finite lists by their largest entry, the growth bound of slow
profiles along a straightened passage, and membership of the actual
one-rate tuple of a long passage (ordinary block, signed slope, slow
amplitudes after the first trim, clock length of the main passage) in the
compact set of one-rate centers.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Every entry of a list is bounded by the largest entry (or zero). -/
theorem le_foldr_max {α : Type*} (f : α → ℝ) :
    ∀ (l : List α), ∀ x ∈ l, f x ≤ (l.map f).foldr max 0
  | [], x, hx => absurd hx (List.not_mem_nil)
  | y :: l, x, hx => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max f l x hx) (le_max_right _ _)

/-- The largest entry of a list (or zero) is nonnegative. -/
theorem foldr_max_nonneg {α : Type*} (f : α → ℝ) :
    ∀ (l : List α), 0 ≤ (l.map f).foldr max 0
  | [] => le_rfl
  | y :: l => by
    simp only [List.map_cons, List.foldr_cons]
    exact le_trans (foldr_max_nonneg f l) (le_max_right _ _)

/-- A slow profile at an earlier time, grown at its rate to a later time,
stays below the profile bound up to twice the displacement. -/
theorem slow_growth_le (χ a b θ1 θ2 θα v1 v2 vα q Zb y0 βm : ℝ) (ha : a = 0)
    (hb : |b| ≤ βm)
    (h1 : |v1 - vα - q * (θ1 - θα)| ≤ Zb) (h2 : |v2 - vα - q * (θ2 - θα)| ≤ Zb)
    (hy1 : |χ * Real.exp (a * θ1 + b * v1)| ≤ y0)
    (hy2 : |χ * Real.exp (a * θ2 + b * v2)| ≤ y0)
    (hβm : 0 ≤ βm) (hZ : 0 ≤ Zb) :
    |χ * Real.exp (a * θ1 + b * v1)| * Real.exp (max 0 (b * q * (θ2 - θ1))) ≤
      y0 * Real.exp (βm * (2 * Zb)) := by
  subst ha
  have hy0 : 0 ≤ y0 := le_trans (abs_nonneg _) hy1
  have hE : 1 ≤ Real.exp (βm * (2 * Zb)) := Real.one_le_exp (by positivity)
  rcases le_total (b * q * (θ2 - θ1)) 0 with hx | hx
  · rw [max_eq_left hx, Real.exp_zero, mul_one]
    nlinarith
  · rw [max_eq_right hx]
    have hd : |v1 - v2 + q * (θ2 - θ1)| ≤ 2 * Zb := by
      have e : v1 - v2 + q * (θ2 - θ1) =
          (v1 - vα - q * (θ1 - θα)) - (v2 - vα - q * (θ2 - θα)) := by ring
      rw [e]
      calc |(v1 - vα - q * (θ1 - θα)) - (v2 - vα - q * (θ2 - θα))|
          ≤ |v1 - vα - q * (θ1 - θα)| + |v2 - vα - q * (θ2 - θα)| := abs_sub _ _
        _ ≤ 2 * Zb := by linarith
    have hbd : b * (v1 - v2 + q * (θ2 - θ1)) ≤ βm * (2 * Zb) := by
      calc b * (v1 - v2 + q * (θ2 - θ1)) ≤ |b * (v1 - v2 + q * (θ2 - θ1))| := le_abs_self _
        _ = |b| * |v1 - v2 + q * (θ2 - θ1)| := abs_mul _ _
        _ ≤ βm * (2 * Zb) := mul_le_mul hb hd (abs_nonneg _) hβm
    have e : |χ * Real.exp (0 * θ1 + b * v1)| * Real.exp (b * q * (θ2 - θ1)) =
        |χ * Real.exp (0 * θ2 + b * v2)| * Real.exp (b * (v1 - v2 + q * (θ2 - θ1))) := by
      have e1 : 0 * θ1 + b * v1 + b * q * (θ2 - θ1) =
          (0 * θ2 + b * v2) + b * (v1 - v2 + q * (θ2 - θ1)) := by ring
      rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp, mul_assoc |χ|, mul_assoc |χ|,
        ← Real.exp_add, ← Real.exp_add, e1]
    rw [e]
    exact mul_le_mul hy2 (Real.exp_le_exp.mpr hbd) (Real.exp_pos _).le hy0

set_option maxHeartbeats 1000000 in
/-- The actual one-rate tuple of a long passage lies in the one-rate
center set. -/
theorem l3_o_tuple_mem (C : LogChartAtlas P) {ε : ℝ} {N : AnnulusData P ε}
    (F : TerminalAnalyticFrame) (Z : L3CellData C N) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    {nL nR : ℕ} (I : LogLayerIdx nL nR Z.S0.card N.profiles.count)
    (hIβ : I.β = N.profiles.statePower) (hIκ : I.κ = κ)
    (hIs : ∀ s, I.τ (.inr (.inr s)) ∈ Z.S0)
    (q : Space N.factor.ordinaryCount) (sl : ℝ) (hRslope : R.slope = sl)
    (Wmax Δ : ℝ) (hΔ : 0 ≤ Δ)
    {i j : Fin C.count} {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (PD : L3Path Z R i j V γ α β)
    (hord : ‖N.factor.ordinary (A.parameter V) - q‖ ≤ frameDelta F / 8)
    (hlen : 2 * Δ ≤ (C.sign : ℝ) * logClockAlong P V γ β -
      (C.sign : ℝ) * logClockAlong P V γ α)
    (hW : PD.s * ((C.sign : ℝ) * logClockAlong P V γ β -
      (C.sign : ℝ) * logClockAlong P V γ α) < Wmax) :
    (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s),
      (fun s' => annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) *
            ((C.sign : ℝ) * logClockAlong P V γ α + Δ) +
          ((I.β (I.τ (.inr (.inr s')))) : ℝ) *
            PD.Wt ((C.sign : ℝ) * logClockAlong P V γ α + Δ))),
      (I.κ : ℝ) * ((κ : ℝ) * PD.s) * (((C.sign : ℝ) * logClockAlong P V γ β - Δ) -
        ((C.sign : ℝ) * logClockAlong P V γ α + Δ))) ∈
      l3OneSet F I q sl (Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am))) Wmax := by
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  have hκ2 : (κ : ℝ) * κ = 1 := by
    rcases R.κ_cases with h | h <;> simp [h]
  have hIκr : (I.κ : ℝ) = κ := by rw [hIκ]
  have hs0 := PD.s_pos.le
  have hW0 : 0 ≤ PD.s * ((θβ - Δ) - (θα + Δ)) := mul_nonneg hs0 (by linarith)
  have hWe : (I.κ : ℝ) * ((κ : ℝ) * PD.s) * ((θβ - Δ) - (θα + Δ)) =
      PD.s * ((θβ - Δ) - (θα + Δ)) := by
    rw [hIκr, ← mul_assoc, hκ2, one_mul]
  have hZ : 0 ≤ Z.Zb R.slope R.am := by
    have := PD.disp θα (left_mem_Icc.mpr PD.inc.le)
    exact le_trans (abs_nonneg _) this
  refine ⟨⟨?_, ?_⟩, fun s' => ?_, ⟨?_, ?_⟩⟩
  · show ‖Fin.init (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s)) - q‖ ≤ frameDelta F / 8
    rw [Fin.init_snoc]
    exact hord
  · show |Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s) (Fin.last _)| ≤ sl
    rw [Fin.snoc_last, abs_mul, R.κ_abs, one_mul, abs_of_pos PD.s_pos, ← hRslope]
    exact PD.s_le
  · show |annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) * (θα + Δ) +
          ((I.β (I.τ (.inr (.inr s')))) : ℝ) * PD.Wt (θα + Δ))| *
      Real.exp (max 0 (slowRate I s' * ((I.κ : ℝ) * ((κ : ℝ) * PD.s) *
        ((θβ - Δ) - (θα + Δ))))) ≤
      Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am))
    have hm1 : θα + Δ ∈ Icc θα θβ := ⟨by linarith, by linarith⟩
    have hm2 : θβ - Δ ∈ Icc θα θβ := ⟨by linarith, by linarith⟩
    have hrate : slowRate I s' * ((I.κ : ℝ) * ((κ : ℝ) * PD.s) * ((θβ - Δ) - (θα + Δ))) =
        ((N.profiles.statePower (I.τ (.inr (.inr s'))) : ℚ) : ℝ) * ((κ : ℝ) * PD.s) *
          ((θβ - Δ) - (θα + Δ)) := by
      unfold slowRate
      rw [hIβ, hIκr]
      have e : ((N.profiles.statePower (I.τ (.inr (.inr s'))) : ℚ) : ℝ) * (κ : ℝ) *
          ((κ : ℝ) * ((κ : ℝ) * PD.s) * ((θβ - Δ) - (θα + Δ))) =
          ((N.profiles.statePower (I.τ (.inr (.inr s'))) : ℚ) : ℝ) * (((κ : ℝ) * κ) *
            ((κ : ℝ) * PD.s)) * ((θβ - Δ) - (θα + Δ)) := by ring
      rw [e, hκ2, one_mul]
    rw [hrate, hIβ]
    have ha : ((l3aq C N (I.τ (.inr (.inr s'))) : ℚ) : ℝ) = 0 := by
      rw [R.a_slow _ (hIs s')]; simp
    have hy1 := PD.ybound (θα + Δ) hm1 (I.τ (.inr (.inr s')))
    have hy2 := PD.ybound (θβ - Δ) hm2 (I.τ (.inr (.inr s')))
    have hd1 := PD.disp (θα + Δ) hm1
    have hd2 := PD.disp (θβ - Δ) hm2
    simp only [logTrajProfiles] at hy1 hy2
    have hβm : 0 ≤ R.βmax := le_trans (abs_nonneg _) (R.β_le (I.τ (.inr (.inr s'))))
    exact slow_growth_le _ _ _ (θα + Δ) (θβ - Δ) θα _ _ _ ((κ : ℝ) * PD.s) _ _ _ ha
      (R.β_le _) hd1 hd2 hy1 hy2 hβm hZ
  · rw [hWe]; exact hW0
  · rw [hWe]
    have hle : PD.s * ((θβ - Δ) - (θα + Δ)) ≤ PD.s * (θβ - θα) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    linarith

#print axioms slow_growth_le
#print axioms l3_o_tuple_mem

end Hilbert16.TerminalAnnuli
