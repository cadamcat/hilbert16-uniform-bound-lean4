import Hilbert16.PowerAnnuli.UnitLog
import Hilbert16.PowerAnnuli.SwapComparable
import Hilbert16.PowerAnnuli.Pending.SwapNegativeStateRatio
import Hilbert16.PowerAnnuli.Pending.SwapPositiveStateRatio
/-!
# Regimes of the power-swap annulus

For annulus data `DU = k T F(X)` (time power one, state power zero) put
`r = |k| T / U`. Subarcs are sorted by the values of `r` at their two ends
against a fixed small threshold `δ`: tiny (`r ≤ 2δ` at both ends), huge
(`r ≥ 1/(2δ)`), comparable (`δ ≤ r ≤ 1/δ`), and the three crossings tiny to
comparable, comparable to huge, tiny to huge. Exchanging clock and state
gives data of the same kind with ratio `1/r`, which turns huge into tiny and
comparable-to-huge into tiny-to-comparable.
Source: 10-terminal.tex:378-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint 
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem max_inv_inv {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : max r⁻¹ s⁻¹ = (min r s)⁻¹ := by
  rcases le_total r s with h | h
  · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ hs hr).mpr h)]
  · rw [min_eq_right h, max_eq_right ((inv_le_inv₀ hr hs).mpr h)]

/-- Inverting the ratios turns huge into tiny. -/
theorem huge_inv_tiny {δ r s : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s)
    (h : hugeClass δ r s) : tinyClass δ r⁻¹ s⁻¹ := by
  unfold hugeClass at h
  unfold tinyClass
  rw [max_inv_inv hr hs]
  have hm : 0 < min r s := lt_min hr hs
  rw [inv_le_comm₀ hm (by positivity)]
  simpa [one_div] using h

/-- Covers of a piece transport to a piece with the same region. -/
theorem coversClass_of_region_eq {P Q : ScalarIdentityPiece A} (h : Q.region = P.region)
    {c c' : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (himp : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      c' V curve start finish → c V curve start finish)
    (hQ : CoversClass Q c) : CoversClass P c' := by
  obtain ⟨letters, hl⟩ := hQ
  refine ⟨letters, fun V curve start finish hs hc => ?_⟩
  exact hl V curve start finish
    ⟨hs.degree, hs.solution, hs.ordered, fun t ht => h ▸ hs.admissible t ht⟩
    (himp V curve start finish hs hc)

/-- Exchanging clock and state inverts the ratio. -/
theorem ratio_dataSwap {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (hk : N.clockPower = ((1 : ℤ) : ℚ)) (hε : ε ≤ 1 / 2) (hερ : ε < swapRadius N)
    (x : Space (a + 2)) (hx : x ∈ P.region) :
    swapRatio (dataSwap N 1 hk hε hερ) x = (swapRatio N x)⁻¹ := by
  unfold swapRatio
  show |(N.amplitude (fun j => x (Fin.castAdd 2 j)))⁻¹| * (P.coordinate x).2 /
    (P.coordinate x).1 = _
  have hτ := P.positive_clock x hx
  have hu := N.positive_state x hx
  have hA := abs_pos.mpr (N.amplitude_nonzero x hx)
  rw [abs_inv]
  field_simp

/-- Tiny ratios: the state moves by a factor in `[1/4, 4]` and the coefficient
`k T / U` stays below `2δ`, so the subarc is a short or a long passage of the
state normalized at an end; the long passages are the zero-base regular
one-rate model. Source: 10-terminal.tex:386-398. -/
theorem unit_swap_tiny_cover (F : TerminalAnalyticFrame) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ η : ℝ, 0 < η ∧
      ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 0 →
        LiteralChartPresentation P →
        CoversClass P (fun V curve start finish =>
          tinyClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish))) := by
  obtain ⟨η₁, hη₁, hSL⟩ := short_long_cover F
  refine ⟨1 / 8, by norm_num, fun δ hδ hδ8 => ⟨min (1 / 4) η₁, lt_min (by norm_num) hη₁, ?_⟩⟩
  intro d a A P ε hε hη N hfit hc hm L
  have e0 : ε ≤ 1 / 4 := le_trans hη (min_le_left _ _)
  have e1 : ε ≤ η₁ := le_trans hη (min_le_right _ _)
  refine (hSL hε e1 N hfit hc L (2 * δ) 4 (by positivity) (by norm_num)).mono
    fun V curve start finish hs h => ?_
  have hx := hs.admissible start (Set.left_mem_Icc.mpr hs.ordered.le)
  have hy := hs.admissible finish (Set.right_mem_Icc.mpr hs.ordered.le)
  have h1 : ratioAt N V (curve start) ≤ 2 * δ := le_trans (le_max_left _ _) h
  have h2 : ratioAt N V (curve finish) ≤ 2 * δ := le_trans (le_max_right _ _) h
  have hk : N.amplitude (A.parameter V) ≠ 0 := by
    have := N.amplitude_nonzero _ hx
    simpa using this
  have hratio : (4 : ℝ)⁻¹ ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
      stateAt P V (curve finish) / stateAt P V (curve start) ≤ 4 := by
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · obtain ⟨r1, r2⟩ := swap_negative_state_ratio (by linarith) N hc hm
        (by positivity : (0 : ℝ) ≤ 2 * δ) V curve start finish hs hneg h1 h2
      have hb : 1 + 2 * (2 * δ) ≤ 4 := by linarith
      exact ⟨le_trans (inv_anti₀ (by positivity) hb) r1, le_trans r2 hb⟩
    · obtain ⟨r1, r2⟩ := swap_positive_state_ratio (θ := 1 / 2) (by norm_num) (by norm_num)
        (by linarith) N hc hm V curve start finish hs hpos (by linarith) (by linarith)
      exact ⟨by norm_num at r1 ⊢; linarith, by norm_num at r2 ⊢; linarith⟩
  refine ⟨?_, ?_, hratio⟩
  · rw [abs_coefAt_swap N hm V _ hx]; exact h1
  · rw [abs_coefAt_swap N hm V _ hy]; exact h2

end Hilbert16.PowerAnnuli
