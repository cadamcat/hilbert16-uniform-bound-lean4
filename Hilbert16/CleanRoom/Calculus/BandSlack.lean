import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BandZones
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.SlackPowers
/-! # One rate for the slacks of the bands

For given constants of two nested geometries and a high power of the height, one rate threshold makes the power at
most one on the region of each band, at most the square of an eighth of the lower slack below the inner lower edge of
the narrower geometry, and at most the square of an eighth of the upper slack above its side.
Source: `02-flags.tex:581–697,729–774`; `03-separation.tex:114–147,276–277`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

theorem exists_bandSlack {K K₂ Cg : ℝ} {ε : Fin m → ℝ} {q T : ℕ} (K0 : 0 < K) (K₂0 : 0 < K₂)
    (ε0 : ∀ j, 0 < ε j) (Cg0 : 0 ≤ Cg) (deep : 2 * (q + 1) + 6 ≤ T) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ {P : FreePath F} (G G₂ : AngularGeometry P), G.constant = K → G₂.constant = K₂ →
      G₂.epsilon = ε → G₂.bufferPower = q → ∀ {s : ℝ}, G.commonStart = s → G₂.commonStart = s →
      ∀ {floor : Bool → ℝ → ℝ}, (∀ sign u, 0 < floor sign u) →
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, floor sign u ≤ lowerSlack G₂ j u / 2) →
      ∀ u, s < u → (∀ i, X₀ ≤ P.rate i u) → ∀ sign j t,
        nestLow G floor (lowerSlack G₂) sign j u < t → t < (G.room sign j).side u →
        (G.room sign j).good u + (G₂.room sign j).collarWidth u ≤ (G₂.room sign j).good u →
        Cg * |t| ^ (T - 1) ≤ 1 ∧
          (t < innerLow floor G₂ sign j u → Cg * |t| ^ (T - 1) ≤ (lowerSlack G₂ j u / 8) ^ 2) ∧
          ((G₂.room sign j).side u < t → Cg * |t| ^ (T - 1) ≤ (upperSlack G₂ j u / 8) ^ 2) := by
  obtain ⟨X₁, X₁1, unit⟩ := exists_rate_unit (B := Cg) (K := K + K₂ + 1) Cg0 (by linarith) (T := T - 1) (by omega)
  have lowExists (j : Fin m) := exists_rate_slack (B := Cg) (K := K₂ + 1) (C := K₂ / ε j) Cg0 (by linarith)
    (div_nonneg K₂0.le (ε0 j).le) (e := 2) (T := T - 1) (by omega)
  choose Xl hXl1 hXl using lowExists
  obtain ⟨Xh, Xh1, high⟩ := exists_rate_slack (B := Cg) (K := K) (C := K₂ * (K₂ + 1) ^ q) Cg0 K0.le
    (by positivity) (e := q + 1) (T := T - 1) (by omega)
  refine ⟨max X₁ (max (∑ j, Xl j) Xh), le_max_of_le_left X₁1, ?_⟩
  intro P G G₂ hK hK₂ hε hq s commonG common₂ floor floorPos floorLe u hu rates sign j t lo hi nest
  have lateG : G.commonStart < u := by rw [commonG]; exact hu
  have late₂ : G₂.commonStart < u := by rw [common₂]; exact hu
  have r₁ (i : Fin m) : X₁ ≤ P.rate i u := (le_max_left _ _).trans (rates i)
  have rl (i : Fin m) : Xl i ≤ P.rate i u := by
    have single : Xl i ≤ ∑ j, Xl j :=
      Finset.single_le_sum (fun j _ => (zero_le_one.trans (hXl1 j))) (Finset.mem_univ i)
    exact single.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (rates i)))
  have rh (i : Fin m) : Xh ≤ P.rate i u := ((le_max_right _ _).trans (le_max_right _ _)).trans (rates i)
  refine ⟨?_, fun below => ?_, fun above => ?_⟩
  · have height := region_height_le G G₂ commonG common₂ floorLe hu lo hi
    rw [hK, hK₂] at height
    exact unit (P.rate j u) (r₁ j) t height
  · have height := lowZone_height_le G G₂ commonG common₂ floorPos floorLe hu lo below
    rw [hK₂] at height
    have cost := collarCost_le G₂ (lowerBand j) late₂
    rw [hK₂, hε] at cost
    exact hXl (lowerBand j) (P.rate (lowerBand j) u) (rl _) _ cost t height
  · have height := highZone_height_le G G₂ lateG late₂ nest above hi
    rw [hK] at height
    have one : 1 ≤ P.rate j u := Xh1.trans (rh j)
    have cost := sideCost_le G₂ j late₂ one
    rw [hK₂, hq] at cost
    exact high (P.rate j u) (rh j) _ cost t height

end Hilbert16.CleanRoom
