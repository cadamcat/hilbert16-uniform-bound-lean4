import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ReferenceBounds
import Hilbert16.Separation.CutoffLeading
/-! # Absorption of the entering exceptional constant -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

theorem entering_nonnegative (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      apply Real.log_nonneg
      have h := P.uncapped_positive _ x hx
      linarith
  · exact le_rfl

/-- The exact leading row bounds the earlier rate controlling the entering constant.
The resulting constant is uniform over the controlled family. -/
theorem entering_bound (T : ControlledPacketTests F b R ι) (r s : Fin m)
    (hr : r ∉ Set.range F.freeNode) (hzero : ∀ l, l < s → F.coefficient r l = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      r < j → j ≤ s → z ∈ ((T.test t).geometry.room sign j).domain →
      (∀ a b : Fin m, a ≤ b → (T.test t).path.referenceLog b z.re ≤
        (T.test t).path.referenceLog a z.re) →
      (T.test t).path.enteringExceptional j ≤ C * (1 + (T.test t).path.referenceLog j z.re) := by
  let M := T.commonBound
  let p := T.polylogBound
  let Crow := (∑ l, |F.coefficient r l|) + M
  have hM : 0 < M := T.commonBound_positive
  have hCrow : 0 < Crow := by
    dsimp [Crow]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) hM
  let C := |T.startFloor| + 3 * M + ((p + 1 : ℕ) : ℝ) * (Crow + 1) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t sign j z hrj hjs hz horder
  let P := (T.test t).path
  let G := (T.test t).geometry
  let u := z.re
  have hu : G.commonStart < u := by
    change (T.test t).geometry.commonStart < z.re
    rw [← (T.test t).geometry.common_start sign j]
    exact hz.1
  have hRatePos (l : Fin m) : 0 < P.rate l u :=
    G.rates_positive sign l u (by rw [G.common_start]; exact hu)
  have hleexp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hL (l : Fin m) : 1 < P.referenceLog l u := G.reference_positive sign j l u hz.1
  have hbg : |P.referenceBackground u r| ≤ M := by
    have h := controlled_background_reference_jet_bound T t sign s r (a := 0) (by omega) hu
    have href : (T.backgroundControl t sign s r).reference = fun v => (P.referenceBackground v r : ℂ) := by
      funext v
      exact T.background_reference t sign s r v
    rw [href] at h
    simpa only [realJet, Function.iterate_zero, id_eq, Complex.norm_real, Real.norm_eq_abs] using h
  have hrow : P.referenceLog r u ≤ Crow * Real.exp (P.referenceLog s u) := by
    rw [P.dependent_agreement r u (G.path_start.trans_lt hu) hr]
    have hsum : (∑ l, F.coefficient r l * Real.exp (P.referenceLog l u)) ≤
        (∑ l, |F.coefficient r l|) * Real.exp (P.referenceLog s u) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      by_cases hls : l < s
      · simp [hzero l hls]
      · have hsl : s ≤ l := le_of_not_gt hls
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder s l hsl)) (abs_nonneg _))
    have he : 1 ≤ Real.exp (P.referenceLog s u) := Real.one_le_exp (by linarith [hL s])
    have hb := (abs_le.mp hbg).2
    dsimp [Crow]
    nlinarith [mul_le_mul_of_nonneg_left he hM.le]
  have hjpos : 0 < j.val := by have := Fin.lt_def.mp hrj; omega
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have hrprev : r ≤ prev := Fin.le_def.mpr (by have := Fin.lt_def.mp hrj; dsimp [prev]; omega)
  have hprev : P.referenceLog prev u ≤ Crow * Real.exp (P.referenceLog s u) :=
    (horder r prev hrprev).trans hrow
  have hrate : P.rate prev u ≤ Real.exp (M + ((p + 1 : ℕ) : ℝ) * (Crow + P.referenceLog s u)) := by
    have hLprev : 0 < P.referenceLog prev u := by linarith [hL prev]
    have hbase : 1 ≤ 1 + Real.log (P.referenceLog prev u) := by
      have hlog := Real.log_nonneg (hL prev).le
      linarith
    have hpoly : (1 + Real.log (P.referenceLog prev u)) ^ G.polylogPower ≤ (P.referenceLog prev u) ^ p :=
      (pow_le_pow_right₀ hbase (T.polylog_bound t)).trans
        (pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_sub_one_of_pos hLprev]) p)
    have hrate0 := (G.real_rate_bounds sign j prev u hz.1).2
    have hrate1 : P.rate prev u ≤ M * (P.referenceLog prev u) ^ (p + 1) := by
      calc _ ≤ G.constant * P.referenceLog prev u * (P.referenceLog prev u) ^ p :=
          hrate0.trans (mul_le_mul_of_nonneg_left hpoly (mul_nonneg G.constant_positive.le hLprev.le))
        _ ≤ M * P.referenceLog prev u * (P.referenceLog prev u) ^ p := by
          gcongr
          exact T.geometry_bound t
        _ = M * (P.referenceLog prev u) ^ (p + 1) := by rw [pow_succ]; ring
    have hprevExp : P.referenceLog prev u ≤ Real.exp (Crow + P.referenceLog s u) := by
      calc _ ≤ Crow * Real.exp (P.referenceLog s u) := hprev
        _ ≤ Real.exp Crow * Real.exp (P.referenceLog s u) :=
          mul_le_mul_of_nonneg_right (hleexp _) (Real.exp_pos _).le
        _ = Real.exp (Crow + P.referenceLog s u) := (Real.exp_add _ _).symm
    calc _ ≤ M * (P.referenceLog prev u) ^ (p + 1) := hrate1
      _ ≤ Real.exp M * Real.exp (Crow + P.referenceLog s u) ^ (p + 1) :=
        mul_le_mul (hleexp _) (pow_le_pow_left₀ hLprev.le hprevExp _)
          (by positivity) (Real.exp_pos _).le
      _ = Real.exp (M + ((p + 1 : ℕ) : ℝ) * (Crow + P.referenceLog s u)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
  by_cases hsmall : P.enteringExceptional j ≤ G.constant
  · have hE : P.enteringExceptional j ≤ M := hsmall.trans (T.geometry_bound t)
    have hCM : M ≤ C := by
      have hterm : 0 ≤ ((p + 1 : ℕ) : ℝ) * (Crow + 1) := by positivity
      dsimp [C]
      nlinarith [abs_nonneg T.startFloor]
    exact hE.trans (by nlinarith [hL j])
  · have hlarge : G.constant < P.enteringExceptional j := lt_of_not_ge hsmall
    have hspeed := G.exceptional_large_speed sign j hjpos u hz.1 hlarge
    change Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / G.constant ≤ P.rate prev u at hspeed
    have hstart : -T.startFloor < u - P.anchor := by
      have hfloor := T.start_floor t sign j hjpos
      linarith [hz.1]
    have hspeed' : Real.exp (P.enteringExceptional j - T.startFloor) ≤ G.constant * P.rate prev u := by
      rw [sub_eq_add_neg, Real.exp_add]
      have hlow : Real.exp (-T.startFloor) ≤ Real.exp (u - P.anchor) := Real.exp_le_exp.mpr hstart.le
      have hmul := (div_le_iff₀ G.constant_positive).mp hspeed
      calc _ ≤ Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
        _ ≤ G.constant * P.rate prev u := by linarith
    have hconst : G.constant ≤ Real.exp M := (T.geometry_bound t).trans (hleexp M)
    have hE : P.enteringExceptional j - T.startFloor ≤
        2 * M + ((p + 1 : ℕ) : ℝ) * (Crow + P.referenceLog s u) := by
      apply Real.exp_le_exp.mp
      calc _ ≤ G.constant * P.rate prev u := hspeed'
        _ ≤ Real.exp M * Real.exp (M + ((p + 1 : ℕ) : ℝ) * (Crow + P.referenceLog s u)) :=
          mul_le_mul hconst hrate (hRatePos prev).le (Real.exp_pos _).le
        _ = Real.exp (2 * M + ((p + 1 : ℕ) : ℝ) * (Crow + P.referenceLog s u)) := by
          rw [← Real.exp_add]; congr 1; ring
    have hsj := horder j s hjs
    have hfloor : T.startFloor ≤ |T.startFloor| := le_abs_self _
    dsimp [C]
    have hpp : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hL j, mul_nonneg (abs_nonneg T.startFloor) (show 0 ≤ P.referenceLog j u by linarith [hL j]),
      mul_nonneg hM.le (show 0 ≤ P.referenceLog j u by linarith [hL j]),
      mul_nonneg (mul_nonneg hpp hCrow.le) (show 0 ≤ P.referenceLog j u by linarith [hL j])]

end Hilbert16.OneRateLayers.StableWeightedDefect
