import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.FarPreparedFamilyCenterChange
import Hilbert16.Preparation.PreparedCellPartitions
import Hilbert16.Preparation.PreparedFamilyAppend
import Hilbert16.Preparation.PreparedFamilyRestriction
import Hilbert16.Preparation.PreparedPairComparability
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.UniformPreparedFamilyCenterChange
/-!
# Distinct-center recentering covers for prepared families

On a domain where two prepared families have separated centers
(`Q.center ≠ P.center`) and nonzero first distance (`z_n ≠ P.center`), we cover
the domain by finitely many globally subanalytic pieces on each of which both
families recenter to a common preparation center:
1. Near `P.center` (`d₁ ≤ ρ_far_Q * δ`), `Q` recenters to `P.center` via
   `PreparedFamily.exists_uniform_recenter_far_radius`.
2. Far from `P.center` (`δ ≤ ρ_near_Q * d₁`), `Q` recenters to `P.center` via
   `PreparedFamily.exists_uniform_recenter_radius`.
3. Near `Q.center` (`d₂ ≤ ρ_far_P * δ`), `P` recenters to `Q.center` via
   `PreparedFamily.exists_uniform_recenter_far_radius`.
4. On the remaining compact-ratio middle annulus (`a * δ ≤ d₁ ≤ b * δ` and
   `c * δ ≤ d₂`), we cover `[a, b]` by finitely many strips
   `[u_k * δ, (u_k + η) * δ]` and recenter both `P` and `Q` to the shifted
   center `θ_k = P.center + P.side * (t_k * δ)` with `t_k = u_k - η`.
-/

namespace Hilbert16.Preparation

open Set

/-- Sublevel locus `{x ∈ B | f x ≤ g x}` of two definable functions is definable. -/
theorem GloballySubanalyticOn.le_locus {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hB : GloballySubanalytic B)
    (hf : GloballySubanalyticOn B f) (hg : GloballySubanalyticOn B g) :
    GloballySubanalytic {x | x ∈ B ∧ f x ≤ g x} := by
  have hsub := (hf.sub hg hB).sublevel_nonpos
  convert hsub using 1
  ext x
  simp only [mem_ofPred_eq, sub_nonpos]

/-- For any prepared family `P`, `|z_n - P.center (Fin.init z)| ≤ |z_n|` on `C`. -/
theorem PreparedFamily.dist_le_abs_last
    {n N : ℕ} {C : Set (Space (n + 1))} {f : Fin N → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) {z : Space (n + 1)} (hz : z ∈ C) :
    |z (Fin.last n) - P.center (Fin.init z)| ≤ |z (Fin.last n)| := by
  have hp : Fin.init z ∈ parameterBase C := by
    refine ⟨z (Fin.last n), ?_⟩
    simpa only [Fin.snoc_init_self] using hz
  rcases P.centerClose with hzero | ⟨ε, _hε0, hε1, hclose⟩
  · simp only [hzero (Fin.init z) hp, sub_zero, le_rfl]
  · have hlt := hclose z hz
    nlinarith [abs_nonneg (z (Fin.last n))]

/-- Dummy empty-index prepared family on `D` with prescribed center `θ` and side `s`. -/
def PreparedFamily.dummyOfCenter
    {n : ℕ} {D : Set (Space (n + 1))} (θ : Space n → ℝ) (s : ℝ)
    (hθdef : GloballySubanalyticOn (parameterBase D) θ)
    (hθan : AnalyticOn ℝ θ (parameterBase D))
    (hs : s = 1 ∨ s = -1)
    (hsign : ∀ z ∈ D, 0 < s * (z (Fin.last n) - θ (Fin.init z)))
    (hclose : ∀ z ∈ D, |z (Fin.last n) - θ (Fin.init z)| < (1 / 2) * |z (Fin.last n)|) :
    PreparedFamily D (Fin.elim0 : Fin 0 → Space (n + 1) → ℝ) where
  center := θ
  centerDefinable := hθdef
  centerAnalytic := hθan
  side := s
  sideSign := hs
  centerSign := hsign
  centerClose := Or.inr ⟨1 / 2, by norm_num, by norm_num, hclose⟩
  coefficient := Fin.elim0
  coefficientDefinable := fun i => Fin.elim0 i
  coefficientAnalytic := fun i => Fin.elim0 i
  coefficientZero := fun i => Fin.elim0 i
  exponent := Fin.elim0
  argumentCount := 0
  argumentCoefficient := Fin.elim0
  argumentDefinable := fun j => Fin.elim0 j
  argumentAnalytic := fun j => Fin.elim0 j
  argumentExponent := Fin.elim0
  unit := Fin.elim0
  unitNeighborhood := ⟨univ, isOpen_univ, subset_univ _, fun i => Fin.elim0 i⟩
  boundedArguments := fun _ _ j => Fin.elim0 j
  representation := fun i => Fin.elim0 i

/-- When `Q.center - P.center` has constant strict sign `s₀` on `C`, `C` has a
finite definable prepared cover for `Fin.append f g`. -/
theorem exists_sign_fixed_distinct_center_recenter_cover
    {n N M : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hC : GloballySubanalytic C)
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hsep : ∀ p ∈ parameterBase C, 0 < s₀ * (Q.center p - P.center p)) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (Fin.append f g)) := by
  classical
  obtain ⟨a, ha0, ha1, hQfar⟩ := Q.exists_uniform_recenter_far_radius
  obtain ⟨ρ_near, hρn0, hρn1, hQnear⟩ := Q.exists_uniform_recenter_radius
  obtain ⟨c, hc0, _hc1, hPfar⟩ := P.exists_uniform_recenter_far_radius
  let b : ℝ := ρ_near⁻¹
  have hb1 : 1 < b := (one_lt_inv₀ hρn0).mpr hρn1
  have hab : a < b := ha1.trans hb1
  let δ : Space n → ℝ := fun p => s₀ * (Q.center p - P.center p)
  let d₁ : Space (n + 1) → ℝ := fun z => P.side * (z (Fin.last n) - P.center (Fin.init z))
  let d₂ : Space (n + 1) → ℝ := fun z => Q.side * (z (Fin.last n) - Q.center (Fin.init z))
  have hbase : GloballySubanalytic (parameterBase C) := GloballySubanalytic.projection hC
  have hmaps : MapsTo Fin.init C (parameterBase C) := by
    intro z hz
    refine ⟨z (Fin.last n), ?_⟩
    simpa only [Fin.snoc_init_self] using hz
  have hinit (j : Fin n) : GloballySubanalyticOn C (fun z => (Fin.init z) j) := by
    refine (GloballySubanalyticOn.coordinate hC j.castSucc).congr (fun z _ => ?_)
    simp only [Fin.init_def]
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hPC : GloballySubanalyticOn C (fun z => P.center (Fin.init z)) :=
    P.centerDefinable.comp hC Fin.init hinit hmaps
  have hQC : GloballySubanalyticOn C (fun z => Q.center (Fin.init z)) :=
    Q.centerDefinable.comp hC Fin.init hinit hmaps
  have hδB : GloballySubanalyticOn (parameterBase C) δ :=
    (GloballySubanalyticOn.const hbase s₀).mul
      (Q.centerDefinable.sub P.centerDefinable hbase) hbase
  have hδan : AnalyticOn ℝ δ (parameterBase C) :=
    (analyticOn_const (v := s₀)).mul (Q.centerAnalytic.sub P.centerAnalytic)
  have hδC : GloballySubanalyticOn C (fun z => δ (Fin.init z)) :=
    hδB.comp hC Fin.init hinit hmaps
  have hd₁C : GloballySubanalyticOn C d₁ :=
    (GloballySubanalyticOn.const hC P.side).mul (hlast.sub hPC hC) hC
  have hd₂C : GloballySubanalyticOn C d₂ :=
    (GloballySubanalyticOn.const hC Q.side).mul (hlast.sub hQC hC) hC
  have hPsideAbs : |P.side| = 1 := by
    rcases P.sideSign with h | h <;> simp only [h, abs_neg, abs_one]
  have hPsideSq : P.side * P.side = 1 := by
    rcases P.sideSign with h | h <;> rw [h] <;> norm_num
  have hQsideAbs : |Q.side| = 1 := by
    rcases Q.sideSign with h | h <;> simp only [h, abs_neg, abs_one]
  have hs₀Abs : |s₀| = 1 := by
    rcases hs₀ with h | h <;> simp only [h, abs_neg, abs_one]
  have hs₀Sq : s₀ * s₀ = 1 := by
    rcases hs₀ with h | h <;> rw [h] <;> norm_num
  have hd₁_abs (z : Space (n + 1)) (hz : z ∈ C) :
      d₁ z = |z (Fin.last n) - P.center (Fin.init z)| := by
    have hpos := P.centerSign z hz
    calc
      d₁ z = |P.side * (z (Fin.last n) - P.center (Fin.init z))| :=
        (abs_of_pos hpos).symm
      _ = |z (Fin.last n) - P.center (Fin.init z)| := by
        rw [abs_mul, hPsideAbs, one_mul]
  have hd₂_abs (z : Space (n + 1)) (hz : z ∈ C) :
      d₂ z = |z (Fin.last n) - Q.center (Fin.init z)| := by
    have hpos := Q.centerSign z hz
    calc
      d₂ z = |Q.side * (z (Fin.last n) - Q.center (Fin.init z))| :=
        (abs_of_pos hpos).symm
      _ = |z (Fin.last n) - Q.center (Fin.init z)| := by
        rw [abs_mul, hQsideAbs, one_mul]
  have hδ_abs (p : Space n) (hp : p ∈ parameterBase C) :
      δ p = |Q.center p - P.center p| := by
    have hpos := hsep p hp
    calc
      δ p = |s₀ * (Q.center p - P.center p)| := (abs_of_pos hpos).symm
      _ = |Q.center p - P.center p| := by rw [abs_mul, hs₀Abs, one_mul]
  -- Piece D₁: d₁ z ≤ a * δ (Fin.init z)
  let D₁ : Set (Space (n + 1)) := {z | z ∈ C ∧ d₁ z ≤ a * δ (Fin.init z)}
  have hD₁def : GloballySubanalytic D₁ :=
    GloballySubanalyticOn.le_locus hC hd₁C
      ((GloballySubanalyticOn.const hC a).mul hδC hC)
  have hD₁sub : D₁ ⊆ C := fun _ hz => hz.1
  have hD₁prep : Nonempty (PreparedFamily D₁ (Fin.append f g)) := by
    let P₁ := P.restrict hD₁def hD₁sub
    have hsep₁ (p : Space n) (hp : p ∈ parameterBase D₁) :
        0 < s₀ * (Q.center p - P₁.center p) := by
      rcases hp with ⟨x, hx⟩
      exact hsep p ⟨x, hx.1⟩
    have hfar₁ (z : Space (n + 1)) (hz : z ∈ D₁) :
        |z (Fin.last n) - P₁.center (Fin.init z)| ≤
          a * |Q.center (Fin.init z) - P₁.center (Fin.init z)| := by
      change |z (Fin.last n) - P.center (Fin.init z)| ≤
        a * |Q.center (Fin.init z) - P.center (Fin.init z)|
      rw [← hd₁_abs z hz.1, ← hδ_abs (Fin.init z) (hmaps hz.1)]
      exact hz.2
    obtain ⟨⟨R₁, hR₁, _⟩⟩ := hQfar P₁ hD₁def hD₁sub s₀ hs₀ hsep₁ hfar₁
    exact ⟨P₁.append R₁ (fun x _ => congrFun hR₁.symm x)⟩
  -- Piece D₂: δ (Fin.init z) ≤ ρ_near * d₁ z
  let D₂ : Set (Space (n + 1)) := {z | z ∈ C ∧ δ (Fin.init z) ≤ ρ_near * d₁ z}
  have hD₂def : GloballySubanalytic D₂ :=
    GloballySubanalyticOn.le_locus hC hδC
      ((GloballySubanalyticOn.const hC ρ_near).mul hd₁C hC)
  have hD₂sub : D₂ ⊆ C := fun _ hz => hz.1
  have hD₂prep : Nonempty (PreparedFamily D₂ (Fin.append f g)) := by
    let P₂ := P.restrict hD₂def hD₂sub
    have hclose₂ (z : Space (n + 1)) (hz : z ∈ D₂) :
        |Q.center (Fin.init z) - P₂.center (Fin.init z)| ≤
          ρ_near * |z (Fin.last n) - P₂.center (Fin.init z)| := by
      change |Q.center (Fin.init z) - P.center (Fin.init z)| ≤
        ρ_near * |z (Fin.last n) - P.center (Fin.init z)|
      rw [← hδ_abs (Fin.init z) (hmaps hz.1), ← hd₁_abs z hz.1]
      exact hz.2
    obtain ⟨⟨R₂, hR₂⟩⟩ := hQnear P₂ hD₂def hD₂sub hclose₂
    exact ⟨P₂.append R₂ (fun x _ => congrFun hR₂.symm x)⟩
  -- Piece D₃: d₂ z ≤ c * δ (Fin.init z)
  let D₃ : Set (Space (n + 1)) := {z | z ∈ C ∧ d₂ z ≤ c * δ (Fin.init z)}
  have hD₃def : GloballySubanalytic D₃ :=
    GloballySubanalyticOn.le_locus hC hd₂C
      ((GloballySubanalyticOn.const hC c).mul hδC hC)
  have hD₃sub : D₃ ⊆ C := fun _ hz => hz.1
  have hD₃prep : Nonempty (PreparedFamily D₃ (Fin.append f g)) := by
    let Q₃ := Q.restrict hD₃def hD₃sub
    have hns₀ : -s₀ = 1 ∨ -s₀ = -1 := by
      rcases hs₀ with h | h
      · right; rw [h]
      · left; rw [h, neg_neg]
    have hsep₃ (p : Space n) (hp : p ∈ parameterBase D₃) :
        0 < (-s₀) * (P.center p - Q₃.center p) := by
      rcases hp with ⟨x, hx⟩
      have hpos := hsep p ⟨x, hx.1⟩
      change 0 < (-s₀) * (P.center p - Q.center p)
      linarith
    have hfar₃ (z : Space (n + 1)) (hz : z ∈ D₃) :
        |z (Fin.last n) - Q₃.center (Fin.init z)| ≤
          c * |P.center (Fin.init z) - Q₃.center (Fin.init z)| := by
      change |z (Fin.last n) - Q.center (Fin.init z)| ≤
        c * |P.center (Fin.init z) - Q.center (Fin.init z)|
      rw [abs_sub_comm (P.center (Fin.init z)), ← hd₂_abs z hz.1,
        ← hδ_abs (Fin.init z) (hmaps hz.1)]
      exact hz.2
    obtain ⟨⟨R₃, hR₃, _⟩⟩ := hPfar Q₃ hD₃def hD₃sub (-s₀) hns₀ hsep₃ hfar₃
    exact ⟨R₃.append Q₃ (fun x _ => congrFun hR₃ x)⟩
  -- Middle annulus strips M_k
  let η : ℝ := min (a / 12) (min (c / 4) (min (c * (a / 4)) (a * (c / 4))))
  have hη0 : 0 < η := by
    refine lt_min (by linarith) (lt_min (by linarith) (lt_min ?_ ?_))
    · exact mul_pos hc0 (by linarith)
    · exact mul_pos ha0 (by linarith)
  have hη_a12 : η ≤ a / 12 := min_le_left _ _
  have hη_c4 : η ≤ c / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_ca4 : η ≤ c * (a / 4) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_ac4 : η ≤ a * (c / 4) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K : ℕ := Nat.floor ((b - a) / η) + 1
  let u : Fin K → ℝ := fun k => a + (k.val : ℝ) * η
  let t : Fin K → ℝ := fun k => u k - η
  let M : Fin K → Set (Space (n + 1)) := fun k =>
    ({z | z ∈ C ∧ u k * δ (Fin.init z) ≤ d₁ z} ∩
      {z | z ∈ C ∧ d₁ z ≤ (u k + η) * δ (Fin.init z)}) ∩
      {z | z ∈ C ∧ c * δ (Fin.init z) ≤ d₂ z}
  have hMdef (k : Fin K) : GloballySubanalytic (M k) := by
    have h1 := GloballySubanalyticOn.le_locus hC
      ((GloballySubanalyticOn.const hC (u k)).mul hδC hC) hd₁C
    have h2 := GloballySubanalyticOn.le_locus hC hd₁C
      ((GloballySubanalyticOn.const hC (u k + η)).mul hδC hC)
    have h3 := GloballySubanalyticOn.le_locus hC
      ((GloballySubanalyticOn.const hC c).mul hδC hC) hd₂C
    exact (h1.inter h2).inter h3
  have hMsub (k : Fin K) : M k ⊆ C := fun _ hz => hz.1.1.1
  have hMprep (k : Fin K) : Nonempty (PreparedFamily (M k) (Fin.append f g)) := by
    by_cases hne : (M k).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have htk_ge : a / 2 ≤ t k := by
        have hk0 : (0 : ℝ) ≤ (k.val : ℝ) * η :=
          mul_nonneg (Nat.cast_nonneg _) hη0.le
        dsimp only [t, u]
        linarith
      have htk_pos : 0 < t k := lt_of_lt_of_le (by linarith) htk_ge
      let θ : Space n → ℝ := fun p => P.center p + P.side * (t k * δ p)
      have hbaseM : GloballySubanalytic (parameterBase (M k)) :=
        GloballySubanalytic.projection (hMdef k)
      have hbaseSub : parameterBase (M k) ⊆ parameterBase C := by
        rintro p ⟨x, hx⟩
        exact ⟨x, hMsub k hx⟩
      have hθdefC : GloballySubanalyticOn (parameterBase C) θ :=
        P.centerDefinable.add
          ((GloballySubanalyticOn.const hbase (P.side * t k)).mul hδB hbase
            |>.congr (fun p _ => by ring)) hbase
      have hθanC : AnalyticOn ℝ θ (parameterBase C) :=
        P.centerAnalytic.add
          ((analyticOn_const (v := P.side)).mul
            ((analyticOn_const (v := t k)).mul hδan))
      have hθdef : GloballySubanalyticOn (parameterBase (M k)) θ :=
        hθdefC.mono hbaseM hbaseSub
      have hθan : AnalyticOn ℝ θ (parameterBase (M k)) :=
        hθanC.mono hbaseSub
      have hdist_eq (z : Space (n + 1)) :
          P.side * (z (Fin.last n) - θ (Fin.init z)) =
            d₁ z - t k * δ (Fin.init z) := by
        dsimp only [θ, d₁]
        calc
          P.side * (z (Fin.last n) - (P.center (Fin.init z) + P.side * (t k * δ (Fin.init z)))) =
              P.side * (z (Fin.last n) - P.center (Fin.init z)) -
                (P.side * P.side) * (t k * δ (Fin.init z)) := by ring
          _ = P.side * (z (Fin.last n) - P.center (Fin.init z)) - t k * δ (Fin.init z) := by
            rw [hPsideSq, one_mul]
      have hM_bounds (z : Space (n + 1)) (hz : z ∈ M k) :
          η * δ (Fin.init z) ≤ d₁ z - t k * δ (Fin.init z) ∧
            d₁ z - t k * δ (Fin.init z) ≤ (2 * η) * δ (Fin.init z) := by
        have hlow := hz.1.1.2
        have hhigh := hz.1.2.2
        dsimp only [t]
        constructor <;> linarith
      have hZsign (z : Space (n + 1)) (hz : z ∈ M k) :
          0 < P.side * (z (Fin.last n) - θ (Fin.init z)) := by
        rw [hdist_eq]
        have hδpos := hsep (Fin.init z) (hmaps (hMsub k hz))
        exact lt_of_lt_of_le (mul_pos hη0 hδpos) (hM_bounds z hz).1
      have hZabs (z : Space (n + 1)) (hz : z ∈ M k) :
          |z (Fin.last n) - θ (Fin.init z)| = d₁ z - t k * δ (Fin.init z) := by
        calc
          |z (Fin.last n) - θ (Fin.init z)| =
              |P.side * (z (Fin.last n) - θ (Fin.init z))| := by
            rw [abs_mul, hPsideAbs, one_mul]
          _ = d₁ z - t k * δ (Fin.init z) := by
            rw [abs_of_pos (hZsign z hz), hdist_eq]
      have hZclose (z : Space (n + 1)) (hz : z ∈ M k) :
          |z (Fin.last n) - θ (Fin.init z)| < (1 / 2) * |z (Fin.last n)| := by
        have hzC : z ∈ C := hMsub k hz
        have hδpos : 0 < δ (Fin.init z) := hsep (Fin.init z) (hmaps hzC)
        have h1 : |z (Fin.last n) - θ (Fin.init z)| ≤ (2 * η) * δ (Fin.init z) := by
          rw [hZabs z hz]
          exact (hM_bounds z hz).2
        have h2 : 2 * η < (1 / 2) * t k := by linarith
        have h3 : (2 * η) * δ (Fin.init z) < (1 / 2) * (t k * δ (Fin.init z)) := by
          nlinarith
        have h4 : t k * δ (Fin.init z) ≤ d₁ z := by
          have hlow := (hM_bounds z hz).1
          linarith [mul_pos hη0 hδpos]
        have h5 : d₁ z ≤ |z (Fin.last n)| := by
          rw [hd₁_abs z hzC]
          exact P.dist_le_abs_last hzC
        linarith
      let Z : PreparedFamily (M k) (Fin.elim0 : Fin 0 → Space (n + 1) → ℝ) :=
        PreparedFamily.dummyOfCenter θ P.side hθdef hθan P.sideSign hZsign hZclose
      -- Recenter P to Z.center = θ
      have hnPside : -P.side = 1 ∨ -P.side = -1 := by
        rcases P.sideSign with h | h
        · right; rw [h]
        · left; rw [h, neg_neg]
      have hPsep_eq (p : Space n) : (-P.side) * (P.center p - Z.center p) = t k * δ p := by
        change (-P.side) * (P.center p - (P.center p + P.side * (t k * δ p))) = t k * δ p
        calc
          (-P.side) * (P.center p - (P.center p + P.side * (t k * δ p))) =
              (P.side * P.side) * (t k * δ p) := by ring
          _ = t k * δ p := by rw [hPsideSq, one_mul]
      have hPsep (p : Space n) (hp : p ∈ parameterBase (M k)) :
          0 < (-P.side) * (P.center p - Z.center p) := by
        rw [hPsep_eq]
        exact mul_pos htk_pos (hsep p (hbaseSub hp))
      have hPfar_bound (z : Space (n + 1)) (hz : z ∈ M k) :
          |z (Fin.last n) - Z.center (Fin.init z)| ≤
            c * |P.center (Fin.init z) - Z.center (Fin.init z)| := by
        have hδpos : 0 < δ (Fin.init z) := hsep (Fin.init z) (hmaps (hMsub k hz))
        have hPabs : |P.center (Fin.init z) - Z.center (Fin.init z)| =
            t k * δ (Fin.init z) := by
          calc
            |P.center (Fin.init z) - Z.center (Fin.init z)| =
                |(-P.side) * (P.center (Fin.init z) - Z.center (Fin.init z))| := by
              rw [abs_mul, abs_neg, hPsideAbs, one_mul]
            _ = t k * δ (Fin.init z) := by
              rw [hPsep_eq, abs_of_pos (mul_pos htk_pos hδpos)]
        change |z (Fin.last n) - θ (Fin.init z)| ≤
          c * |P.center (Fin.init z) - Z.center (Fin.init z)|
        rw [hZabs z hz, hPabs]
        have h1 := (hM_bounds z hz).2
        have h2 : 2 * η ≤ c * t k := by nlinarith [hc0, hη_ca4, htk_ge]
        nlinarith
      obtain ⟨⟨P_k, hP_k, _⟩⟩ :=
        hPfar Z (hMdef k) (hMsub k) (-P.side) hnPside hPsep hPfar_bound
      -- Recenter Q to Z.center = θ
      let α : ℝ := s₀ - P.side * t k
      have hQdiff_eq (p : Space n) : Q.center p - Z.center p = α * δ p := by
        change Q.center p - (P.center p + P.side * (t k * δ p)) =
          (s₀ - P.side * t k) * (s₀ * (Q.center p - P.center p))
        calc
          Q.center p - (P.center p + P.side * (t k * δ p)) =
              (s₀ * s₀) * (Q.center p - P.center p) -
                P.side * (t k * (s₀ * (Q.center p - P.center p))) := by
            rw [hs₀Sq, one_mul]
            dsimp only [δ]
            ring
          _ = (s₀ - P.side * t k) * (s₀ * (Q.center p - P.center p)) := by ring
      have hα_ge : c / 2 ≤ |α| := by
        have hz₀C : z₀ ∈ C := hMsub k hz₀
        have hδ₀ : 0 < δ (Fin.init z₀) := hsep (Fin.init z₀) (hmaps hz₀C)
        have hd₂₀ : c * δ (Fin.init z₀) ≤ d₂ z₀ := hz₀.2.2
        have htri : d₂ z₀ ≤ |z₀ (Fin.last n) - θ (Fin.init z₀)| +
            |Q.center (Fin.init z₀) - Z.center (Fin.init z₀)| := by
          rw [hd₂_abs z₀ hz₀C]
          change |z₀ (Fin.last n) - Q.center (Fin.init z₀)| ≤
            |z₀ (Fin.last n) - θ (Fin.init z₀)| +
              |Q.center (Fin.init z₀) - θ (Fin.init z₀)|
          calc
            |z₀ (Fin.last n) - Q.center (Fin.init z₀)| =
                |(z₀ (Fin.last n) - θ (Fin.init z₀)) -
                  (Q.center (Fin.init z₀) - θ (Fin.init z₀))| := by ring_nf
            _ ≤ |z₀ (Fin.last n) - θ (Fin.init z₀)| +
                |Q.center (Fin.init z₀) - θ (Fin.init z₀)| := abs_sub _ _
        have hQabs₀ : |Q.center (Fin.init z₀) - Z.center (Fin.init z₀)| =
            |α| * δ (Fin.init z₀) := by
          rw [hQdiff_eq, abs_mul, abs_of_pos hδ₀]
        have hZ₀ : |z₀ (Fin.last n) - θ (Fin.init z₀)| ≤ (c / 2) * δ (Fin.init z₀) := by
          rw [hZabs z₀ hz₀]
          have hb₀ := (hM_bounds z₀ hz₀).2
          nlinarith [hη_c4, hδ₀]
        nlinarith
      let sQ : ℝ := if 0 ≤ α then 1 else -1
      have hsQ : sQ = 1 ∨ sQ = -1 := by
        dsimp only [sQ]
        split_ifs <;> [left; right] <;> rfl
      have hsQ_mul : sQ * α = |α| := by
        dsimp only [sQ]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hQsep (p : Space n) (hp : p ∈ parameterBase (M k)) :
          0 < sQ * (Q.center p - Z.center p) := by
        rw [hQdiff_eq, ← mul_assoc, hsQ_mul]
        have hαpos : 0 < |α| := lt_of_lt_of_le (by linarith) hα_ge
        exact mul_pos hαpos (hsep p (hbaseSub hp))
      have hQfar_bound (z : Space (n + 1)) (hz : z ∈ M k) :
          |z (Fin.last n) - Z.center (Fin.init z)| ≤
            a * |Q.center (Fin.init z) - Z.center (Fin.init z)| := by
        have hδpos : 0 < δ (Fin.init z) := hsep (Fin.init z) (hmaps (hMsub k hz))
        have hQabs : |Q.center (Fin.init z) - Z.center (Fin.init z)| =
            |α| * δ (Fin.init z) := by
          rw [hQdiff_eq, abs_mul, abs_of_pos hδpos]
        change |z (Fin.last n) - θ (Fin.init z)| ≤
          a * |Q.center (Fin.init z) - Z.center (Fin.init z)|
        rw [hZabs z hz, hQabs]
        have h1 := (hM_bounds z hz).2
        have h2 : 2 * η ≤ a * |α| := by nlinarith [ha0, hη_ac4, hα_ge]
        nlinarith
      obtain ⟨⟨Q_k, hQ_k, _⟩⟩ :=
        hQfar Z (hMdef k) (hMsub k) sQ hsQ hQsep hQfar_bound
      exact ⟨P_k.append Q_k (fun x _ => congrFun (hP_k.trans hQ_k.symm) x)⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact ⟨PreparedFamily.empty (Fin.append f g)⟩
  -- Assemble the 3 outer pieces and K middle strips
  let I := Fin 3 ⊕ Fin K
  let pieceI : I → Set (Space (n + 1)) :=
    Sum.elim (fun j : Fin 3 => match j with
      | ⟨0, _⟩ => D₁
      | ⟨1, _⟩ => D₂
      | ⟨2, _⟩ => D₃) M
  have hpieceI_def : ∀ s : I, GloballySubanalytic (pieceI s) := by
    rintro (j | k)
    · fin_cases j
      · exact hD₁def
      · exact hD₂def
      · exact hD₃def
    · exact hMdef k
  have hpieceI_prep : ∀ s : I, Nonempty (PreparedFamily (pieceI s) (Fin.append f g)) := by
    rintro (j | k)
    · fin_cases j
      · exact hD₁prep
      · exact hD₂prep
      · exact hD₃prep
    · exact hMprep k
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun q => pieceI (e.symm q),
    fun q => hpieceI_def (e.symm q), ?_, fun q => hpieceI_prep (e.symm q)⟩
  intro z hz
  by_cases h1 : d₁ z ≤ a * δ (Fin.init z)
  · refine ⟨e (Sum.inl 0), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inl 0)))
    rw [Equiv.symm_apply_apply]
    exact ⟨hz, h1⟩
  · by_cases h2 : δ (Fin.init z) ≤ ρ_near * d₁ z
    · refine ⟨e (Sum.inl 1), ?_⟩
      change z ∈ pieceI (e.symm (e (Sum.inl 1)))
      rw [Equiv.symm_apply_apply]
      exact ⟨hz, h2⟩
    · by_cases h3 : d₂ z ≤ c * δ (Fin.init z)
      · refine ⟨e (Sum.inl 2), ?_⟩
        change z ∈ pieceI (e.symm (e (Sum.inl 2)))
        rw [Equiv.symm_apply_apply]
        exact ⟨hz, h3⟩
      · have h1' := not_le.mp h1
        have h2' := not_le.mp h2
        have h3' := not_le.mp h3
        have hδpos : 0 < δ (Fin.init z) := hsep (Fin.init z) (hmaps hz)
        have hd₁_le_b : d₁ z ≤ b * δ (Fin.init z) := by
          dsimp only [b]
          rw [inv_mul_eq_div, le_div_iff₀ hρn0, mul_comm]
          exact h2'.le
        let r : ℝ := d₁ z / δ (Fin.init z) - a
        have hr0 : 0 ≤ r := by
          dsimp only [r]
          rw [sub_nonneg, le_div_iff₀ hδpos]
          exact h1'.le
        have hrb : r ≤ b - a := by
          dsimp only [r]
          rw [sub_le_sub_iff_right, div_le_iff₀ hδpos]
          exact hd₁_le_b
        let m : ℕ := Nat.floor (r / η)
        have hmK : m < K := by
          dsimp only [m, K]
          exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hrb hη0.le))
        let k : Fin K := ⟨m, hmK⟩
        have hlow_div : (m : ℝ) * η ≤ r := by
          have hfl := Nat.floor_le (div_nonneg hr0 hη0.le)
          exact (le_div_iff₀ hη0).mp hfl
        have hhigh_div : r ≤ ((m : ℝ) + 1) * η := by
          have hlt := (div_lt_iff₀ hη0).mp (Nat.lt_floor_add_one (r / η))
          exact hlt.le
        have hzk : z ∈ M k := by
          refine ⟨⟨⟨hz, ?_⟩, ⟨hz, ?_⟩⟩, ⟨hz, h3'.le⟩⟩
          · have hle : u k ≤ d₁ z / δ (Fin.init z) := by
              dsimp only [u, k, r] at hlow_div ⊢
              linarith
            exact (le_div_iff₀ hδpos).mp hle
          · have hle : d₁ z / δ (Fin.init z) ≤ u k + η := by
              dsimp only [u, k, r] at hhigh_div ⊢
              linarith
            exact (div_le_iff₀ hδpos).mp hle
        refine ⟨e (Sum.inr k), ?_⟩
        change z ∈ pieceI (e.symm (e (Sum.inr k)))
        rw [Equiv.symm_apply_apply]
        exact hzk

/-- On the remainder locus of `exists_sign_split_recenter_cover` where both the
first center distance and the center separation are nonzero, the two prepared
families admit a finite globally subanalytic cover on each piece of which their
append `Fin.append f g` is prepared. -/
theorem exists_distinct_center_recenter_prepared_cover
    {n N M : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hC : GloballySubanalytic C)
    (_hd1 : ∀ z ∈ C, z (Fin.last n) - P.center (Fin.init z) ≠ 0)
    (hdelta : ∀ z ∈ C, Q.center (Fin.init z) - P.center (Fin.init z) ≠ 0) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (Fin.append f g)) := by
  classical
  have hbase : GloballySubanalytic (parameterBase C) := GloballySubanalytic.projection hC
  have hmaps : MapsTo Fin.init C (parameterBase C) := by
    intro z hz
    refine ⟨z (Fin.last n), ?_⟩
    simpa only [Fin.snoc_init_self] using hz
  have hinit (j : Fin n) : GloballySubanalyticOn C (fun z => (Fin.init z) j) := by
    refine (GloballySubanalyticOn.coordinate hC j.castSucc).congr (fun z _ => ?_)
    simp only [Fin.init_def]
  have hPC : GloballySubanalyticOn C (fun z => P.center (Fin.init z)) :=
    P.centerDefinable.comp hC Fin.init hinit hmaps
  have hQC : GloballySubanalyticOn C (fun z => Q.center (Fin.init z)) :=
    Q.centerDefinable.comp hC Fin.init hinit hmaps
  let Cpos : Set (Space (n + 1)) := {z | z ∈ C ∧ P.center (Fin.init z) ≤ Q.center (Fin.init z)}
  let Cneg : Set (Space (n + 1)) := {z | z ∈ C ∧ Q.center (Fin.init z) ≤ P.center (Fin.init z)}
  have hCposDef : GloballySubanalytic Cpos := GloballySubanalyticOn.le_locus hC hPC hQC
  have hCnegDef : GloballySubanalytic Cneg := GloballySubanalyticOn.le_locus hC hQC hPC
  have hCposSub : Cpos ⊆ C := fun _ hz => hz.1
  have hCnegSub : Cneg ⊆ C := fun _ hz => hz.1
  have hsepPos (p : Space n) (hp : p ∈ parameterBase Cpos) :
      0 < (1 : ℝ) * (Q.center p - P.center p) := by
    rcases hp with ⟨x, hx⟩
    have hne : Q.center p - P.center p ≠ 0 := by
      simpa only [Fin.init_snoc] using hdelta (Fin.snoc p x) hx.1
    have hle : P.center p ≤ Q.center p := by
      simpa only [Fin.init_snoc] using hx.2
    have hlt : 0 < Q.center p - P.center p :=
      lt_of_le_of_ne (sub_nonneg.mpr hle) hne.symm
    linarith
  have hsepNeg (p : Space n) (hp : p ∈ parameterBase Cneg) :
      0 < (-1 : ℝ) * (Q.center p - P.center p) := by
    rcases hp with ⟨x, hx⟩
    have hne : Q.center p - P.center p ≠ 0 := by
      simpa only [Fin.init_snoc] using hdelta (Fin.snoc p x) hx.1
    have hle : Q.center p ≤ P.center p := by
      simpa only [Fin.init_snoc] using hx.2
    have hlt : Q.center p - P.center p < 0 :=
      lt_of_le_of_ne (sub_nonpos.mpr hle) hne
    linarith
  obtain ⟨J₁, A₁, hA₁def, hA₁cov, hA₁prep⟩ :=
    exists_sign_fixed_distinct_center_recenter_cover
      (P.restrict hCposDef hCposSub) (Q.restrict hCposDef hCposSub)
      hCposDef 1 (Or.inl rfl) hsepPos
  obtain ⟨J₂, A₂, hA₂def, hA₂cov, hA₂prep⟩ :=
    exists_sign_fixed_distinct_center_recenter_cover
      (P.restrict hCnegDef hCnegSub) (Q.restrict hCnegDef hCnegSub)
      hCnegDef (-1) (Or.inr rfl) hsepNeg
  let I := Fin J₁ ⊕ Fin J₂
  let pieceI : I → Set (Space (n + 1)) := Sum.elim A₁ A₂
  have hpieceI_def : ∀ s : I, GloballySubanalytic (pieceI s) := by
    rintro (k₁ | k₂)
    · exact hA₁def k₁
    · exact hA₂def k₂
  have hpieceI_prep : ∀ s : I, Nonempty (PreparedFamily (pieceI s) (Fin.append f g)) := by
    rintro (k₁ | k₂)
    · exact hA₁prep k₁
    · exact hA₂prep k₂
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun q => pieceI (e.symm q),
    fun q => hpieceI_def (e.symm q), ?_, fun q => hpieceI_prep (e.symm q)⟩
  intro z hz
  rcases le_total (P.center (Fin.init z)) (Q.center (Fin.init z)) with hle | hle
  · obtain ⟨k₁, hzk₁⟩ := hA₁cov z ⟨hz, hle⟩
    refine ⟨e (Sum.inl k₁), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inl k₁)))
    rw [Equiv.symm_apply_apply]
    exact hzk₁
  · obtain ⟨k₂, hzk₂⟩ := hA₂cov z ⟨hz, hle⟩
    refine ⟨e (Sum.inr k₂), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inr k₂)))
    rw [Equiv.symm_apply_apply]
    exact hzk₂

end Hilbert16.Preparation
