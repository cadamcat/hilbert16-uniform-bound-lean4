import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenDoubleFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Neighbouring frozen double formal sums in the outer order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A summand `c * z ^ r` with `r < J` has norm at most `G * (1/2)^r`, since `r! ≤ J^r` and
`G * J * ‖z‖ ≤ 1/2`. -/
private lemma outerGevreySummand_le {J : ℕ} {G : ℝ} (hG : 0 ≤ G) (z : ℂ)
    (hsmall : G * (J : ℝ) * ‖z‖ ≤ 1 / 2) (c : ℂ) (r : ℕ) (hrJ : r < J)
    (hc : ‖c‖ ≤ G ^ (r + 1) * (r.factorial : ℝ)) :
    ‖c * z ^ r‖ ≤ G * (1 / 2 : ℝ) ^ r := by
  have hfac : (r.factorial : ℝ) ≤ (J : ℝ) ^ r := by
    have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
    have h2 : r ^ r ≤ J ^ r := Nat.pow_le_pow_left hrJ.le r
    exact_mod_cast h1.trans h2
  have hq0 : 0 ≤ G * (J : ℝ) * ‖z‖ :=
    mul_nonneg (mul_nonneg hG (Nat.cast_nonneg J)) (norm_nonneg z)
  have hpow : (G * (J : ℝ) * ‖z‖) ^ r ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_left₀ hq0 hsmall r
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖z‖ ^ r
      ≤ (G ^ (r + 1) * (r.factorial : ℝ)) * ‖z‖ ^ r :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) r)
    _ ≤ (G ^ (r + 1) * (J : ℝ) ^ r) * ‖z‖ ^ r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (pow_nonneg hG _))
          (pow_nonneg (norm_nonneg z) r)
    _ = G * (G * (J : ℝ) * ‖z‖) ^ r := by ring
    _ ≤ G * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow hG

/-- The tail of an optimal Gevrey sum over `Ico J₁ J₂` is geometrically small in `J₁`. -/
private lemma outerGevreyTail_le {J₁ J₂ : ℕ} {G : ℝ} (hG : 0 ≤ G) (z : ℂ)
    (hsmall : G * (J₂ : ℝ) * ‖z‖ ≤ 1 / 2) (coeff : ℕ → ℂ)
    (hcoeff : ∀ r : ℕ, r < J₂ → ‖coeff r‖ ≤ G ^ (r + 1) * (r.factorial : ℝ)) :
    ‖∑ r ∈ Finset.Ico J₁ J₂, coeff r * z ^ r‖ ≤ 2 * G * (1 / 2 : ℝ) ^ J₁ := by
  have hgeom : ∑ r ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ r ≤ 2 * (1 / 2 : ℝ) ^ J₁ := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ k ∈ Finset.range (J₂ - J₁),
        (1 / 2 : ℝ) ^ (J₁ + k) = (1 / 2 : ℝ) ^ J₁ * (1 / 2 : ℝ) ^ k :=
      fun k _ => pow_add _ _ _
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h2 := sum_geometric_two_le (J₂ - J₁)
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ J₁ := by positivity
    have := mul_le_mul_of_nonneg_left h2 hpos
    linarith
  calc ‖∑ r ∈ Finset.Ico J₁ J₂, coeff r * z ^ r‖
      ≤ ∑ r ∈ Finset.Ico J₁ J₂, ‖coeff r * z ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Ico J₁ J₂, G * (1 / 2 : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro r hr
        have hrJ : r < J₂ := (Finset.mem_Ico.mp hr).2
        exact outerGevreySummand_le hG z hsmall (coeff r) r hrJ (hcoeff r hrJ)
    _ = G * ∑ r ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ r := by rw [Finset.mul_sum]
    _ ≤ G * (2 * (1 / 2 : ℝ) ^ J₁) := mul_le_mul_of_nonneg_left hgeom hG
    _ = 2 * G * (1 / 2 : ℝ) ^ J₁ := by ring

/-- `(1/2)^N` is at most `2 * exp (-(x * log 2))` once `x - 1 ≤ N`. -/
private lemma half_pow_le_two_mul_exp_neg (x : ℝ) (N : ℕ) (hN : x - 1 ≤ (N : ℝ)) :
    (1 / 2 : ℝ) ^ N ≤ 2 * Real.exp (-(x * Real.log 2)) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hinv : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hkey : (1 / 2 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
    rw [hinv, ← Real.exp_nat_mul]
    congr 1
    ring
  have hmul : (x - 1) * Real.log 2 ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hN hl
  have hle : Real.exp (-((N : ℝ) * Real.log 2)) ≤ Real.exp (-((x - 1) * Real.log 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-((x - 1) * Real.log 2)) = 2 * Real.exp (-(x * Real.log 2)) := by
    have h : -((x - 1) * Real.log 2) = -(x * Real.log 2) + Real.log 2 := by ring
    rw [h, Real.exp_add, Real.exp_log two_pos]
    ring
  rw [hkey]
  linarith

/-- Frozen double formal sums at neighbouring outer orders differ by an exponentially small amount in
the smaller outer anchor.

Proof sketch. With `N₁ := binOrderOuter … p ≤ N₂ := binOrderOuter … p₁` (`p ≤ p₁`), the difference is
`-∑_{r ∈ Ico N₁ N₂} zQ^r · I_r` with `I_r := ∑_{s < binOrderInner … p'} chargeSeries (formal r s) ζ · zq^s`,
`‖I_r‖ ≤ Ci G^{r+1} r!` (`exists_frozenInnerFormalSum_bound`, `FrozenInnerFormalBound.lean:24`). Apply
`norm_optimalGevreySum_tail_le` to `coeff r := I_r / Ci` with `G N₂ ‖zQ‖ ≤ 3/8` (`hcap`, the floor bound of
`binOrderOuter`, `‖zQ‖ ≤ 4/binAnchor p₁`, as in `exists_frozenDoubleFormalSum_bound`): the difference is at most
`2 Ci G (1/2)^{N₁}`, and `N₁ ≥ (3/4) propOuter binAnchor p − 1` gives
`Kd := 4 Ci G`, `cd := (3/4) propOuter log 2`.
Source: `06-additive.tex:1023–1057,1279–1384,1436–1450`. -/
theorem frozenDoubleFormalSum_sub_outer_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (hcap : (X.formal_bound word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8) :
    ∃ Kd cd : ℝ, 0 ≤ Kd ∧ 0 < cd ∧
      ∀ (p p₁ p' : ℤ), p ≤ p₁ → ∀ (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (zQ zq : ℂ),
        ‖ζ‖ ≤ X.radius → w ∈ X.room →
        ‖zQ‖ ≤ 4 / binAnchor p₁ → ‖zq‖ ≤ 4 / binAnchor p' →
        ‖∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
              ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
                chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s -
            ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p₁),
              ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
                chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s‖ ≤
          Kd * Real.exp (-(cd * binAnchor p)) := by
  classical
  obtain ⟨Ci, hCi, hinner⟩ := exists_frozenInnerFormalSum_bound X word sign n' π hπ
  have hspec := (X.formal_bound word sign n' π).choose_spec
  set G₀ := (X.formal_bound word sign n' π).choose with hG₀def
  have hG₀pos : 0 < G₀ := hspec.1
  have hCipos : 0 < Ci := lt_of_lt_of_le one_pos hCi
  have hCiC : (Ci : ℂ) ≠ 0 := by exact_mod_cast hCipos.ne'
  have hPpos : 0 < propOuter X G word sign n' := propOuter_pos X G word sign n'
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * Ci * G₀, (3 / 4) * propOuter X G word sign n' * Real.log 2,
    mul_nonneg (mul_nonneg (by norm_num) hCipos.le) hG₀pos.le,
    mul_pos (mul_pos (by norm_num) hPpos) hl2, ?_⟩
  intro p p₁ p' hpp₁ ζ w zQ zq hζ hw hzQ hzq
  have hA₁ : 0 < binAnchor p₁ := binAnchor_pos p₁
  have hPA : 0 ≤ (3 / 4) * propOuter X G word sign n' := (mul_pos (by norm_num) hPpos).le
  have hAmono : binAnchor p ≤ binAnchor p₁ := by
    unfold binAnchor
    apply Real.exp_le_exp.mpr
    have hcast : (p : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hpp₁
    linarith
  have hN12 : binOrderOuter X G word sign n' p ≤ binOrderOuter X G word sign n' p₁ := by
    unfold binOrderOuter
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left hAmono hPA)
  have hJ1 : (3 / 4) * propOuter X G word sign n' * binAnchor p - 1 ≤
      (binOrderOuter X G word sign n' p : ℝ) := by
    unfold binOrderOuter
    exact (Nat.sub_one_lt_floor _).le
  have hJ2 : (binOrderOuter X G word sign n' p₁ : ℝ) ≤
      (3 / 4) * propOuter X G word sign n' * binAnchor p₁ := by
    unfold binOrderOuter
    exact Nat.floor_le (mul_nonneg hPA hA₁.le)
  have hsmall : G₀ * (binOrderOuter X G word sign n' p₁ : ℝ) * ‖zQ‖ ≤ 1 / 2 := by
    have hAz : binAnchor p₁ * ‖zQ‖ ≤ 4 := by
      calc binAnchor p₁ * ‖zQ‖ ≤ binAnchor p₁ * (4 / binAnchor p₁) :=
            mul_le_mul_of_nonneg_left hzQ hA₁.le
        _ = 4 := by field_simp [hA₁.ne']
    calc G₀ * (binOrderOuter X G word sign n' p₁ : ℝ) * ‖zQ‖
        ≤ G₀ * ((3 / 4) * propOuter X G word sign n' * binAnchor p₁) * ‖zQ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ2 hG₀pos.le) (norm_nonneg zQ)
      _ = (3 / 4) * (G₀ * propOuter X G word sign n') * (binAnchor p₁ * ‖zQ‖) := by ring
      _ ≤ (3 / 4) * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcap (by norm_num)) hAz
            (mul_nonneg hA₁.le (norm_nonneg zQ)) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨coeff, hcoeff_def⟩ : ∃ f : ℕ → ℂ, ∀ r : ℕ, f r =
      (∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s) / (Ci : ℂ) :=
    ⟨fun r => (∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s) / (Ci : ℂ),
      fun r => rfl⟩
  have hcoeff : ∀ r : ℕ, r < binOrderOuter X G word sign n' p₁ →
      ‖coeff r‖ ≤ G₀ ^ (r + 1) * (r.factorial : ℝ) := by
    intro r _hr
    rw [hcoeff_def r, norm_div, Complex.norm_of_nonneg hCipos.le, div_le_iff₀ hCipos]
    have hb := hinner r p' ζ w zq hζ hw hzq
    exact hb.trans_eq (by ring)
  have htail := outerGevreyTail_le (J₁ := binOrderOuter X G word sign n' p)
    (J₂ := binOrderOuter X G word sign n' p₁) hG₀pos.le zQ hsmall coeff hcoeff
  have hterm : ∀ r : ℕ,
      ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s =
      (Ci : ℂ) * (coeff r * zQ ^ r) := by
    intro r
    have hsum : ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s =
        (∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s) * zQ ^ r := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsum, hcoeff_def r]
    field_simp
  have hgen : ∀ (T : ℕ → ℂ) (a b : ℕ), a ≤ b →
      ∑ r ∈ Finset.range a, T r - ∑ r ∈ Finset.range b, T r = -∑ r ∈ Finset.Ico a b, T r := by
    intro T a b hab
    rw [← Finset.sum_range_add_sum_Ico T hab]
    ring
  rw [hgen _ _ _ hN12]
  simp only [hterm]
  rw [← Finset.mul_sum, norm_neg, norm_mul, Complex.norm_of_nonneg hCipos.le]
  have hx : -(((3 / 4) * propOuter X G word sign n' * Real.log 2) * binAnchor p) =
      -(((3 / 4) * propOuter X G word sign n' * binAnchor p) * Real.log 2) := by ring
  rw [hx]
  have hhalf := half_pow_le_two_mul_exp_neg ((3 / 4) * propOuter X G word sign n' * binAnchor p)
    (binOrderOuter X G word sign n' p) hJ1
  calc Ci * ‖∑ r ∈ Finset.Ico (binOrderOuter X G word sign n' p) (binOrderOuter X G word sign n' p₁),
        coeff r * zQ ^ r‖
      ≤ Ci * (2 * G₀ * (1 / 2 : ℝ) ^ binOrderOuter X G word sign n' p) :=
        mul_le_mul_of_nonneg_left htail hCipos.le
    _ ≤ Ci * (2 * G₀ * (2 * Real.exp (-(((3 / 4) * propOuter X G word sign n' * binAnchor p) *
          Real.log 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num) hG₀pos.le)) hCipos.le
    _ = 4 * Ci * G₀ * Real.exp (-(((3 / 4) * propOuter X G word sign n' * binAnchor p) *
          Real.log 2)) := by ring

end Hilbert16.AdditiveA
