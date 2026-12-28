import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCollarPhases
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BarrierBounds
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinRatios
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.SourceEscape
/-! # Selected-join sources against the proxy barrier, by a number

The comparison of a selected-join source with the proxy barrier on a join collar (`proxy_barrier_le_on_collar`,
`join_source_ratio_core`) with the factor six of `later_cos_le_from_lower_collar_absolute` in place of `2 + 2 C`, `C`
the constant of the member's geometry: the barrier is at most `6 e^{f_p + 1} (ε + Λ_t - Λ_p)/Λ_t` up to the absolute
errors, and the scalar conditions of the core comparison read no constant of the geometry.
Source: `03-separation.tex:617–630`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On an inner collar the proxy barrier is at most the outer scale times six times the collar cosine bound, up to the
adjacent-determination difference and the absolute proxy errors. Source: `03-separation.tex:617–630`. -/
theorem proxy_barrier_le_on_collar_absolute (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
    {t : Fin m} (htp : t < p) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hcollar : z ∈ ((A.test i).geometry.room sign t).collar)
    (herr : (A.test i).geometry.error.value z.re ≤ 1 / 2)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re) :
    B.x i z ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
        (6 *
          (((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re -
            (A.test i).path.rate p z.re)) / (A.test i).path.rate t z.re)) +
      ‖((A.test i).geometry.determination sign ⟨t.val + 1, by omega⟩).scale p z -
        ((A.test i).geometry.determination sign t).scale p z‖ +
      (1 + |B.sideWeight| * (m : ℝ)) * B.error.value z.re := by
  have hfull : z ∈ B.domain i := ⟨sign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hx := proxy_barrier_le_pos_part B hfull (by linarith) herrB hfp
  -- the proxy scale is close to the actual interpolated rate
  have happrox := B.scale_approximation i p z le_rfl hfull
  rw [B.rate_on i sign p le_rfl hz] at happrox
  have hSp : (B.scale i p z).re ≤ ((G.packet i sign).rate p z).re + B.error.value z.re := by
    have h := (Complex.abs_re_le_norm _).trans happrox
    rw [Complex.sub_re] at h
    linarith [(abs_le.mp h).2]
  obtain ⟨θ, hθ, hθeq⟩ := ((G.packet i sign).joinRule t htp).real_range z hcollar
  have hrate := (G.packet i sign).rate_interpolation t htp p z le_rfl hcollar hzo
  rw [← hθeq] at hrate
  have hinterp := interpolation_re_abs_le
    (((A.test i).geometry.determination sign t).scale p z)
    (((A.test i).geometry.determination sign ⟨t.val + 1, by omega⟩).scale p z) hθ
  rw [← hrate] at hinterp
  -- the preceding-collar scale
  have hpos := scale_re_pos_on_band (A.test i).geometry (sign := sign) htp.le hcollar.1
  have hz_eq : atHeight sign z.re (signedHeight sign z) = z := atHeight_signedHeight sign z
  have hlow : ((A.test i).geometry.room sign t).good z.re -
      ((A.test i).geometry.room sign t).collarWidth z.re ≤ signedHeight sign z := by
    have := (abs_lt.mp hcollar.2).1; linarith
  have hcos := later_cos_le_from_lower_collar_absolute (A.test i).geometry (sign := sign) htp
    (by rw [hz_eq]; exact hcollar.1) hlow herr
  rw [hz_eq] at hcos
  have hreal := abs_le.mp ((A.test i).geometry.angular_real sign t p z htp.le hcollar.1)
  have hZre : (((A.test i).geometry.determination sign t).scale p z).re ≤
      Real.exp ((A.test i).path.referenceLog p z.re + 1) *
        (6 *
          (((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re -
            (A.test i).path.rate p z.re)) / (A.test i).path.rate t z.re)) := by
    have hre : (((A.test i).geometry.determination sign t).scale p z).re =
        Real.exp (((A.test i).geometry.determination sign t).logarithm p z).re *
          Real.cos (((A.test i).geometry.determination sign t).logarithm p z).im := by
      rw [BandDetermination.scale, Complex.exp_re]
    have hcospos : 0 < Real.cos (((A.test i).geometry.determination sign t).logarithm p z).im := by
      rw [hre] at hpos
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
    have hexp : Real.exp (((A.test i).geometry.determination sign t).logarithm p z).re ≤
        Real.exp ((A.test i).path.referenceLog p z.re + 1) :=
      Real.exp_le_exp.mpr (by linarith [(A.test i).geometry.error.nonnegative z.re])
    rw [hre]
    exact mul_le_mul hexp hcos hcospos.le (Real.exp_pos _).le
  have heB0 := B.error.nonnegative z.re
  have hWm : 0 ≤ |B.sideWeight| * (m : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hmax : max (B.scale i p z).re 0 ≤ (((A.test i).geometry.determination sign t).scale p z).re +
      ‖((A.test i).geometry.determination sign ⟨t.val + 1, by omega⟩).scale p z -
        ((A.test i).geometry.determination sign t).scale p z‖ + B.error.value z.re := by
    apply max_le
    · rw [abs_of_pos hpos] at hinterp
      linarith [le_abs_self ((G.packet i sign).rate p z).re]
    · positivity
  linarith

/-- The core comparison for a selected-join source with the factor six in place of `2 + 2 C`: any factor satisfying
the two scalar conditions at the source point multiplies the barrier below the join cost.
Source: `03-separation.tex:617–630`. -/
theorem join_source_ratio_core_absolute (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
    {q : Fin (G.packet i sign).sourceCount} {t : Fin m}
    (ht : t < (G.packet i sign).sourceBand q)
    (hmech : ((G.packet i sign).source q).mechanism = .join t ht) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnz : ((G.packet i sign).source q).value z ≠ 0)
    (herr : (A.test i).geometry.error.value z.re ≤ 1 / 2)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re)
    (htp : t < p)
    (hΔ : ‖((A.test i).geometry.determination sign
        ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
      ((A.test i).geometry.determination sign t).scale p z‖ ≤ 1)
    {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (h₁ : Φ * (Real.exp 1 * 6 *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re -
          (A.test i).path.rate p z.re))) ≤
      G.sourcePrecision / 2 * Real.exp ((A.test i).path.referenceLog t z.re -
        (A.test i).path.referenceLog p z.re))
    (h₂ : Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
      G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re) :
    Φ * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  have hfull : z ∈ B.domain i := ⟨sign, hz⟩
  have hcollar : z ∈ ((A.test i).geometry.room sign t).collar := by
    have hsupp := ((G.packet i sign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
  have hband := (G.packet i sign).source_in_band q hnz
  have hx := proxy_barrier_le_on_collar_absolute B htp hz hcollar herr herrB hfp
  have hstart : ((A.test i).geometry.room sign t).start < z.re := hcollar.1.1
  have hΛt : 0 < (A.test i).path.rate t z.re :=
    (A.test i).geometry.rates_positive sign t z.re hstart
  set Λt := (A.test i).path.rate t z.re with hΛtdef
  set J := (A.test i).path.joinCost t z.re with hJdef
  have hJ : J = Real.exp ((A.test i).path.referenceLog t z.re) / Λt := rfl
  have heB0 := B.error.nonnegative z.re
  have hWm : 0 ≤ |B.sideWeight| * (m : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  set T := (A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re -
    (A.test i).path.rate p z.re) with hT
  set Kc : ℝ := 6 with hKc
  -- the barrier bound in two parts
  have hxle : B.x i z ≤ Real.exp ((A.test i).path.referenceLog p z.re) *
      (Real.exp 1 * Kc * T) / Λt + (2 + |B.sideWeight| * (m : ℝ)) := by
    have h1 : Real.exp ((A.test i).path.referenceLog p z.re + 1) * (Kc * (T / Λt)) =
        Real.exp ((A.test i).path.referenceLog p z.re) * (Real.exp 1 * Kc * T) / Λt := by
      rw [Real.exp_add]; field_simp
    have h2 : (1 + |B.sideWeight| * (m : ℝ)) * B.error.value z.re ≤ 1 + |B.sideWeight| * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left herrB (by linarith : (0:ℝ) ≤ 1 + |B.sideWeight| * (m : ℝ))
      linarith
    linarith
  -- the first part against half the join cost
  have hpart1 : Φ * (Real.exp ((A.test i).path.referenceLog p z.re) * (Real.exp 1 * Kc * T) / Λt) ≤
      G.sourcePrecision / 2 * J := by
    have hsplit : Real.exp ((A.test i).path.referenceLog t z.re) =
        Real.exp ((A.test i).path.referenceLog t z.re - (A.test i).path.referenceLog p z.re) *
          Real.exp ((A.test i).path.referenceLog p z.re) := by
      rw [← Real.exp_add]; congr 1; ring
    have h := mul_le_mul_of_nonneg_right h₁ (div_nonneg (Real.exp_pos ((A.test i).path.referenceLog p z.re)).le hΛt.le)
    calc Φ * (Real.exp ((A.test i).path.referenceLog p z.re) * (Real.exp 1 * Kc * T) / Λt) =
        Φ * (Real.exp 1 * Kc * T) * (Real.exp ((A.test i).path.referenceLog p z.re) / Λt) := by ring
      _ ≤ G.sourcePrecision / 2 * Real.exp ((A.test i).path.referenceLog t z.re -
          (A.test i).path.referenceLog p z.re) *
            (Real.exp ((A.test i).path.referenceLog p z.re) / Λt) := h
      _ = G.sourcePrecision / 2 * J := by rw [hJ, hsplit]; ring
  -- the join cost
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    ((B.far).packet_ready i z.re (B.ready i z hfull)) hnz
  rw [hmech] at hcost
  change ((G.packet i sign).source q).costLower * J ≤ ((G.packet i sign).source q).cost z at hcost
  have hJpos : 0 < J := div_pos (Real.exp_pos _) hΛt
  have hcostσ : G.sourcePrecision * J ≤ ((G.packet i sign).source q).cost z :=
    (mul_le_mul_of_nonneg_right (G.source_cost i sign q) hJpos.le).trans hcost
  have hΦx := mul_le_mul_of_nonneg_left hxle hΦ
  linarith

#print axioms proxy_barrier_le_on_collar_absolute
#print axioms join_source_ratio_core_absolute

end Hilbert16.CleanRoom
