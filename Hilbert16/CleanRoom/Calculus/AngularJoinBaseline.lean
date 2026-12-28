import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteJoinRatios
/-! # The numerical join baseline

The two collar comparisons control the barrier by the join baseline.
Source: 03-separation.tex:617–630.
-/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}


set_option maxHeartbeats 6000000 in
/-- At a join source the two collar comparisons control the barrier
by the join baseline. The scalar multiplying the baseline is arbitrary.
Source: `03-separation.tex:617–630`. -/
theorem join_baseline_ratio_core_absolute (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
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
    {Φ σ : ℝ} (hΦ : 0 ≤ Φ)
    (h₁ : Φ * (Real.exp 1 * 6 *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re -
          (A.test i).path.rate p z.re))) ≤
      σ / 2 * Real.exp ((A.test i).path.referenceLog t z.re -
        (A.test i).path.referenceLog p z.re))
    (h₂ : Φ * (2 + |B.sideWeight| * (m : ℝ)) ≤
      σ / 2 * (A.test i).path.joinCost t z.re) :
    Φ * B.x i z ≤ σ * (A.test i).path.joinCost t z.re := by
  have hcollar : z ∈ ((A.test i).geometry.room sign t).collar := by
    have hsupp := ((G.packet i sign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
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
      σ / 2 * J := by
    have hsplit : Real.exp ((A.test i).path.referenceLog t z.re) =
        Real.exp ((A.test i).path.referenceLog t z.re - (A.test i).path.referenceLog p z.re) *
          Real.exp ((A.test i).path.referenceLog p z.re) := by
      rw [← Real.exp_add]; congr 1; ring
    have h := mul_le_mul_of_nonneg_right h₁ (div_nonneg (Real.exp_pos ((A.test i).path.referenceLog p z.re)).le hΛt.le)
    calc Φ * (Real.exp ((A.test i).path.referenceLog p z.re) * (Real.exp 1 * Kc * T) / Λt) =
        Φ * (Real.exp 1 * Kc * T) * (Real.exp ((A.test i).path.referenceLog p z.re) / Λt) := by ring
      _ ≤ σ / 2 * Real.exp ((A.test i).path.referenceLog t z.re -
          (A.test i).path.referenceLog p z.re) *
            (Real.exp ((A.test i).path.referenceLog p z.re) / Λt) := h
      _ = σ / 2 * J := by rw [hJ, hsplit]; ring
  have hΦx := mul_le_mul_of_nonneg_left hxle hΦ
  linarith


#print axioms join_baseline_ratio_core_absolute

end Hilbert16.CleanRoom
