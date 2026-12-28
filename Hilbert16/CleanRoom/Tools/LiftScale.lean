import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleAboveWidth
import Hilbert16.CleanRoom.WidthScale
/-! # The scale of the lift against the width of a composed member

The hit scale of the lift is visible against the inherited floor along the
clock of the fixed prefix and the lift, and the width of the realization has a
logarithm comparable with the floor along the clock of the composed block. When
the composed member reads the floor along its clock at the clock of the prefix
and the lift after that of the smaller member, a fixed power of the width at
the hits of the composed member lies below the scale of the lift at the
corresponding hits.
Source: `05-elimination.tex:48–58,233–241,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A power of a unit width with a logarithm comparable with that of a unit floor
lies below a power of the floor. -/
theorem pow_le_of_log_comparison {r d c : ℝ} {M N : ℕ} (hr : 0 < r ∧ r ≤ 1) (hd : 0 < d ∧ d ≤ 1)
    (hc : 0 < c) (hlog : c * |Real.log d| ≤ |Real.log r|) (hN : (M : ℝ) / c ≤ N) : r ^ N ≤ d ^ M := by
  have lr : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
  have ld : Real.log d ≤ 0 := Real.log_nonpos hd.1.le hd.2
  rw [abs_of_nonpos lr, abs_of_nonpos ld] at hlog
  have hM : (M : ℝ) ≤ N * c := by
    have := (div_le_iff₀ hc).mp hN
    linarith
  have h1 : (N : ℝ) * (c * -Real.log d) ≤ (N : ℝ) * -Real.log r :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)
  have h2 : (M : ℝ) * -Real.log d ≤ (N * c) * -Real.log d :=
    mul_le_mul_of_nonneg_right hM (by linarith)
  have key : (N : ℝ) * Real.log r ≤ (M : ℝ) * Real.log d := by nlinarith [h1, h2]
  rw [← Real.log_le_log_iff (pow_pos hr.1 N) (pow_pos hd.1 M), Real.log_pow, Real.log_pow]
  exact key

/-- A fixed power of the width at the hits of any member lies below a positive
scale visible against the floor, when the width is comparable with the floor
along a clock which reads the floor where the scale is visible. The power is
fixed by the comparison and the visibility alone, before the member. -/
theorem Segment.lift_scale_uniform {X J₁ : Endpoint source} {w : StageWidth J₁} (reg : w.Regular J₁)
    {δ : NumericalWidth} {y : ℕ → ℕ} (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point) (δ.value ∘ y))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {ρV : ℕ → ℝ} (vis : Visible (alongFloor δ τ hτ) ρV)
    (pos : ∀ b, 0 < ρV b) :
    ∃ s : ℕ, ∀ {Z : Endpoint source} (Q : Segment X J₁ Z) {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
      (∀ᶠ a in atTop, y (J₁.indexAt Z Q.earlier a) = τ (σ a)) →
      ∀ᶠ a in atTop, 0 < Q.hitScale (w.current J₁ ∘ J₁.anchors.point) a ∧
        1 * Q.hitScale (w.current J₁ ∘ J₁.anchors.point) a ^ s ≤ ρV (σ a) := by
  obtain ⟨c, K, hc, _, ev⟩ := comp
  obtain ⟨M, _, visM⟩ := vis
  obtain ⟨N, hN⟩ := exists_nat_ge ((M : ℝ) / c)
  refine ⟨N, ?_⟩
  intro Z Q σ tendσ clock
  have hs : Tendsto (J₁.indexAt Z Q.earlier) atTop atTop :=
    (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have lim : Tendsto (Q.hitScale (w.current J₁ ∘ J₁.anchors.point)) atTop (𝓝 0) := reg.vanishes.2.comp hs
  filter_upwards [hs.eventually ev, clock, tendσ.eventually visM, hs.eventually reg.vanishes.1,
    lim.eventually (ge_mem_nhds zero_lt_one)] with a ha hy hv hpos hle
  refine ⟨hpos, ?_⟩
  rw [one_mul]
  have hlog : c * |Real.log (δ.value (τ (σ a)))| ≤
      |Real.log (Q.hitScale (w.current J₁ ∘ J₁.anchors.point) a)| := by
    have h := ha.1
    simp only [Function.comp_apply] at h
    rw [hy] at h
    exact h
  have key := pow_le_of_log_comparison ⟨hpos, hle⟩ ⟨δ.positive _, δ.small _⟩ hc hlog hN
  calc Q.hitScale (w.current J₁ ∘ J₁.anchors.point) a ^ N ≤ δ.value (τ (σ a)) ^ M := key
    _ ≤ |ρV (σ a)| := hv
    _ = ρV (σ a) := abs_of_pos (pos _)

#print axioms pow_le_of_log_comparison
#print axioms Segment.lift_scale_uniform

end Hilbert16.CleanRoom
