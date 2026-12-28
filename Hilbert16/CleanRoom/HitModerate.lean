import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitLogRatio
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.Root
/-! # Transporting the two power bounds at a selected hit

The ratio of the two evaluations is eventually between one half
and two. One additional power of the reference width pays for
both constants at once.
Source: `05-elimination.tex:120–131,156–173,283–306,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m : ℕ} {u v : ℕ → Space m} {γ : Space m} {s : ℕ → ℕ} {w : ℕ → ℝ}

theorem Factors.moderate.of_ratio (h : moderate γ u w)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    (ht : Tendsto s atTop atTop)
    (ratio : Tendsto (fun i => Real.exp (-(∑ j, γ j * u (s i) j)) /
      Real.exp (-(∑ j, γ j * v i j))) atTop (𝓝 1)) :
    moderate γ v (w ∘ s) := by
  obtain ⟨N, both⟩ := h
  refine ⟨N + 1, ?_⟩
  have inv := ratio.inv₀ one_ne_zero
  rw [inv_one] at inv
  filter_upwards [ht.eventually both, ht.eventually pos,
    ht.eventually (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
    ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    inv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with i hi hp hs hr hr'
  let a := Real.exp (-(∑ j, γ j * u (s i) j))
  let b := Real.exp (-(∑ j, γ j * v i j))
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  change w (s i) ^ N ≤ a ∧ w (s i) ^ N ≤ a⁻¹ at hi
  change a / b < 2 at hr
  change (a / b)⁻¹ < 2 at hr'
  have first : a < 2 * b := (div_lt_iff₀ hb).mp hr
  have second : a⁻¹ < 2 * b⁻¹ := by
    apply (div_lt_iff₀ (inv_pos.mpr hb)).mp
    rwa [inv_div_inv, ← inv_div]
  change w (s i) ^ (N + 1) ≤ b ∧ w (s i) ^ (N + 1) ≤ b⁻¹
  rw [pow_succ]
  have pay := mul_le_mul_of_nonneg_left hs.le (pow_nonneg hp.le N)
  constructor <;> linarith

variable {T : Type} {k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}

theorem Endpoint.Earlier.moderate_near (h : I.Earlier E)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {a : Space I.m} (moderate : Factors.moderate a
      (fun t => I.field.scale (I.inputAt E h (E.anchors.point t))) w)
    (ht : Tendsto s atTop atTop)
    {x : ℕ → Space (I.n + I.k)} {c : ℝ} (hc : 0 < c)
    (close : ∀ᶠ i in atTop, x i ∈ h.ordinaryBall w c (s i)) :
    Factors.moderate a (fun i => I.field.scale (x i)) (w ∘ s) :=
  moderate.of_ratio lim pos ht (h.monomial_ratio jets lim pos moderate ht hc close)

#print axioms Factors.moderate.of_ratio
#print axioms Endpoint.Earlier.moderate_near

end Hilbert16.CleanRoom
