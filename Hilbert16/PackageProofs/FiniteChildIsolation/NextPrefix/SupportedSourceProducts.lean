import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SourceProducts
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SourceRoomRestriction
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ThresholdTransport
/-!
# Supported half-precision products with the original source data

Raising readiness, multiplying and restricting to the original band room
preserves the mechanism and cost comparison. The prefactor changes only by
the exponential of the fixed logarithmic offset.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem exists_supported_half_source_product {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H₀ H : RateThreshold m} (s : PacketSource E sign j H₀)
    (hReady : ∀ u, H.Ready T.path u → H₀.Ready T.path u)
    (f : ℂ → ℂ) (p₀ K₀ C₂ : ℝ) (hp₀ : 0 < p₀)
    (hprec : p₀ ≤ s.precision) (hK : s.prefactor ≤ K₀) (hlower : p₀ ≤ s.costLower)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re →
      s.value z ≠ 0 → logPlusNorm (f z) ≤ (p₀ / 2) * s.cost z + C₂) :
    ∃ s' : PacketSource E sign j H,
      s'.mechanism = s.mechanism ∧
      s'.value = (fun z => if z ∈ (T.geometry.room sign j).domain then
        f z * s.value z else 0) ∧
      s'.cost = s.cost ∧ s'.costLower = s.costLower ∧
      s'.precision = (1 / 2 : ℝ) * s.precision ∧
      s'.prefactor = s.prefactor * Real.exp C₂ ∧
      Function.support s'.value ⊆ (T.geometry.room sign j).domain ∧
      p₀ / 2 ≤ s'.precision ∧ s'.prefactor ≤ K₀ * Real.exp C₂ ∧
      p₀ / 2 ≤ s'.costLower := by
  classical
  let raised := packetSourceRaiseThreshold s hReady
  have hbound : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re →
      raised.value z ≠ 0 → logPlusNorm (f z) ≤
        (1 - (1 / 2 : ℝ)) * raised.precision * raised.cost z + C₂ := by
    intro z hz hr hn
    have hcost := (s.cost_positive z hz (hReady z.re hr) hn).le
    calc
      _ ≤ (p₀ / 2) * s.cost z + C₂ := hf z hz hr hn
      _ ≤ (s.precision / 2) * s.cost z + C₂ :=
        add_le_add_left (mul_le_mul_of_nonneg_right (by linarith [hprec]) hcost) C₂
      _ = _ := by dsimp [raised, packetSourceRaiseThreshold]; ring
  obtain ⟨product, hmech, hvalue, hcost, hlower', hprecision, hprefactor⟩ :=
    packetSource_retainedProduct raised f (1 / 2) (by norm_num) (by norm_num) C₂ hbound
  refine ⟨packetSource_restrictToRoom product, hmech, ?_, hcost, hlower',
    hprecision, hprefactor, packetSource_restrictToRoom_support product, ?_, ?_, ?_⟩
  · funext z
    change (if z ∈ (T.geometry.room sign j).domain then product.value z else 0) = _
    rw [hvalue]
    rfl
  · change p₀ / 2 ≤ product.precision
    rw [hprecision]
    change p₀ / 2 ≤ (1 / 2 : ℝ) * s.precision
    linarith
  · change product.prefactor ≤ K₀ * Real.exp C₂
    rw [hprefactor]
    exact mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
  · change p₀ / 2 ≤ product.costLower
    rw [hlower']
    change p₀ / 2 ≤ s.costLower
    linarith

/-- The same product after zero extension of the source outside a given set: the multiplier
bound is needed only where the source is kept. Source: 03-separation.tex:174–205,379–411;
04-calculus.tex:101–127. -/
theorem exists_supported_half_source_product_on {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H₀ H : RateThreshold m} (s : PacketSource E sign j H₀)
    (hReady : ∀ u, H.Ready T.path u → H₀.Ready T.path u) (D : Set ℂ)
    (f : ℂ → ℂ) (p₀ K₀ C₂ : ℝ) (hp₀ : 0 < p₀)
    (hprec : p₀ ≤ s.precision) (hK : s.prefactor ≤ K₀) (hlower : p₀ ≤ s.costLower)
    (hf : ∀ z ∈ D, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
      s.value z ≠ 0 → logPlusNorm (f z) ≤ (p₀ / 2) * s.cost z + C₂) :
    ∃ s' : PacketSource E sign j H,
      s'.mechanism = s.mechanism ∧
      (∀ z ∈ D, z ∈ (T.geometry.room sign j).domain → s'.value z = f z * s.value z) ∧
      Function.support s'.value ⊆ (T.geometry.room sign j).domain ∧
      p₀ / 2 ≤ s'.precision ∧ s'.prefactor ≤ K₀ * Real.exp C₂ ∧
      p₀ / 2 ≤ s'.costLower := by
  classical
  obtain ⟨s', hmech, hvalue, -, -, -, -, hsupp, hprec', hpref', hlow'⟩ :=
    exists_supported_half_source_product (packetSource_restrictTo D s) hReady f p₀ K₀ C₂ hp₀
      hprec hK hlower (fun z hz hr hn => by
        by_cases hD : z ∈ D
        · rw [packetSource_restrictTo_value_of_mem s hD] at hn
          exact hf z hD hz hr hn
        · exact absurd (packetSource_restrictTo_value_of_not_mem s hD) hn)
  refine ⟨s', hmech, fun z hD hz => ?_, hsupp, hprec', hpref', hlow'⟩
  rw [hvalue]
  simp only [hz, if_true, packetSource_restrictTo_value_of_mem s hD]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
