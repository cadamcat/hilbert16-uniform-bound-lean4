import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Enlarging finite label-growth constants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Increasing the growth constant keeps every raw and background estimate
at its original numerical threshold. Positivity of the retained real scales
and nonnegativity of entering exceptional costs pay the comparison.
Source: 03-separation.tex:93–105; 04-calculus.tex:288–310. -/
theorem labelGrowthAt_mono_constant {L : PacketRequest m n k b} {H : RateThreshold m}
    {K K' : ℝ} (h : PacketLabelGrowthAt A E L H K) (hK : K ≤ K') :
    PacketLabelGrowthAt A E L H K' := by
  have hscale (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
    ((A.test i).geometry.scale_re_positive le_rfl hz).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i sign j α word hw z hz
    exact (h.raw_growth i sign j α word hw z hz).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz.1.1.1))
        (mul_le_mul_of_nonneg_right hK ((A.test i).path.enteringExceptional_nonnegative j)))
  · intro i sign j α word hw z hz hdem
    exact (h.side_growth i sign j α word hw z hz hdem).trans
      (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz.1.1))
  · intro i sign j α l hl word hw z hz hr hdem
    exact (h.background_raw_growth i sign j α l hl word hw z hz hr hdem).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz.1))
        (mul_le_mul_of_nonneg_right hK ((A.test i).path.enteringExceptional_nonnegative j)))
  · intro i sign j α l hl word hw z hz hr hdem
    exact (h.background_raw_side i sign j α l hl word hw z hz hr hdem).trans
      (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz.1))

/-- Enlarging the constant keeps the same threshold and its allowed
comparison expressions, on the same family and full evaluations. -/
theorem labelGrowth_mono_constant {L : PacketRequest m n k b} {K K' : ℝ}
    (h : PacketLabelGrowth A E L K) (hK : K ≤ K') : PacketLabelGrowth A E L K' := by
  obtain ⟨H, hH, h⟩ := h
  exact ⟨H, hH, labelGrowthAt_mono_constant h hK⟩

/-- A positive common bound for two request-level growth functions. Its value
is chosen with the finite request, before a controlled family is selected.
Source: 03-separation.tex:93–105; 04-calculus.tex:288–310. -/
def jointGrowthBound (K₀ K₁ : PacketRequest m n k b → ℝ)
    (L : PacketRequest m n k b) : ℝ := max 1 (max (K₀ L) (K₁ L))

theorem jointGrowthBound_positive (K₀ K₁ : PacketRequest m n k b → ℝ)
    (L : PacketRequest m n k b) : 0 < jointGrowthBound K₀ K₁ L :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem jointGrowthBound_left (K₀ K₁ : PacketRequest m n k b → ℝ)
    (L : PacketRequest m n k b) : K₀ L ≤ jointGrowthBound K₀ K₁ L :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem jointGrowthBound_right (K₀ K₁ : PacketRequest m n k b → ℝ)
    (L : PacketRequest m n k b) : K₁ L ≤ jointGrowthBound K₀ K₁ L :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Shape-invariant growth functions have a shape-invariant common bound;
raising side weights does not change it. -/
theorem jointGrowthBound_sameShape (K₀ K₁ : PacketRequest m n k b → ℝ)
    (h₀ : ∀ L L', L.SameGrowthShape L' → K₀ L = K₀ L')
    (h₁ : ∀ L L', L.SameGrowthShape L' → K₁ L = K₁ L')
    (L L' : PacketRequest m n k b) (hL : L.SameGrowthShape L') :
    jointGrowthBound K₀ K₁ L = jointGrowthBound K₀ K₁ L' := by
  unfold jointGrowthBound
  rw [h₀ L L' hL, h₁ L L' hL]

/-- The actual planned response of the original datum keeps its growth at the
common bound with any second request-level growth function. The response,
its full evaluation, its cuts and its numerical threshold are unchanged.
Source: 03-separation.tex:93–105; 04-calculus.tex:288–310. -/
theorem planned_response_jointGrowth (D : PacketData C)
    (K₁ : PacketRequest m n k b → ℝ) (Q : PacketRequest m n k b)
    (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι)
    (covers : A.Covers (D.plan Q).comparisons) (rooms : D.familyRooms Q ι A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (L : PacketRequest m n k b) (hL : L.GrowthExtension Q) :
    PacketLabelGrowth (D.planned_response Q ι A covers rooms seed).family
      (D.planned_response Q ι A covers rooms seed).evaluation L
      (jointGrowthBound D.uniform_forward_anchors.growthBound K₁ L) :=
  labelGrowth_mono_constant (D.planned_growth Q ι A covers rooms seed L hL)
    (jointGrowthBound_left _ _ L)

end Hilbert16.InversePackets.DatumEstimates
