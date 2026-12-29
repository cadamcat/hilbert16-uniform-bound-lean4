import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionRaw
/-! # The finite ordinary value of a terminal prefix

At the last cut the inverse-clock truncation is retired. All small
arguments at the Taylor point are zero and only finitely many inverse
clock degrees contribute. The prefix sum is the ordinary leaf value.
Source: `04-calculus.tex:245–277,1107–1124`, `07-regular.tex:478–509`. -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators
open private layerInverseIndex_spec from Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly
open private stableInverseIndex_spec from
  Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly
open private layer_extract_last_of_ordinary from
  Hilbert16.OneRateLayers.Pending.LaterTransitionRaw
open private stable_extract_last_of_ordinary from
  Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionRaw

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {E : FlagChartExtension D}

private theorem terminal_pointAt (P : FlagPresentation E) (x : ComplexSpace (n + k)) :
    P.pointAt m x = (0, complexOrdinaryPart x) := by
  classical
  have early (t : Fin P.count) : P.Early m t := flagFirstIndex_lt_of_pos (P.exponent_positive t)
  unfold FlagPresentation.pointAt
  exact Prod.ext (funext fun t => ite_eq_left (early t)) rfl

/-- The terminal layer prefix is the selected ordinary leaf value. -/
theorem layerPrefixValue_last_eq_leafValue {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R}
    {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) (x : ComplexSpace (n + k))
    (inside : x ∈ layerPrefixDomain X C word (layerChartData A) m) :
    layerPrefixValue X C word (layerChartData A) m le_rfl ν x =
      layerLeafValue X C word A ν (complexOrdinaryPart x) := by
  let w := complexOrdinaryPart x
  let κ := layerCharge A ν
  let P (d : ℕ) := layerPresentation X C word (layerChartData A) κ d
  let degree (d : ℕ) := (P d).extract m le_rfl ν (Fin.append w 0)
  have room : ((0 : Fin (m + 3) → ℂ), w) ∈ layerRoom (B := B) (layerChartData A) := by
    have point := terminal_pointAt (layerPresentation X C word (layerChartData A) 0 0) x
    exact point ▸ inside.1.2
  obtain ⟨Dmax, onDegree⟩ := layerLeafExtract_degree_zero X C word A ν
  have finite : Function.HasFiniteSupport degree := by
    apply (Set.finite_Iic Dmax).subset
    intro d active
    change degree d ≠ 0 at active
    change d ≤ Dmax
    by_contra! h
    exact active (onDegree d h w
      (analyticOnNhd_layerValue X C word (layerChartData A) κ d (0, w) room))
  obtain ⟨i, _, _, inverse⟩ := layerInverseIndex_spec A
  have retired : ¬ m ≤ layerInverseIndex A := by rw [inverse]; exact not_le.mpr i.isLt
  have ordinary : complexOrdinaryPart x = complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) := by
    funext j
    simp only [w, complexOrdinaryPart, Fin.append_left]
  calc
    layerPrefixValue X C word (layerChartData A) m le_rfl ν x = ∑' d, degree d := by
      apply tsum_congr
      intro d
      change layerBandWeight X C word A (layerChartExtension A) m κ d x *
        (P d).extract m le_rfl ν x = degree d
      rw [layerBandWeight, ite_eq_right retired, one_mul]
      exact layer_extract_last_of_ordinary (layerChartExtension A) (P d) (P d).exponent_positive
        ν x (Fin.append w 0) ordinary
    _ = ∑ᶠ d, degree d := tsum_eq_finsum finite
    _ = _ := rfl

/-- The terminal stable prefix is the selected ordinary leaf value. -/
theorem stablePrefixValue_last_eq_leafValue {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m) (x : ComplexSpace (n + k))
    (inside : x ∈ stablePrefixDomain X C word (stableChartData A) m) :
    stablePrefixValue X C word (stableChartData A) m le_rfl ν x =
      stableLeafValue X C word A ν (complexOrdinaryPart x) := by
  let w := complexOrdinaryPart x
  let κ := stableCharge A ν
  let P (d : ℕ) := stablePresentation X C word (stableChartData A) κ d
  let degree (d : ℕ) := (P d).extract m le_rfl ν (Fin.append w 0)
  have room : ((0 : Fin (m + 3) → ℂ), w) ∈ stableRoom (B := B) (stableChartData A) := by
    have point := terminal_pointAt (stablePresentation X C word (stableChartData A) 0 0) x
    exact point ▸ inside.1.2
  obtain ⟨Dmax, onDegree⟩ := stableLeafExtract_degree_zero X C word A ν
  have finite : Function.HasFiniteSupport degree := by
    apply (Set.finite_Iic Dmax).subset
    intro d active
    change degree d ≠ 0 at active
    change d ≤ Dmax
    by_contra! h
    exact active (onDegree d h w
      (analyticOnNhd_stableValue X C word (stableChartData A) κ d (0, w) room))
  obtain ⟨i, _, _, inverse⟩ := stableInverseIndex_spec A
  have retired : ¬ m ≤ stableInverseIndex A := by rw [inverse]; exact not_le.mpr i.isLt
  have ordinary : complexOrdinaryPart x = complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) := by
    funext j
    simp only [w, complexOrdinaryPart, Fin.append_left]
  calc
    stablePrefixValue X C word (stableChartData A) m le_rfl ν x = ∑' d, degree d := by
      apply tsum_congr
      intro d
      change stableBandWeight X C word A (stableChartExtension A) m κ d x *
        (P d).extract m le_rfl ν x = degree d
      rw [stableBandWeight, ite_eq_right retired, one_mul]
      exact stable_extract_last_of_ordinary (stableChartExtension A) (P d) (P d).exponent_positive
        ν x (Fin.append w 0) ordinary
    _ = ∑ᶠ d, degree d := tsum_eq_finsum finite
    _ = _ := rfl

end Hilbert16.OneRateLayers
