import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Uniform logarithmic bounds for chart background factors -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma chart_complexOrdinaryPart_input {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

private lemma chart_logPlusNorm_le {z : ℂ} {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (h : ‖z‖ ≤ M₀) :
    logPlusNorm z ≤ Real.log M₀ := by
  have h1 : max 1 ‖z‖ ≤ M₀ := max_le hM₀ h
  have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc
    logPlusNorm z = Real.log (max 1 ‖z‖) := rfl
    _ ≤ Real.log M₀ := Real.log_le_log hp h1

private lemma chartBackgroundJet_norm_le (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    (hroom : R.ordinary.larger ⊆ X.extension.domain) {M : ℝ}
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {sign : Bool} {j l : Fin m} {w : List (ComplexDerivativeSlot (n + k))}
    (hw : w ∈ R.derivatives) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    ‖(E'.background sign j l).jet w z‖ ≤ max (1 : ℝ) M := by
  have hp : z ∈ chartPreimage T X.extension.domain :=
    ⟨(T.room_ordinary_range hz).1, hroom (T.room_ordinary_range hz).2⟩
  rw [hE.background_jet sign j l w z hp]
  exact (hM l w hw (T.input z) (by
    rw [chart_complexOrdinaryPart_input z]
    exact (T.room_ordinary_range hz).2)).trans (le_max_right 1 M)

private lemma chartBackgroundRawJet_norm_le (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    (hroom : R.ordinary.larger ⊆ X.extension.domain) {M : ℝ}
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (l : Fin m) {labelSign : Bool} {labelBand : Fin m} (α : Space labelBand.val)
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives)
    {roomSign : Bool} {roomBand : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room roomSign roomBand).domain) :
    ‖(E'.backgroundRaw l labelSign ⟨labelBand.castSucc, α⟩).jet w z‖ ≤ max (1 : ℝ) M := by
  have hp : z ∈ chartPreimage T X.extension.domain :=
    ⟨(T.room_ordinary_range hz).1,
      hroom (T.room_ordinary_range hz).2⟩
  rw [hE.backgroundRaw_jet l labelSign ⟨labelBand.castSucc, α⟩ w z hp]
  by_cases hα : α = 0
  · have hval : ((flagBackgroundRaw X.extension l ⟨labelBand.castSucc, α⟩).value none) =
        fun x => X.extension.background (complexOrdinaryPart x) l := by
      funext x
      change (if α = 0 then X.extension.background (complexOrdinaryPart x) l else 0) = _
      rw [ite_eq_left hα]
    rw [hval]
    exact (hM l w hw (T.input z) (by
      rw [chart_complexOrdinaryPart_input z]
      exact (T.room_ordinary_range hz).2)).trans (le_max_right 1 M)
  · have hval : ((flagBackgroundRaw X.extension l ⟨labelBand.castSucc, α⟩).value none) = 0 := by
      funext x
      change (if α = 0 then X.extension.background (complexOrdinaryPart x) l else 0) = 0
      exact ite_eq_right hα
    rw [hval, congrFun (complexIndependentJet_zero w) (T.input z), Pi.zero_apply, norm_zero]
    exact le_trans zero_le_one (le_max_left 1 M)

/-- Bounded chart background jets bound both kinds of background factors on every room.
Take M₀=max 1 M and Kbg=log M₀. Room membership puts the test input in the ordinary room
and chart preimage. The ChartReevaluation background formula reduces the first bound to hjets.
For background raws split α=0 (the same background formula) and α≠0 (the constant zero
function, with complexIndependentJet_zero). Norm bounds imply logPlusNorm bounds by monotonicity.
Source: `03-separation.tex:91–112,149–204`; `04-calculus.tex:141–158,245–313`. -/
theorem MixedChargeChart.background_logBound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (seed Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (Ev i))
    (hroom : R.ordinary.larger ⊆ X.extension.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M) :
    ∃ Kbg : ℝ, 0 ≤ Kbg ∧ ∀ i sign j z,
      z ∈ ((T.test i).geometry.room sign j).domain →
      (∀ l w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).background sign j l).jet w z) ≤ Kbg) ∧
      ∀ l sign' (j' : Fin m) (α : Space j'.val) w, w ∈ R.derivatives →
        logPlusNorm (((Ev i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet w z) ≤ Kbg := by
  obtain ⟨M, hM⟩ := hjets
  let M₀ : ℝ := max 1 M
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  refine ⟨Real.log M₀, Real.log_nonneg hM₀, ?_⟩
  intro i sign j z hz
  refine ⟨?_, ?_⟩
  · intro l w hw
    exact chart_logPlusNorm_le hM₀
      (chartBackgroundJet_norm_le X array (hE i) hroom hM hw hz)
  · intro l sign' j' α w hw
    exact chart_logPlusNorm_le hM₀
      (chartBackgroundRawJet_norm_le X array (hE i) hroom hM l α hw hz)

end Hilbert16.MixedLayers
